// Replay parsed spends through the pinned GSR and local RegScript verifiers.
#include "register_script.h"

#include <consensus/validation.h>
#include <core_io.h>
#include <crypto/sha256.h>
#include <policy/policy.h>
#include <pubkey.h>
#include <script/interpreter.h>
#include <script/varops.h>

#include <algorithm>
#include <chrono>
#include <cstdlib>
#include <deque>
#include <dlfcn.h>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <optional>
#include <span>
#include <string>
#include <string_view>
#include <vector>

static void require(bool ok, std::string_view message)
{
    if (!ok) {
        std::cerr << message << '\n';
        std::exit(EXIT_FAILURE);
    }
}

static CTransaction read_spend(const char* path)
{
    std::ifstream file(path);
    std::string hex;
    CMutableTransaction transaction;
    require(bool(file >> hex) && DecodeHexTx(transaction, hex), "could not read transaction");
    require(transaction.vin.size() == 1 && transaction.vout.size() == 1,
            "expected a one-input, one-output fixture");
    return CTransaction(std::move(transaction));
}

static CTxOut gsr_prevout(const CTransaction& transaction)
{
    const auto& witness = transaction.vin[0].scriptWitness.stack;
    require(witness.size() >= 2 && witness.back().size() == 33, "expected a depth-zero GSR control");
    const auto& control = witness.back();
    const auto leaf = ComputeTapleafHash(control[0] & TAPROOT_LEAF_MASK, witness[witness.size() - 2]);
    const auto internal_key = XOnlyPubKey(std::span{control}.subspan(1, 32));
    const auto key = internal_key.CreateTapTweak(&leaf);
    require(key.has_value(), "could not derive the GSR output key");
    return CTxOut(5'000'000'000, CScript() << OP_1 << std::span{key->first});
}

static bool authenticate(void* user, RsSpan program, RsSpan control, RsSpan annex)
{
    const auto& expected = *static_cast<const uint256*>(user);
    return control.len == 1 && (!annex.len || annex.data[0] == 0x50) &&
           ComputeTapleafHash(control.data[0] & TAPROOT_LEAF_MASK,
                              {program.data, program.len}) == expected;
}

static bool digest(void*, RsHash kind, const RsSpan* segments, size_t count, uint8_t* out)
{
    if (kind != RS_SHA256) return false;
    CSHA256 hash;
    for (size_t i = 0; i < count; ++i) {
        if (segments[i].len) hash.Write(segments[i].data, segments[i].len);
    }
    hash.Finalize(out);
    return true;
}

template <typename Function>
static Function load_symbol(void* library, const char* name)
{
    void* symbol = dlsym(library, name);
    require(symbol != nullptr, name);
    return reinterpret_cast<Function>(symbol);
}

struct RegisterInput {
    const CTransaction transaction;
    uint256 output_root;
    std::vector<RsSpan> witness;
    RsVerifier verifier{};

    explicit RegisterInput(const char* path) : transaction(read_spend(path))
    {
        const auto& output = transaction.vout[0].scriptPubKey;
        require(output.size() == 34 && output[0] == OP_2 && output[1] == 32,
                "expected a depth-zero P2MR self-spend");
        output_root = uint256(std::span{output}.subspan(2, 32));
        for (const auto& item : transaction.vin[0].scriptWitness.stack) {
            witness.push_back({item.data(), item.size()});
        }
        verifier.user = &output_root;
        verifier.version = transaction.version;
        verifier.lock_time = transaction.nLockTime;
        verifier.sequence = transaction.vin[0].nSequence;
        verifier.authenticate = authenticate;
        verifier.digest = digest;
    }
};

#ifdef RS_BENCH_GSR_P2MR
#include "routines/gsr_p2mr.h"
#endif

static double median(std::vector<double> values)
{
    std::sort(values.begin(), values.end());
    return values[values.size() / 2];
}

int main(int argc, char** argv)
{
#ifdef RS_BENCH_GSR_P2MR
    constexpr int first_register = 4;
#else
    constexpr int first_register = 3;
#endif
    require(argc >= first_register + 2 && (argc - first_register) % 2 == 0,
            "expected GSR_HEX REGISTER_LIB [P2MR_GSR_HEX] and NAME SPEND_HEX pairs");
    const std::string sha_impl = SHA256AutoDetect();
    const auto gsr = read_spend(argv[1]);
    const std::vector<CTxOut> spent{gsr_prevout(gsr)};
    const uint64_t gsr_budget = GetTransactionVaropsBudget(gsr, spent);
    PrecomputedTransactionData gsr_data;
    gsr_data.Init(gsr, std::vector<CTxOut>{spent});
    const TransactionSignatureChecker checker(&gsr, 0, spent[0].nValue, gsr_data, MissingDataBehavior::FAIL);
    const auto check_gsr = [&] {
        varops::Budget budget(gsr_budget);
        ScriptError error = SCRIPT_ERR_UNKNOWN_ERROR;
        const auto& input = gsr.vin[0];
        if (!VerifyScript(input.scriptSig, spent[0].scriptPubKey, &input.scriptWitness,
                          STANDARD_SCRIPT_VERIFY_FLAGS, checker, &error, budget)) {
            require(false, ScriptErrorString(error));
        }
        // The mined and macro revisions return optional and scalar balances.
        return gsr_budget - std::optional<uint64_t>{budget.Remaining()}.value();
    };

    void* library = dlopen(argv[2], RTLD_NOW | RTLD_LOCAL);
    if (!library) require(false, dlerror());
    const auto create = load_symbol<decltype(&rs_workspace_create_memory)>(library, "rs_workspace_create_memory");
    const auto destroy = load_symbol<decltype(&rs_workspace_destroy)>(library, "rs_workspace_destroy");
    const auto verify = load_symbol<decltype(&rs_verify)>(library, "rs_verify");
    RsWorkspace* workspace = create(RS_STACK_LIMIT);
    require(workspace != nullptr, "could not allocate RegScript workspace");
    std::vector<std::string_view> names{"gsr"};
    std::deque<RegisterInput> inputs;
    for (int arg = first_register; arg < argc; arg += 2) {
        const std::string_view name = argv[arg];
        require(!name.empty() && name.find_first_not_of("abcdefghijklmnopqrstuvwxyz_") == name.npos &&
                std::find(names.begin(), names.end(), name) == names.end(), "invalid fixture name");
        names.push_back(name);
        inputs.emplace_back(argv[arg + 1]);
    }
#ifdef RS_BENCH_GSR_P2MR
    const GsrP2mrInput p2mr(argv[3], gsr, spent[0].nValue);
    p2mr.check_controls(gsr.vin[0].scriptWitness, check_gsr());
    require(std::find(names.begin(), names.end(), "gsr_p2mr") == names.end(), "duplicate GSR fixture");
    names.push_back("gsr_p2mr");
#endif
    const auto check_register = [&](const RegisterInput& input) {
        RsResult result{};
        require(verify(workspace, &input.verifier, input.witness.data(), input.witness.size(), &result)
                    && result.hash_calls == 9491,
                "RegScript failed or skipped the proof checks");
        return uint64_t(result.spent);
    };

    const auto check = [&](size_t which) {
#ifdef RS_BENCH_GSR_P2MR
        if (which == names.size() - 1) {
            const auto work = p2mr.verify(p2mr.transaction.vin[0].scriptWitness);
            require(work.has_value(), "P2MR GSR validation failed");
            return *work;
        }
#endif
        return which == 0 ? check_gsr() : check_register(inputs[which - 1]);
    };
    constexpr unsigned batches = 9, iterations = 16;
    std::vector<std::vector<double>> times(names.size());
    std::vector<uint64_t> costs;
    for (size_t which = 0; which < names.size(); ++which) costs.push_back(check(which));
    for (unsigned batch = 0; batch < batches; ++batch) {
        for (unsigned leg = 0; leg < times.size(); ++leg) {
            const unsigned which = (leg + batch) % times.size();
            const auto start = std::chrono::steady_clock::now();
            for (unsigned i = 0; i < iterations; ++i) {
                const auto cost = check(which);
                require(cost == costs[which], "validation cost changed across repeats");
            }
            const auto elapsed = std::chrono::steady_clock::now() - start;
            times[which].push_back(std::chrono::duration<double, std::milli>(elapsed).count() / iterations);
        }
    }

    std::cout << std::fixed << std::setprecision(3)
              << "{\"sha256\": \"" << sha_impl << "\", \"batches\": " << batches
              << ", \"iterations_per_batch\": " << iterations;
    for (unsigned i = 0; i < times.size(); ++i) {
        const auto [minimum, maximum] = std::minmax_element(times[i].begin(), times[i].end());
        std::cout << ",\n \"" << names[i] << "\": {\"median_ms\": " << median(times[i])
                  << ", \"min_ms\": " << *minimum << ", \"max_ms\": " << *maximum
                  << ", \"work\": " << costs[i] << ", \"batch_ms\": [";
        for (size_t j = 0; j < times[i].size(); ++j) {
            if (j) std::cout << ", ";
            std::cout << times[i][j];
        }
        std::cout << "]";
#ifdef RS_BENCH_GSR_P2MR
        if (i == names.size() - 1) {
            const auto& items = p2mr.transaction.vin[0].scriptWitness.stack;
            std::cout << ", \"program_bytes\": " << items[items.size() - 2].size()
                      << ", \"transaction_weight\": " << p2mr.weight << ", \"varops_budget\": " << p2mr.funded;
        } else if (i == 0) {
            const auto& items = gsr.vin[0].scriptWitness.stack;
            std::cout << ", \"program_bytes\": " << items[items.size() - 2].size()
                      << ", \"transaction_weight\": " << GetTransactionWeight(gsr);
        } else {
            const RegisterInput& input = inputs[i - 1];
            std::cout << ", \"program_bytes\": " << input.witness[1].len
                      << ", \"transaction_weight\": " << GetTransactionWeight(input.transaction);
        }
#endif
        std::cout << "}";
    }
    std::cout << "}\n";

    destroy(workspace);
    dlclose(library);
}
