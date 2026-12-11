// SPDX-License-Identifier: BSD-3-Clause
// A depth-zero P2MR self-spend for the pinned 0xc2 macro fixture.
#ifndef REGSCRIPT_STARK_ROUTINES_GSR_P2MR_H
#define REGSCRIPT_STARK_ROUTINES_GSR_P2MR_H

#include "../transport/codec.h"

#include <consensus/validation.h>
#include <crypto/common.h>
#include <policy/policy.h>
#include <script/interpreter.h>
#include <script/valtype_stack.h>
#include <script/varops.h>

#include <optional>

static std::optional<uint64_t> verify_gsr_p2mr(const CScriptWitness& witness, const uint256& root,
                                               uint64_t funded, const BaseSignatureChecker& checker)
{
    const auto& items = witness.stack;
    if (items.size() < 2 || items.back().size() != 1 ||
        items.back()[0] != (TAPROOT_LEAF_0XC2 | 1)) return {};
    const auto& item = items[items.size() - 2];
    CScript committed;
    uint256 leaf = ComputeTapleafHash(TAPROOT_LEAF_0XC2, item);
    if (leaf == root) {
        committed.assign(item.begin(), item.end());
    } else {
        if (item.size() < 5 || item[0] != 2) return {};
        const uint32_t size = ReadLE32(item.data() + 1);
        const size_t physical = GetSerializeSize(items);
        if (physical > MAX_BLOCK_WEIGHT || !size || size > RS_TRANSPORT_MAX_OUTPUT || size > 16 * physical) return {};
        committed.resize(size);
        if (!rs_transport_decode(item.data() + 5, item.size() - 5, committed.data(), size)) return {};
        leaf = ComputeTapleafHash(TAPROOT_LEAF_0XC2, committed);
        if (leaf != root) return {};
    }

    ScriptExecutionData data;
    data.m_annex_init = true;
    data.m_annex_present = false;
    data.m_control_block = items.back();
    data.m_control_block_init = true;
    data.m_tapleaf_hash = leaf;
    data.m_tapleaf_hash_init = true;
    data.m_taptree_root = root;
    data.m_taptree_root_init = true;

    ValtypeStack args{std::span{items}.first(items.size() - 2)};
    varops::Budget budget(funded);
    ScriptError error;
    bool immediate_success{false};
    if (!EvalTapleaf0xC2(args, committed, STANDARD_SCRIPT_VERIFY_FLAGS, checker, data, budget,
                         &error, &immediate_success) || immediate_success ||
        !CheckTapleaf0xC2ScriptResult(args, budget, &error)) return {};
    return funded - budget.Remaining();
}

struct GsrP2mrInput {
    const CTransaction transaction;
    const int32_t weight;
    const uint64_t funded;
    uint256 root;
    PrecomputedTransactionData data;
    TransactionSignatureChecker checker;

    // The synthetic transaction spends its own output script at the
    // baseline input amount, as in the RegScript depth-zero self-spend.
    GsrP2mrInput(const char* path, const CTransaction& baseline, CAmount amount)
        : transaction(read_spend(path)), weight(GetTransactionWeight(transaction)),
          funded(varops::TxBudget(weight)), checker(&transaction, 0, amount, data, MissingDataBehavior::FAIL)
    {
        const auto& output = transaction.vout[0].scriptPubKey;
        require(transaction.vin[0].scriptSig.empty() && weight <= MAX_BLOCK_WEIGHT &&
                output.size() == 34 && output[0] == OP_2 && output[1] == 32, "expected a P2MR self-spend");
        const auto& original = baseline.vin[0].scriptWitness.stack;
        const auto& items = transaction.vin[0].scriptWitness.stack;
        require(items.size() == original.size() && original.size() >= 3 && !original.front().empty() &&
                std::equal(original.begin(), original.end() - 2, items.begin()), "P2MR GSR proof and hints changed");
        root = uint256(std::span{output}.subspan(2, 32));
        require(ComputeTapleafHash(TAPROOT_LEAF_0XC2, original[original.size() - 2]) == root,
                "P2MR GSR output does not commit to the original macro program");
        data.Init(transaction, {CTxOut(amount, output)});
    }

    std::optional<uint64_t> verify(const CScriptWitness& w) const
    {
        return verify_gsr_p2mr(w, root, funded, checker);
    }

    void check_controls(const CScriptWitness& original, uint64_t reference_work) const
    {
        const auto& witness = transaction.vin[0].scriptWitness;
        const size_t index = witness.stack.size() - 2;
        const auto& macro = original.stack[index];
        require(witness.stack[index] != macro, "expected a compressed GSR witness");
        require(verify(witness) == reference_work, "P2MR GSR proof or varops differ");
        CScriptWitness control = witness;
        control.stack[index] = macro;
        require(verify(control) == reference_work, "raw P2MR GSR proof failed");
        control = witness;
        control.stack.front().front() ^= 1;
        require(!verify(control), "GSR accepted a changed proof item");
        control = witness;
        control.stack[index].push_back(0);
        require(!verify(control), "GSR accepted trailing grammar bytes");
    }
};

#endif
