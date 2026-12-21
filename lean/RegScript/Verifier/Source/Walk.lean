import RegScript.Verifier.Trees
import RegScript.Verifier.Programs.Walk

namespace RegScript.RestrictedC.Verifier.Walk

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def importedSkipVector := cTree! "verify.c" "skip_vector" ["-D_FORTIFY_SOURCE=0"]

theorem skip_vector_source : importedSkipVector = skipVector.tree false := rfl

def importedScanBase := cTree! "verify.c" "scan_base" ["-D_FORTIFY_SOURCE=0"]

theorem scan_base_source : importedScanBase = scanBase.tree false := rfl

def importedRequiresZeroDestination := cTree! "verify.c" "requires_zero_destination" ["-D_FORTIFY_SOURCE=0"]

theorem requires_zero_destination_source : importedRequiresZeroDestination = requiresZeroDestination.tree false := rfl

def importedIsDequePolicyMarker := cTree! "verify.c" "is_deque_policy_marker" ["-D_FORTIFY_SOURCE=0"]

theorem is_deque_policy_marker_source : importedIsDequePolicyMarker = isDequePolicyMarker.tree false := rfl

theorem scan_policy_source :
    cTree! "verify.c" "scan_policy" ["-D_FORTIFY_SOURCE=0"] =
      scanPolicy.tree false := rfl

def importedSignatureSite := cTree! "verify.c" "signature_site" ["-D_FORTIFY_SOURCE=0"]

theorem signature_site_source : importedSignatureSite = signatureSite.tree false := rfl

def importedEnterRepeat := cTree! "verify.c" "enter_repeat" ["-D_FORTIFY_SOURCE=0"]

theorem enter_repeat_source : importedEnterRepeat = enterRepeat.tree false := rfl

def importedEnterBranch := cTree! "verify.c" "enter_branch" ["-D_FORTIFY_SOURCE=0"]

theorem enter_branch_source : ∃ abi, importedEnterBranch = enterBranch.tree false abi := by
  first | exact ⟨.ullong, rfl⟩ | exact ⟨.ulong, rfl⟩

def importedNextRepeat := cTree! "verify.c" "next_repeat" ["-D_FORTIFY_SOURCE=0"]

theorem next_repeat_source : importedNextRepeat = nextRepeat.tree false := rfl

def importedScanDequeOp := cTree! "verify.c" "scan_deque_op" ["-D_FORTIFY_SOURCE=0"]

theorem scan_deque_op_source : importedScanDequeOp = scanDequeOp.tree false := rfl

def importedWalkHeader := cTree! "verify.c" "walk_header" ["-D_FORTIFY_SOURCE=0"]

theorem walk_header_source : importedWalkHeader = walkHeader.tree false := rfl

def importedStartWalk := cTree! "verify.c" "start_walk" ["-D_FORTIFY_SOURCE=0"]

theorem start_walk_source : importedStartWalk = startWalk.tree false := rfl

def importedWalkStep := cTree! "verify.c" "walk_step" ["-D_FORTIFY_SOURCE=0"]

theorem walk_step_source : importedWalkStep = walkStep.tree false := rfl

def importedWalk := cTree! "verify.c" "walk" ["-D_FORTIFY_SOURCE=0"]

theorem walk_source : importedWalk = walk.tree false := rfl

theorem read_deque_header_source :
    cTree! "verify.c" "read_deque_header" ["-D_FORTIFY_SOURCE=0"] =
      readDequeHeader.tree false := rfl

theorem rs_reserve_transaction_source :
    cTree! "verify.c" "rs_reserve_transaction" ["-D_FORTIFY_SOURCE=0"] =
      rsReserveTransaction.tree false := rfl

theorem verify_input_source :
    cTree! "verify.c" "verify_input" ["-D_FORTIFY_SOURCE=0"] =
      verifyInput.tree false := rfl

def importedVerify := cTree! "verify.c" "rs_verify" ["-D_FORTIFY_SOURCE=0"]
def importedPooled := cTree! "verify.c" "rs_verify_pooled" ["-D_FORTIFY_SOURCE=0"]

theorem rs_verify_source : importedVerify = rsVerify.tree false := rfl

theorem rs_verify_pooled_source : importedPooled = rsVerifyPooled.tree false := rfl

end RegScript.RestrictedC.Verifier.Walk
