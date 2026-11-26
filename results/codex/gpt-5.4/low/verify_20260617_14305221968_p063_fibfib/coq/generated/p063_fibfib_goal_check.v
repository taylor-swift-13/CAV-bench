From SimpleC.EE.CAV.verify_20260617_14305221968_p063_fibfib Require Import p063_fibfib_goal p063_fibfib_proof_auto p063_fibfib_proof_manual.

Module VC_Correctness : VC_Correct.
  Include p063_fibfib_proof_auto.
  Include p063_fibfib_proof_manual.
End VC_Correctness.
