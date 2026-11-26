From SimpleC.EE.CAV.verify_20260623_224745v_p063_fibfib Require Import p063_fibfib_goal p063_fibfib_proof_auto p063_fibfib_proof_manual.

Module VC_Correctness : VC_Correct.
  Include int_array_strategy_proof.
  Include uint_array_strategy_proof.
  Include undef_uint_array_strategy_proof.
  Include array_shape_strategy_proof.
  Include char_array_strategy_proof.
  Include p063_fibfib_proof_auto.
  Include p063_fibfib_proof_manual.
End VC_Correctness.
