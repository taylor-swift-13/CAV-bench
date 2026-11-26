From SimpleC.EE.CAV.verify_20260609_225746v_p097_multiply Require Import p097_multiply_goal p097_multiply_proof_auto p097_multiply_proof_manual.

Module VC_Correctness : VC_Correct.
  Include int_array_strategy_proof.
  Include uint_array_strategy_proof.
  Include undef_uint_array_strategy_proof.
  Include array_shape_strategy_proof.
  Include char_array_strategy_proof.
  Include p097_multiply_proof_auto.
  Include p097_multiply_proof_manual.
End VC_Correctness.
