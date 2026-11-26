From SimpleC.EE.CAV.verify_20260706_213629v_p028_concatenate Require Import p028_concatenate_goal p028_concatenate_proof_auto p028_concatenate_proof_manual.

Module VC_Correctness : VC_Correct.
  Include int_array_strategy_proof.
  Include uint_array_strategy_proof.
  Include undef_uint_array_strategy_proof.
  Include array_shape_strategy_proof.
  Include char_array_strategy_proof.
  Include ptr_array2_strategy_proof.
  Include p028_concatenate_proof_auto.
  Include p028_concatenate_proof_manual.
End VC_Correctness.
