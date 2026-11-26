From SimpleC.EE.CAV.verify_20260720_073953v_p086_anti_shuffle Require Import p086_anti_shuffle_goal p086_anti_shuffle_proof_auto p086_anti_shuffle_proof_manual.

Module VC_Correctness : VC_Correct.
  Include int_array_strategy_proof.
  Include uint_array_strategy_proof.
  Include undef_uint_array_strategy_proof.
  Include array_shape_strategy_proof.
  Include char_array_strategy_proof.
  Include p086_anti_shuffle_proof_auto.
  Include p086_anti_shuffle_proof_manual.
End VC_Correctness.
