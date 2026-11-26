From SimpleC.EE.CAV.verify_20260720_063452v_p080_is_happy Require Import p080_is_happy_goal p080_is_happy_proof_auto p080_is_happy_proof_manual.

Module VC_Correctness : VC_Correct.
  Include int_array_strategy_proof.
  Include uint_array_strategy_proof.
  Include undef_uint_array_strategy_proof.
  Include array_shape_strategy_proof.
  Include char_array_strategy_proof.
  Include p080_is_happy_proof_auto.
  Include p080_is_happy_proof_manual.
End VC_Correctness.
