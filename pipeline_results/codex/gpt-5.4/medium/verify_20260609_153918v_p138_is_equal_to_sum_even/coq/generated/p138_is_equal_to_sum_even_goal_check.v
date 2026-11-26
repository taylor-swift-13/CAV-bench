From SimpleC.EE.CAV.verify_20260609_153918v_p138_is_equal_to_sum_even Require Import p138_is_equal_to_sum_even_goal p138_is_equal_to_sum_even_proof_auto p138_is_equal_to_sum_even_proof_manual.

Module VC_Correctness : VC_Correct.
  Include int_array_strategy_proof.
  Include uint_array_strategy_proof.
  Include undef_uint_array_strategy_proof.
  Include array_shape_strategy_proof.
  Include char_array_strategy_proof.
  Include p138_is_equal_to_sum_even_proof_auto.
  Include p138_is_equal_to_sum_even_proof_manual.
End VC_Correctness.
