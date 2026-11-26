From SimpleC.EE.CAV.verify_20260609_213539v_p043_pairs_sum_to_zero Require Import p043_pairs_sum_to_zero_goal p043_pairs_sum_to_zero_proof_auto p043_pairs_sum_to_zero_proof_manual.

Module VC_Correctness : VC_Correct.
  Include int_array_strategy_proof.
  Include uint_array_strategy_proof.
  Include undef_uint_array_strategy_proof.
  Include array_shape_strategy_proof.
  Include char_array_strategy_proof.
  Include p043_pairs_sum_to_zero_proof_auto.
  Include p043_pairs_sum_to_zero_proof_manual.
End VC_Correctness.
