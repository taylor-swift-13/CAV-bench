From SimpleC.EE.CAV.verify_20260720_202517v_p060_sum_to_n Require Import p060_sum_to_n_goal p060_sum_to_n_proof_auto p060_sum_to_n_proof_manual.

Module VC_Correctness : VC_Correct.
  Include int_array_strategy_proof.
  Include uint_array_strategy_proof.
  Include undef_uint_array_strategy_proof.
  Include array_shape_strategy_proof.
  Include char_array_strategy_proof.
  Include p060_sum_to_n_proof_auto.
  Include p060_sum_to_n_proof_manual.
End VC_Correctness.
