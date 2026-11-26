From SimpleC.EE.CAV.verify_20260629_202406v_p012_longest Require Import p012_longest_goal p012_longest_proof_auto p012_longest_proof_manual.

Module VC_Correctness : VC_Correct.
  Include int_array_strategy_proof.
  Include uint_array_strategy_proof.
  Include undef_uint_array_strategy_proof.
  Include array_shape_strategy_proof.
  Include char_array_strategy_proof.
  Include ptr_array2_strategy_proof.
  Include p012_longest_proof_auto.
  Include p012_longest_proof_manual.
End VC_Correctness.
