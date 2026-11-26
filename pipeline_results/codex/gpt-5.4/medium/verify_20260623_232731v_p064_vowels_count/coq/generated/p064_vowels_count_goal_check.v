From SimpleC.EE.CAV.verify_20260623_232731v_p064_vowels_count Require Import p064_vowels_count_goal p064_vowels_count_proof_auto p064_vowels_count_proof_manual.

Module VC_Correctness : VC_Correct.
  Include int_array_strategy_proof.
  Include uint_array_strategy_proof.
  Include undef_uint_array_strategy_proof.
  Include array_shape_strategy_proof.
  Include char_array_strategy_proof.
  Include p064_vowels_count_proof_auto.
  Include p064_vowels_count_proof_manual.
End VC_Correctness.
