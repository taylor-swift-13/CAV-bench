From SimpleC.EE.CAV.verify_20260611_183607v_p048_is_palindrome Require Import p048_is_palindrome_goal p048_is_palindrome_proof_auto p048_is_palindrome_proof_manual.

Module VC_Correctness : VC_Correct.
  Include int_array_strategy_proof.
  Include uint_array_strategy_proof.
  Include undef_uint_array_strategy_proof.
  Include array_shape_strategy_proof.
  Include char_array_strategy_proof.
  Include p048_is_palindrome_proof_auto.
  Include p048_is_palindrome_proof_manual.
End VC_Correctness.
