From SimpleC.EE.CAV.verify_20260706_215907v_p036_fizz_buzz Require Import p036_fizz_buzz_goal p036_fizz_buzz_proof_auto p036_fizz_buzz_proof_manual.

Module VC_Correctness : VC_Correct.
  Include int_array_strategy_proof.
  Include uint_array_strategy_proof.
  Include undef_uint_array_strategy_proof.
  Include array_shape_strategy_proof.
  Include char_array_strategy_proof.
  Include p036_fizz_buzz_proof_auto.
  Include p036_fizz_buzz_proof_manual.
End VC_Correctness.
