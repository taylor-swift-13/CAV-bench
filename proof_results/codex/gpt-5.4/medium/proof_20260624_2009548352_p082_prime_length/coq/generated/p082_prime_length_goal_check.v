From SimpleC.EE.CAV.proof_20260624_2009548352_p082_prime_length Require Import p082_prime_length_goal p082_prime_length_proof_auto p082_prime_length_proof_manual.

Module VC_Correctness : VC_Correct.
  Include char_array_strategy_proof.
  Include p082_prime_length_proof_auto.
  Include p082_prime_length_proof_manual.
End VC_Correctness.
