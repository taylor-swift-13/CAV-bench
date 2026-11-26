From SimpleC.EE.CAV.verify_20260708_18400321023_p031_is_prime Require Import p031_is_prime_goal p031_is_prime_proof_auto p031_is_prime_proof_manual.

Module VC_Correctness : VC_Correct.
  Include p031_is_prime_proof_auto.
  Include p031_is_prime_proof_manual.
End VC_Correctness.
