From SimpleC.EE.CAV.verify_20260613_23043713808_p132_is_nested Require Import testinv3_goal testinv3_proof_auto testinv3_proof_manual.

Module VC_Correctness : VC_Correct.
  Include char_array_strategy_proof.
  Include testinv3_proof_auto.
  Include testinv3_proof_manual.
End VC_Correctness.
