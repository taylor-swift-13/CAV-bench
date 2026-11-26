From SimpleC.EE.CAV.verify_20260713_02524429502_p032_find_zero Require Import p032_find_zero_goal p032_find_zero_proof_auto p032_find_zero_proof_manual.

Module VC_Correctness : VC_Correct.
  Include p032_find_zero_proof_auto.
  Include p032_find_zero_proof_manual.
End VC_Correctness.
