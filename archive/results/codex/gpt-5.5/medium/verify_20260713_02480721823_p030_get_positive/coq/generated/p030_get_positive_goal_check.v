From SimpleC.EE.CAV.verify_20260713_02480721823_p030_get_positive Require Import p030_get_positive_goal p030_get_positive_proof_auto p030_get_positive_proof_manual.

Module VC_Correctness : VC_Correct.
  Include p030_get_positive_proof_auto.
  Include p030_get_positive_proof_manual.
End VC_Correctness.
