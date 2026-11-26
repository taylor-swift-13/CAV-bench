From SimpleC.EE.CAV.verify_20260713_13300132577_p047_median Require Import p047_median_goal p047_median_proof_auto p047_median_proof_manual.

Module VC_Correctness : VC_Correct.
  Include p047_median_proof_auto.
  Include p047_median_proof_manual.
End VC_Correctness.
