From SimpleC.EE.CAV.verify_20260713_13030122815_p035_max_element Require Import p035_max_element_goal p035_max_element_proof_auto p035_max_element_proof_manual.

Module VC_Correctness : VC_Correct.
  Include p035_max_element_proof_auto.
  Include p035_max_element_proof_manual.
End VC_Correctness.
