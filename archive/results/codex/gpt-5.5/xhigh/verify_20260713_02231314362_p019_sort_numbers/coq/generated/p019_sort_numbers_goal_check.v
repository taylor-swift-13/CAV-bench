From SimpleC.EE.CAV.verify_20260713_02231314362_p019_sort_numbers Require Import p019_sort_numbers_goal p019_sort_numbers_proof_auto p019_sort_numbers_proof_manual.

Module VC_Correctness : VC_Correct.
  Include p019_sort_numbers_proof_auto.
  Include p019_sort_numbers_proof_manual.
End VC_Correctness.
