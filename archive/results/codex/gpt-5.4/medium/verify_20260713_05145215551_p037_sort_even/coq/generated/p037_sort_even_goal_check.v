From SimpleC.EE.CAV.verify_20260713_05145215551_p037_sort_even Require Import p037_sort_even_goal p037_sort_even_proof_auto p037_sort_even_proof_manual.

Module VC_Correctness : VC_Correct.
  Include char_array_strategy_proof.
  Include string_strategy_proof.
  Include p037_sort_even_proof_auto.
  Include p037_sort_even_proof_manual.
End VC_Correctness.
