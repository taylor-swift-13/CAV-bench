From SimpleC.EE.CAV.verify_20260713_06003325306_p060_sum_to_n Require Import p060_sum_to_n_goal p060_sum_to_n_proof_auto p060_sum_to_n_proof_manual.

Module VC_Correctness : VC_Correct.
  Include char_array_strategy_proof.
  Include string_strategy_proof.
  Include p060_sum_to_n_proof_auto.
  Include p060_sum_to_n_proof_manual.
End VC_Correctness.
