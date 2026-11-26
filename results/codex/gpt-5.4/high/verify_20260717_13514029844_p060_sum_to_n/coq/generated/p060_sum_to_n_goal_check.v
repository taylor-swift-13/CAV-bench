From SimpleC.EE.CAV.verify_20260717_13514029844_p060_sum_to_n Require Import p060_sum_to_n_goal p060_sum_to_n_proof_auto p060_sum_to_n_proof_manual.

Module VC_Correctness : VC_Correct.
  Include p060_sum_to_n_proof_auto.
  Include p060_sum_to_n_proof_manual.
End VC_Correctness.
