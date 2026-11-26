From SimpleC.EE.CAV.proof_20260629_171322_p115_max_fill Require Import max_fill_goal max_fill_proof_auto max_fill_proof_manual.

Module VC_Correctness : VC_Correct.
  Include int_ptr_array2_strategy_proof.
  Include int_array_strategy_proof.
  Include max_fill_proof_auto.
  Include max_fill_proof_manual.
End VC_Correctness.
