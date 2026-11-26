From SimpleC.EE.CAV.proof_20260715_2244095280_p053_add Require Import p053_add_goal p053_add_proof_auto p053_add_proof_manual.

Module VC_Correctness : VC_Correct.
  Include p053_add_proof_auto.
  Include p053_add_proof_manual.
End VC_Correctness.
