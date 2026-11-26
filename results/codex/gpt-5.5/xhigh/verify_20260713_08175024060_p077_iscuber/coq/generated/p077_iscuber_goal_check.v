From SimpleC.EE.CAV.verify_20260713_08175024060_p077_iscuber Require Import p077_iscuber_goal p077_iscuber_proof_auto p077_iscuber_proof_manual.

Module VC_Correctness : VC_Correct.
  Include p077_iscuber_proof_auto.
  Include p077_iscuber_proof_manual.
End VC_Correctness.
