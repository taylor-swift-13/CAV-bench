From SimpleC.EE.CAV.verify_20260705_20292622530_p049_modp Require Import p049_modp_goal p049_modp_proof_auto p049_modp_proof_manual.

Module VC_Correctness : VC_Correct.
  Include p049_modp_proof_auto.
  Include p049_modp_proof_manual.
End VC_Correctness.
