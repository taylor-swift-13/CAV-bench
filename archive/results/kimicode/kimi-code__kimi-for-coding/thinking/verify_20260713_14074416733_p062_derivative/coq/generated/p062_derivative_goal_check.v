From SimpleC.EE.CAV.verify_20260713_14074416733_p062_derivative Require Import p062_derivative_goal p062_derivative_proof_auto p062_derivative_proof_manual.

Module VC_Correctness : VC_Correct.
  Include p062_derivative_proof_auto.
  Include p062_derivative_proof_manual.
End VC_Correctness.
