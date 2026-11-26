From SimpleC.EE.CAV.verify_20260720_070846v_p084_solve Require Import p084_solve_goal p084_solve_proof_auto p084_solve_proof_manual.

Module VC_Correctness : VC_Correct.
  Include int_array_strategy_proof.
  Include uint_array_strategy_proof.
  Include undef_uint_array_strategy_proof.
  Include array_shape_strategy_proof.
  Include char_array_strategy_proof.
  Include p084_solve_proof_auto.
  Include p084_solve_proof_manual.
End VC_Correctness.
