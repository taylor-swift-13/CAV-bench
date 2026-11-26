From SimpleC.EE.CAV.verify_20260629_231333v_p087_get_row Require Import p087_get_row_goal p087_get_row_proof_auto p087_get_row_proof_manual.

Module VC_Correctness : VC_Correct.
  Include int_array_strategy_proof.
  Include uint_array_strategy_proof.
  Include undef_uint_array_strategy_proof.
  Include array_shape_strategy_proof.
  Include int_ptr_array2_strategy_proof.
  Include p087_get_row_proof_auto.
  Include p087_get_row_proof_manual.
End VC_Correctness.
