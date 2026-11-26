From SimpleC.EE.CAV.verify_20260720_172259v_p141_file_name_check Require Import p141_file_name_check_goal p141_file_name_check_proof_auto p141_file_name_check_proof_manual.

Module VC_Correctness : VC_Correct.
  Include int_array_strategy_proof.
  Include uint_array_strategy_proof.
  Include undef_uint_array_strategy_proof.
  Include array_shape_strategy_proof.
  Include char_array_strategy_proof.
  Include p141_file_name_check_proof_auto.
  Include p141_file_name_check_proof_manual.
End VC_Correctness.
