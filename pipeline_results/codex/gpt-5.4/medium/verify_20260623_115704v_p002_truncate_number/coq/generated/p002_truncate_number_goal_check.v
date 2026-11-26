From SimpleC.EE.CAV.verify_20260623_115704v_p002_truncate_number Require Import p002_truncate_number_goal p002_truncate_number_proof_auto p002_truncate_number_proof_manual.

Module VC_Correctness : VC_Correct.
  Include int_array_strategy_proof.
  Include uint_array_strategy_proof.
  Include undef_uint_array_strategy_proof.
  Include array_shape_strategy_proof.
  Include char_array_strategy_proof.
  Include p002_truncate_number_proof_auto.
  Include p002_truncate_number_proof_manual.
End VC_Correctness.
