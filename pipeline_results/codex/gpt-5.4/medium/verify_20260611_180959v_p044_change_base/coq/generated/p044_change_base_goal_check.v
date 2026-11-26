From SimpleC.EE.CAV.verify_20260611_180959v_p044_change_base Require Import p044_change_base_goal p044_change_base_proof_auto p044_change_base_proof_manual.

Module VC_Correctness : VC_Correct.
  Include int_array_strategy_proof.
  Include uint_array_strategy_proof.
  Include undef_uint_array_strategy_proof.
  Include array_shape_strategy_proof.
  Include char_array_strategy_proof.
  Include p044_change_base_proof_auto.
  Include p044_change_base_proof_manual.
End VC_Correctness.
