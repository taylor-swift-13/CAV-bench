From SimpleC.EE.CAV.verify_20260609_231754v_p083_starts_one_ends Require Import p083_starts_one_ends_goal p083_starts_one_ends_proof_auto p083_starts_one_ends_proof_manual.

Module VC_Correctness : VC_Correct.
  Include int_array_strategy_proof.
  Include uint_array_strategy_proof.
  Include undef_uint_array_strategy_proof.
  Include array_shape_strategy_proof.
  Include char_array_strategy_proof.
  Include p083_starts_one_ends_proof_auto.
  Include p083_starts_one_ends_proof_manual.
End VC_Correctness.
