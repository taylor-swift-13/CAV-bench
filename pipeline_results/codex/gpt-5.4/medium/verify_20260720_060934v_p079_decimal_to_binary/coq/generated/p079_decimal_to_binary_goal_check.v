From SimpleC.EE.CAV.verify_20260720_060934v_p079_decimal_to_binary Require Import p079_decimal_to_binary_goal p079_decimal_to_binary_proof_auto p079_decimal_to_binary_proof_manual.

Module VC_Correctness : VC_Correct.
  Include int_array_strategy_proof.
  Include uint_array_strategy_proof.
  Include undef_uint_array_strategy_proof.
  Include array_shape_strategy_proof.
  Include char_array_strategy_proof.
  Include p079_decimal_to_binary_proof_auto.
  Include p079_decimal_to_binary_proof_manual.
End VC_Correctness.
