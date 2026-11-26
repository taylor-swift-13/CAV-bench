From SimpleC.EE.CAV.verify_20260628_074555v_p078_hex_key Require Import p078_hex_key_goal p078_hex_key_proof_auto p078_hex_key_proof_manual.

Module VC_Correctness : VC_Correct.
  Include int_array_strategy_proof.
  Include uint_array_strategy_proof.
  Include undef_uint_array_strategy_proof.
  Include array_shape_strategy_proof.
  Include char_array_strategy_proof.
  Include p078_hex_key_proof_auto.
  Include p078_hex_key_proof_manual.
End VC_Correctness.
