From SimpleC.EE.CAV.verify_20260609_175746v_p156_int_to_mini_romank Require Import p156_int_to_mini_romank_goal p156_int_to_mini_romank_proof_auto p156_int_to_mini_romank_proof_manual.

Module VC_Correctness : VC_Correct.
  Include int_array_strategy_proof.
  Include uint_array_strategy_proof.
  Include undef_uint_array_strategy_proof.
  Include array_shape_strategy_proof.
  Include char_array_strategy_proof.
  Include p156_int_to_mini_romank_proof_auto.
  Include p156_int_to_mini_romank_proof_manual.
End VC_Correctness.
