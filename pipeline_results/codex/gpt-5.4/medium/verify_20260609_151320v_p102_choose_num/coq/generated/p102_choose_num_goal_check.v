From SimpleC.EE.CAV.verify_20260609_151320v_p102_choose_num Require Import p102_choose_num_goal p102_choose_num_proof_auto p102_choose_num_proof_manual.

Module VC_Correctness : VC_Correct.
  Include int_array_strategy_proof.
  Include uint_array_strategy_proof.
  Include undef_uint_array_strategy_proof.
  Include array_shape_strategy_proof.
  Include char_array_strategy_proof.
  Include p102_choose_num_proof_auto.
  Include p102_choose_num_proof_manual.
End VC_Correctness.
