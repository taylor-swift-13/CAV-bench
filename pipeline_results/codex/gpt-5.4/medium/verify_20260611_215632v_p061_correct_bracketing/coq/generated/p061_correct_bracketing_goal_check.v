From SimpleC.EE.CAV.verify_20260611_215632v_p061_correct_bracketing Require Import p061_correct_bracketing_goal p061_correct_bracketing_proof_auto p061_correct_bracketing_proof_manual.

Module VC_Correctness : VC_Correct.
  Include int_array_strategy_proof.
  Include uint_array_strategy_proof.
  Include undef_uint_array_strategy_proof.
  Include array_shape_strategy_proof.
  Include char_array_strategy_proof.
  Include p061_correct_bracketing_proof_auto.
  Include p061_correct_bracketing_proof_manual.
End VC_Correctness.
