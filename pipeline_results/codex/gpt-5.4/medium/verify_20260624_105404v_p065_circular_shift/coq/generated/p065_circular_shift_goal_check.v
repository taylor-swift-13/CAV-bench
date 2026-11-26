From SimpleC.EE.CAV.verify_20260624_105404v_p065_circular_shift Require Import p065_circular_shift_goal p065_circular_shift_proof_auto p065_circular_shift_proof_manual.

Module VC_Correctness : VC_Correct.
  Include int_array_strategy_proof.
  Include uint_array_strategy_proof.
  Include undef_uint_array_strategy_proof.
  Include array_shape_strategy_proof.
  Include char_array_strategy_proof.
  Include p065_circular_shift_proof_auto.
  Include p065_circular_shift_proof_manual.
End VC_Correctness.
