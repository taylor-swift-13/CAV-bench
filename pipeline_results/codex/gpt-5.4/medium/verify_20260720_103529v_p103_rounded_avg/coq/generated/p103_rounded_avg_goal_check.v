From SimpleC.EE.CAV.verify_20260720_103529v_p103_rounded_avg Require Import p103_rounded_avg_goal p103_rounded_avg_proof_auto p103_rounded_avg_proof_manual.

Module VC_Correctness : VC_Correct.
  Include int_array_strategy_proof.
  Include uint_array_strategy_proof.
  Include undef_uint_array_strategy_proof.
  Include array_shape_strategy_proof.
  Include char_array_strategy_proof.
  Include p103_rounded_avg_proof_auto.
  Include p103_rounded_avg_proof_manual.
End VC_Correctness.
