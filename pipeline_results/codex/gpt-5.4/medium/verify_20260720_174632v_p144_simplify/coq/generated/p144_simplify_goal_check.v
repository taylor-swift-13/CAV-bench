From SimpleC.EE.CAV.verify_20260720_174632v_p144_simplify Require Import p144_simplify_goal p144_simplify_proof_auto p144_simplify_proof_manual.

Module VC_Correctness : VC_Correct.
  Include int_array_strategy_proof.
  Include uint_array_strategy_proof.
  Include undef_uint_array_strategy_proof.
  Include array_shape_strategy_proof.
  Include char_array_strategy_proof.
  Include p144_simplify_proof_auto.
  Include p144_simplify_proof_manual.
End VC_Correctness.
