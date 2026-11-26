From SimpleC.EE.CAV.verify_20260720_180007v_p145_order_by_points Require Import p145_order_by_points_goal p145_order_by_points_proof_auto p145_order_by_points_proof_manual.

Module VC_Correctness : VC_Correct.
  Include int_array_strategy_proof.
  Include uint_array_strategy_proof.
  Include undef_uint_array_strategy_proof.
  Include array_shape_strategy_proof.
  Include char_array_strategy_proof.
  Include p145_order_by_points_proof_auto.
  Include p145_order_by_points_proof_manual.
End VC_Correctness.
