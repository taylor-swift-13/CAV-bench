From SimpleC.EE.CAV.verify_20260621_22195826861_p096_count_up_to_minimal5 Require Import test_minimal5_goal test_minimal5_auto test_minimal5_manual.

Module VC_Correctness : VC_Correct.
  Include int_array_strategy_proof.
  Include uint_array_strategy_proof.
  Include undef_uint_array_strategy_proof.
  Include array_shape_strategy_proof.
  Include test_minimal5_auto.
  Include test_minimal5_manual.
End VC_Correctness.
