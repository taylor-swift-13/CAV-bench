From SimpleC.EE.CAV.verify_20260621_22195826861_p096_count_up_to_minimal Require Import test_minimal_goal test_minimal_auto test_minimal_manual.

Module VC_Correctness : VC_Correct.
  Include int_array_strategy_proof.
  Include uint_array_strategy_proof.
  Include undef_uint_array_strategy_proof.
  Include array_shape_strategy_proof.
  Include test_minimal_auto.
  Include test_minimal_manual.
End VC_Correctness.
