From SimpleC.EE.CAV.verify_20260718_01072218306_p022_filter_integers Require Import p022_filter_integers_goal p022_filter_integers_proof_auto p022_filter_integers_proof_manual.

Module VC_Correctness : VC_Correct.
  Include int_array_strategy_proof.
  Include uint_array_strategy_proof.
  Include undef_uint_array_strategy_proof.
  Include array_shape_strategy_proof.
  Include p022_filter_integers_proof_auto.
  Include p022_filter_integers_proof_manual.
End VC_Correctness.
