From SimpleC.EE.CAV.verify_20260611_111242v_p018_how_many_times Require Import p018_how_many_times_goal p018_how_many_times_proof_auto p018_how_many_times_proof_manual.

Module VC_Correctness : VC_Correct.
  Include int_array_strategy_proof.
  Include uint_array_strategy_proof.
  Include undef_uint_array_strategy_proof.
  Include array_shape_strategy_proof.
  Include char_array_strategy_proof.
  Include p018_how_many_times_proof_auto.
  Include p018_how_many_times_proof_manual.
End VC_Correctness.
