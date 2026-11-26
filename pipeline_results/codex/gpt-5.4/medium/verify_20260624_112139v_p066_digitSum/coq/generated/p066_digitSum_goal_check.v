From SimpleC.EE.CAV.verify_20260624_112139v_p066_digitSum Require Import p066_digitSum_goal p066_digitSum_proof_auto p066_digitSum_proof_manual.

Module VC_Correctness : VC_Correct.
  Include int_array_strategy_proof.
  Include uint_array_strategy_proof.
  Include undef_uint_array_strategy_proof.
  Include array_shape_strategy_proof.
  Include char_array_strategy_proof.
  Include p066_digitSum_proof_auto.
  Include p066_digitSum_proof_manual.
End VC_Correctness.
