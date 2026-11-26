From SimpleC.EE.CAV.verify_20260610_015436v_p110_exchange Require Import p110_exchange_goal p110_exchange_proof_auto p110_exchange_proof_manual.

Module VC_Correctness : VC_Correct.
  Include int_array_strategy_proof.
  Include uint_array_strategy_proof.
  Include undef_uint_array_strategy_proof.
  Include array_shape_strategy_proof.
  Include char_array_strategy_proof.
  Include p110_exchange_proof_auto.
  Include p110_exchange_proof_manual.
End VC_Correctness.
