From SimpleC.EE.CAV.verify_20260611_163912v_p038_decode_cyclic Require Import p038_decode_cyclic_goal p038_decode_cyclic_proof_auto p038_decode_cyclic_proof_manual.

Module VC_Correctness : VC_Correct.
  Include int_array_strategy_proof.
  Include uint_array_strategy_proof.
  Include undef_uint_array_strategy_proof.
  Include array_shape_strategy_proof.
  Include char_array_strategy_proof.
  Include p038_decode_cyclic_proof_auto.
  Include p038_decode_cyclic_proof_manual.
End VC_Correctness.
