From SimpleC.EE.CAV.verify_20260611_191358v_p050_decode_shift Require Import p050_decode_shift_goal p050_decode_shift_proof_auto p050_decode_shift_proof_manual.

Module VC_Correctness : VC_Correct.
  Include int_array_strategy_proof.
  Include uint_array_strategy_proof.
  Include undef_uint_array_strategy_proof.
  Include array_shape_strategy_proof.
  Include char_array_strategy_proof.
  Include p050_decode_shift_proof_auto.
  Include p050_decode_shift_proof_manual.
End VC_Correctness.
