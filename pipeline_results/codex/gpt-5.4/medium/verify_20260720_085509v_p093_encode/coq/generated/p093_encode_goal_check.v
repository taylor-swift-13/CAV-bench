From SimpleC.EE.CAV.verify_20260720_085509v_p093_encode Require Import p093_encode_goal p093_encode_proof_auto p093_encode_proof_manual.

Module VC_Correctness : VC_Correct.
  Include int_array_strategy_proof.
  Include uint_array_strategy_proof.
  Include undef_uint_array_strategy_proof.
  Include array_shape_strategy_proof.
  Include char_array_strategy_proof.
  Include p093_encode_proof_auto.
  Include p093_encode_proof_manual.
End VC_Correctness.
