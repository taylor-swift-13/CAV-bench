From SimpleC.EE.CAV.verify_20260610_000035v_p077_iscuber Require Import p077_iscuber_goal p077_iscuber_proof_auto p077_iscuber_proof_manual.

Module VC_Correctness : VC_Correct.
  Include int_array_strategy_proof.
  Include uint_array_strategy_proof.
  Include undef_uint_array_strategy_proof.
  Include array_shape_strategy_proof.
  Include char_array_strategy_proof.
  Include p077_iscuber_proof_auto.
  Include p077_iscuber_proof_manual.
End VC_Correctness.
