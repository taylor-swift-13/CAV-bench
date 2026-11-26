From SimpleC.EE.CAV.verify_20260609_184301v_p139_special_factorial Require Import p139_special_factorial_goal p139_special_factorial_proof_auto p139_special_factorial_proof_manual.

Module VC_Correctness : VC_Correct.
  Include int_array_strategy_proof.
  Include uint_array_strategy_proof.
  Include undef_uint_array_strategy_proof.
  Include array_shape_strategy_proof.
  Include char_array_strategy_proof.
  Include p139_special_factorial_proof_auto.
  Include p139_special_factorial_proof_manual.
End VC_Correctness.
