From SimpleC.EE.CAV.verify_20260720_190705v_p154_cycpattern_check Require Import p154_cycpattern_check_goal p154_cycpattern_check_proof_auto p154_cycpattern_check_proof_manual.

Module VC_Correctness : VC_Correct.
  Include int_array_strategy_proof.
  Include uint_array_strategy_proof.
  Include undef_uint_array_strategy_proof.
  Include array_shape_strategy_proof.
  Include char_array_strategy_proof.
  Include p154_cycpattern_check_proof_auto.
  Include p154_cycpattern_check_proof_manual.
End VC_Correctness.
