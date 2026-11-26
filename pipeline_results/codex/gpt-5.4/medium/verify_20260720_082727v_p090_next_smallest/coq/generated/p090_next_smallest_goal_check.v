From SimpleC.EE.CAV.verify_20260720_082727v_p090_next_smallest Require Import p090_next_smallest_goal p090_next_smallest_proof_auto p090_next_smallest_proof_manual.

Module VC_Correctness : VC_Correct.
  Include int_array_strategy_proof.
  Include uint_array_strategy_proof.
  Include undef_uint_array_strategy_proof.
  Include array_shape_strategy_proof.
  Include char_array_strategy_proof.
  Include p090_next_smallest_proof_auto.
  Include p090_next_smallest_proof_manual.
End VC_Correctness.
