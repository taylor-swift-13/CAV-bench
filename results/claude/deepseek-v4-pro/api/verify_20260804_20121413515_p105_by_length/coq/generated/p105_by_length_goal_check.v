From SimpleC.EE.CAV.verify_20260804_20121413515_p105_by_length Require Import p105_by_length_goal p105_by_length_proof_auto p105_by_length_proof_manual.

Module VC_Correctness : VC_Correct.
  Include ptr_array2_strategy_proof.
  Include ptr_array_seg_strategy_proof.
  Include char_array_strategy_proof.
  Include int_array_strategy_proof.
  Include uint_array_strategy_proof.
  Include undef_uint_array_strategy_proof.
  Include array_shape_strategy_proof.
  Include string_strategy_proof.
  Include p105_by_length_proof_auto.
  Include p105_by_length_proof_manual.
End VC_Correctness.
