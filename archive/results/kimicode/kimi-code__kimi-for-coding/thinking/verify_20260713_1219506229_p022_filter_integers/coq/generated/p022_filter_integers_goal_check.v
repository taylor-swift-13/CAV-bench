From SimpleC.EE.CAV.verify_20260713_1219506229_p022_filter_integers Require Import p022_filter_integers_goal p022_filter_integers_proof_auto p022_filter_integers_proof_manual.

Module VC_Correctness : VC_Correct.
  Include char_array_strategy_proof.
  Include string_strategy_proof.
  Include p022_filter_integers_proof_auto.
  Include p022_filter_integers_proof_manual.
End VC_Correctness.
