Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260707_18512924394_p074_total_match Require Import p074_total_match_goal.
From SimpleC.EE.CAV.verify_20260707_18512924394_p074_total_match Require Import p074_total_match_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p074_total_match.
Require Import p074_total_match_lib.
Local Open Scope sac.

Lemma proof_of_total_match_safety_wit_6_split_goal_1 : total_match_safety_wit_6_split_goal_1.
Proof.
  pre_process. entailer!.
  assert (retval = row_len_z_74 (Znth i rows1 nil))
    by (rewrite row_len_z_74_eq_string_length_payload; auto).
  apply (total_prefix_state_74_next_le_INT_MAX rows1 lst1_size i num1 retval); auto; lia.
Qed.

Lemma proof_of_total_match_safety_wit_6_split_goal_2 : total_match_safety_wit_6_split_goal_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_total_match_safety_wit_6 : total_match_safety_wit_6.
Proof.
  left. pre_process. apply derivable1s_truep_intros.
  - entailer!. assert (retval = row_len_z_74 (Znth i rows1 nil))
      by (rewrite row_len_z_74_eq_string_length_payload; auto).
    apply (total_prefix_state_74_next_le_INT_MAX rows1 lst1_size i num1 retval); auto; lia.
  - pre_process.
Qed. 

Lemma proof_of_total_match_safety_wit_9_split_goal_1 : total_match_safety_wit_9_split_goal_1.
Proof.
  pre_process. entailer!.
  assert (retval = row_len_z_74 (Znth i rows2 nil))
    by (rewrite row_len_z_74_eq_string_length_payload; auto).
  apply (total_prefix_state_74_next_le_INT_MAX rows2 lst2_size i num2 retval); auto; lia.
Qed.

Lemma proof_of_total_match_safety_wit_9_split_goal_2 : total_match_safety_wit_9_split_goal_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_total_match_safety_wit_9 : total_match_safety_wit_9.
Proof.
  left. pre_process. apply derivable1s_truep_intros.
  - entailer!. assert (retval = row_len_z_74 (Znth i rows2 nil))
      by (rewrite row_len_z_74_eq_string_length_payload; auto).
    apply (total_prefix_state_74_next_le_INT_MAX rows2 lst2_size i num2 retval); auto; lia.
  - pre_process.
Qed. 

Lemma proof_of_total_match_entail_wit_1_split_goal_1 : total_match_entail_wit_1_split_goal_1.
Proof.
  pre_process. entailer!. apply total_prefix_state_74_0.
Qed.

Lemma proof_of_total_match_entail_wit_1 : total_match_entail_wit_1.
Proof.
  left. pre_process. entailer!.
  - cancel (CharPtrArray2.full lst1_pre lst1_size_pre rows1). entailer!.
  - apply total_prefix_state_74_0.
Qed. 

Lemma proof_of_total_match_entail_wit_2_split_goal_1 : total_match_entail_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_total_match_entail_wit_2_split_goal_2 : total_match_entail_wit_2_split_goal_2.
Proof. Abort.

Lemma proof_of_total_match_entail_wit_2_split_goal_3 : total_match_entail_wit_2_split_goal_3.
Proof. Abort.

Lemma proof_of_total_match_entail_wit_2_split_goal_spatial : total_match_entail_wit_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_total_match_entail_wit_2 : total_match_entail_wit_2.
Proof. Admitted. 

Lemma proof_of_total_match_entail_wit_3_split_goal_1 : total_match_entail_wit_3_split_goal_1.
Proof. Abort.

Lemma proof_of_total_match_entail_wit_3_split_goal_2 : total_match_entail_wit_3_split_goal_2.
Proof. Abort.

Lemma proof_of_total_match_entail_wit_3_split_goal_3 : total_match_entail_wit_3_split_goal_3.
Proof. Abort.

Lemma proof_of_total_match_entail_wit_3_split_goal_4 : total_match_entail_wit_3_split_goal_4.
Proof. Abort.

Lemma proof_of_total_match_entail_wit_3_split_goal_5 : total_match_entail_wit_3_split_goal_5.
Proof. Abort.

Lemma proof_of_total_match_entail_wit_3_split_goal_spatial : total_match_entail_wit_3_split_goal_spatial.
Proof. Abort.

Lemma proof_of_total_match_entail_wit_3 : total_match_entail_wit_3.
Proof. Admitted. 

Lemma proof_of_total_match_entail_wit_4 : total_match_entail_wit_4.
Proof. Admitted. 

Lemma proof_of_total_match_entail_wit_5_split_goal_1 : total_match_entail_wit_5_split_goal_1.
Proof. Abort.

Lemma proof_of_total_match_entail_wit_5_split_goal_2 : total_match_entail_wit_5_split_goal_2.
Proof. Abort.

Lemma proof_of_total_match_entail_wit_5_split_goal_3 : total_match_entail_wit_5_split_goal_3.
Proof. Abort.

Lemma proof_of_total_match_entail_wit_5_split_goal_spatial : total_match_entail_wit_5_split_goal_spatial.
Proof. Abort.

Lemma proof_of_total_match_entail_wit_5 : total_match_entail_wit_5.
Proof. Admitted. 

Lemma proof_of_total_match_entail_wit_6 : total_match_entail_wit_6.
Proof. Admitted. 

Lemma proof_of_total_match_return_wit_1 : total_match_return_wit_1.
Proof. Admitted. 

Lemma proof_of_total_match_return_wit_2 : total_match_return_wit_2.
Proof. Admitted. 

Lemma proof_of_total_match_partial_solve_wit_2_pure_split_goal_1 : total_match_partial_solve_wit_2_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_total_match_partial_solve_wit_2_pure : total_match_partial_solve_wit_2_pure.
Proof. Admitted. 

Lemma proof_of_total_match_partial_solve_wit_4_pure_split_goal_1 : total_match_partial_solve_wit_4_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_total_match_partial_solve_wit_4_pure : total_match_partial_solve_wit_4_pure.
Proof. Admitted. 

