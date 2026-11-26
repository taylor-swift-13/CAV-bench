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
From SimpleC.EE.CAV.verify_20260628_10471017868_p028_concatenate Require Import p028_concatenate_goal.
From SimpleC.EE.CAV.verify_20260628_10471017868_p028_concatenate Require Import p028_concatenate_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p028_concatenate.
Local Open Scope sac.

Lemma proof_of_concatenate_safety_wit_8_split_goal_1 : concatenate_safety_wit_8_split_goal_1.
Proof. Abort.

Lemma proof_of_concatenate_safety_wit_8_split_goal_2 : concatenate_safety_wit_8_split_goal_2.
Proof. Abort.

Lemma proof_of_concatenate_safety_wit_8 : concatenate_safety_wit_8.
Proof. Admitted. 

Lemma proof_of_concatenate_entail_wit_1_split_goal_1 : concatenate_entail_wit_1_split_goal_1.
Proof.
  pre_process.
  unfold total_prefix_state_28, concat_prefix_len_28, concat_prefix_payload_28.
  simpl.
  pose proof (proj1 PreH3) as Hlen.
  rewrite Hlen.
  simpl.
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_concatenate_entail_wit_1 : concatenate_entail_wit_1.
Proof.
  left.
  pre_process.
  unfold total_prefix_state_28, concat_prefix_len_28, concat_prefix_payload_28.
  simpl.
  pose proof (proj1 PreH3) as Hlen.
  rewrite Hlen.
  split_pure_spatial.
  - cancel (CharPtrArray2.full strings_pre strings_size_pre rows).
  - entailer!.
Qed.

Lemma proof_of_concatenate_entail_wit_2_split_goal_1 : concatenate_entail_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_2_split_goal_2 : concatenate_entail_wit_2_split_goal_2.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_2_split_goal_3 : concatenate_entail_wit_2_split_goal_3.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_2_split_goal_4 : concatenate_entail_wit_2_split_goal_4.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_2_split_goal_spatial : concatenate_entail_wit_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_2 : concatenate_entail_wit_2.
Proof. Admitted. 

Lemma proof_of_concatenate_entail_wit_4_split_goal_1 : concatenate_entail_wit_4_split_goal_1.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_4_split_goal_spatial : concatenate_entail_wit_4_split_goal_spatial.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_4 : concatenate_entail_wit_4.
Proof. Admitted. 

Lemma proof_of_concatenate_entail_wit_5_split_goal_1 : concatenate_entail_wit_5_split_goal_1.
Proof.
  pre_process.
  destruct PreH11 as [[_ Hi_le] Htot].
  assert (Hi : i = strings_size_pre) by lia.
  subst i.
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_concatenate_entail_wit_5_split_goal_spatial : concatenate_entail_wit_5_split_goal_spatial.
Proof.
  pre_process.
Qed.

Lemma proof_of_concatenate_entail_wit_5 : concatenate_entail_wit_5.
Proof.
  left.
  pre_process.
  destruct PreH11 as [[_ Hi_le] Htot].
  assert (Hi : i = strings_size_pre) by lia.
  subst i.
  split_pure_spatial.
  - cancel (CharPtrArray2.full strings_pre strings_size_pre rows).
    cancel (CharArray.undef_full retval total).
  - split_pures; dump_pre_spatial; try lia; auto.
Qed.

Lemma proof_of_concatenate_entail_wit_6_split_goal_1 : concatenate_entail_wit_6_split_goal_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_concatenate_entail_wit_6_split_goal_2 : concatenate_entail_wit_6_split_goal_2.
Proof.
  pre_process.
  pose proof (Zlength_nonneg rows) as Hnonneg.
  destruct PreH3 as [Hlen _].
  rewrite Hlen in Hnonneg.
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_concatenate_entail_wit_6_split_goal_3 : concatenate_entail_wit_6_split_goal_3.
Proof.
  pre_process.
Qed.

Lemma proof_of_concatenate_entail_wit_6_split_goal_spatial : concatenate_entail_wit_6_split_goal_spatial.
Proof.
  pre_process.
  subst k.
  replace (out + 0) with out by lia.
  replace (total - 0) with total by lia.
  cancel (CharArray.undef_full out total).
Qed.

Lemma proof_of_concatenate_entail_wit_6 : concatenate_entail_wit_6.
Proof.
  right.
  pre_process.
  subst k.
  unfold concat_prefix_len_28, concat_prefix_payload_28.
  simpl.
  pose proof (Zlength_nonneg rows) as Hnonneg.
  destruct PreH3 as [Hlen _].
  rewrite Hlen in Hnonneg.
  replace (out + 0) with out by lia.
  replace (total - 0) with total by lia.
  split_pure_spatial.
  - cancel (CharArray.undef_full out total).
  - split_pures; dump_pre_spatial; try lia; auto.
Qed.

Lemma proof_of_concatenate_entail_wit_7_split_goal_1 : concatenate_entail_wit_7_split_goal_1.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_7_split_goal_2 : concatenate_entail_wit_7_split_goal_2.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_7_split_goal_3 : concatenate_entail_wit_7_split_goal_3.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_7_split_goal_4 : concatenate_entail_wit_7_split_goal_4.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_7_split_goal_5 : concatenate_entail_wit_7_split_goal_5.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_7_split_goal_spatial : concatenate_entail_wit_7_split_goal_spatial.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_7 : concatenate_entail_wit_7.
Proof. Admitted. 

Lemma proof_of_concatenate_entail_wit_8_split_goal_1 : concatenate_entail_wit_8_split_goal_1.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_8_split_goal_2 : concatenate_entail_wit_8_split_goal_2.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_8_split_goal_3 : concatenate_entail_wit_8_split_goal_3.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_8_split_goal_spatial : concatenate_entail_wit_8_split_goal_spatial.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_8 : concatenate_entail_wit_8.
Proof. Admitted. 

Lemma proof_of_concatenate_entail_wit_9_split_goal_1 : concatenate_entail_wit_9_split_goal_1.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_9_split_goal_spatial : concatenate_entail_wit_9_split_goal_spatial.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_9 : concatenate_entail_wit_9.
Proof. Admitted. 

Lemma proof_of_concatenate_entail_wit_10_split_goal_1 : concatenate_entail_wit_10_split_goal_1.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_10_split_goal_spatial : concatenate_entail_wit_10_split_goal_spatial.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_10 : concatenate_entail_wit_10.
Proof. Admitted. 

Lemma proof_of_concatenate_entail_wit_11_split_goal_1 : concatenate_entail_wit_11_split_goal_1.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_11_split_goal_2 : concatenate_entail_wit_11_split_goal_2.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_11_split_goal_3 : concatenate_entail_wit_11_split_goal_3.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_11_split_goal_4 : concatenate_entail_wit_11_split_goal_4.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_11_split_goal_spatial : concatenate_entail_wit_11_split_goal_spatial.
Proof. Abort.

Lemma proof_of_concatenate_entail_wit_11 : concatenate_entail_wit_11.
Proof. Admitted. 

Lemma proof_of_concatenate_return_wit_1 : concatenate_return_wit_1.
Proof. Admitted. 

Lemma proof_of_concatenate_partial_solve_wit_3_pure_split_goal_1 : concatenate_partial_solve_wit_3_pure_split_goal_1.
Proof.
  pre_process.
  destruct PreH20 as [[_ Hi_le] Htot].
  assert (Hi : i = strings_size_pre) by lia.
  subst i.
  assert (0 <= concat_prefix_len_28 rows strings_size_pre).
  { unfold concat_prefix_len_28. apply Zlength_nonneg. }
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_concatenate_partial_solve_wit_3_pure_split_goal_2 : concatenate_partial_solve_wit_3_pure_split_goal_2.
Proof.
  pre_process.
  destruct PreH20 as [[_ Hi_le] Htot].
  assert (Hi : i = strings_size_pre) by lia.
  subst i.
  specialize (PreH18 strings_size_pre).
  assert (Hbound: 0 <= strings_size_pre /\ strings_size_pre <= strings_size_pre) by lia.
  specialize (PreH18 Hbound).
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_concatenate_partial_solve_wit_3_pure : concatenate_partial_solve_wit_3_pure.
Proof.
  left.
  pre_process.
  destruct PreH10 as [[_ Hi_le] Htot].
  assert (Hi : i = strings_size_pre) by lia.
  subst i.
  specialize (PreH8 strings_size_pre).
  assert (Hbound: 0 <= strings_size_pre /\ strings_size_pre <= strings_size_pre) by lia.
  specialize (PreH8 Hbound).
  assert (0 <= concat_prefix_len_28 rows strings_size_pre).
  { unfold concat_prefix_len_28. apply Zlength_nonneg. }
  split_pures; dump_pre_spatial; lia.
Qed.
