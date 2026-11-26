Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260626_22022030746_p088_sort_array Require Import p088_sort_array_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p088_sort_array.
Local Open Scope sac.

Lemma proof_of_p088_sort_array_safety_wit_6 : p088_sort_array_safety_wit_6.
Proof.
  pre_process.
  unfold sort_array_input_range in *.
  repeat match goal with
  | H : _ /\ _ |- _ => destruct H
  end.
  split_pures.
  - dump_pre_spatial.
    match goal with
    | H : 0 < Zlength input_l ->
          Znth 0 input_l 0 + Znth (Zlength input_l - 1) input_l 0 <= INT_MAX |- _ =>
        replace (array_size_pre - 1) with (Zlength input_l - 1) by lia;
        apply H; lia
    end.
  - dump_pre_spatial.
    match goal with
    | H : forall i, 0 <= i < Zlength input_l -> 0 <= Znth i input_l 0 <= INT_MAX |- _ =>
        pose proof (H 0 ltac:(lia)) as Hfirst;
        pose proof (H (array_size_pre - 1) ltac:(lia)) as Hlast;
        lia
    end.
Qed.

Lemma proof_of_p088_sort_array_entail_wit_1 : p088_sort_array_entail_wit_1.
Proof.
  pre_process.
  Exists nil.
  subst array_size_pre.
  assert (Hnil : input_l = nil).
  { apply Zlength_nil_inv. lia. }
  subst input_l.
  split_pure_spatial.
  - rewrite IntArray.undef_full_empty.
    repeat rewrite IntArray.full_empty.
    repeat split_pure_spatial.
    + Intros_p Htrivial.
      cancel.
    + split_pures; dump_pre_spatial; auto.
  - split_pures; dump_pre_spatial; simpl; try lia; auto.
    unfold problem_88_spec.
    simpl.
    split; auto.
Qed.

Lemma proof_of_p088_sort_array_entail_wit_2 : p088_sort_array_entail_wit_2.
Proof.
  pre_process.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 array_size_pre).
  split_pure_spatial.
  - rewrite IntArray.seg_empty.
    cancel.
    split_pure_spatial.
    + cancel.
    + dump_pre_spatial. auto.
  - split_pures; dump_pre_spatial; unfold copy_prefix; simpl; try lia; auto.
Qed.

Lemma proof_of_p088_sort_array_entail_wit_3 : p088_sort_array_entail_wit_3.
Proof.
  pre_process.
  assert (Hsub_step :
    sublist 0 (i + 1) input_l =
    app (sublist 0 i input_l) (cons (Znth i input_l 0) nil)).
  {
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite (sublist_single 0 i input_l) by lia.
    reflexivity.
  }
  rewrite Hsub_step.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; auto.
    rewrite Zlength_app, Zlength_cons, Zlength_nil.
    lia.
Qed.

Lemma proof_of_p088_sort_array_entail_wit_4 : p088_sort_array_entail_wit_4.
Proof.
  pre_process.
  assert (Hi : i = array_size_pre) by lia.
  subst i.
  rewrite (sublist_self input_l array_size_pre) by lia.
  rewrite IntArray.undef_seg_empty.
  sep_apply (IntArray.seg_to_full data 0 array_size_pre input_l).
  replace (data + 0 * sizeof ( INT )) with data by lia.
  rewrite Z.sub_0_r.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; auto.
Qed.

Lemma proof_of_p088_sort_array_entail_wit_6 : p088_sort_array_entail_wit_6.
Proof.
  pre_process.
  Exists sorted_l_2.
  split_pure_spatial.
  - cancel (IntArray.full array_pre array_size_pre input_l).
    cancel.
  - split_pures; dump_pre_spatial; try lia; auto.
Qed.

Lemma proof_of_p088_sort_array_entail_wit_7 : p088_sort_array_entail_wit_7.
Proof.
  pre_process.
  Exists sorted_l_2.
  unfold reverse_loop.
  simpl.
  split_pure_spatial.
  - cancel (IntArray.full array_pre array_size_pre input_l).
    cancel.
  - split_pures; dump_pre_spatial; try lia; auto.
    apply Z.quot_le_lower_bound; try lia.
Qed.

Lemma proof_of_p088_sort_array_entail_wit_8 : p088_sort_array_entail_wit_8.
Proof.
  pre_process.
  Exists sorted_l_2.
  assert (Hrev_step :
    reverse_loop array_size_pre (i + 1) sorted_l_2 =
    replace_Znth (array_size_pre - 1 - i)
      (Znth i (reverse_loop array_size_pre i sorted_l_2) 0)
      (replace_Znth i
        (Znth (array_size_pre - 1 - i) (reverse_loop array_size_pre i sorted_l_2) 0)
        (reverse_loop array_size_pre i sorted_l_2))).
  {
    unfold reverse_loop at 1.
    replace (i + 1) with (Z.succ i) by lia.
    rewrite Z2Nat.inj_succ by lia.
    simpl.
    unfold reverse_loop.
    unfold reverse_step.
    rewrite Z2Nat.id by lia.
    reflexivity.
  }
  assert (Hhalf_lt : array_size_pre ÷ 2 < array_size_pre).
  { apply Z.quot_lt_upper_bound; try lia. }
  assert (Hiplus_lt : i + 1 < array_size_pre) by lia.
  assert (Hlen_step :
    Zlength
      (replace_Znth (array_size_pre - 1 - i)
        (Znth i (reverse_loop array_size_pre i sorted_l_2) 0)
        (replace_Znth i
          (Znth (array_size_pre - 1 - i) (reverse_loop array_size_pre i sorted_l_2) 0)
          (reverse_loop array_size_pre i sorted_l_2))) = array_size_pre).
  {
    repeat rewrite Zlength_replace_Znth; auto; lia.
  }
  rewrite Hrev_step.
  split_pure_spatial.
  - cancel (IntArray.full array_pre array_size_pre input_l).
    cancel.
  - split_pures; dump_pre_spatial; try lia; auto.
Qed.

Lemma proof_of_p088_sort_array_entail_wit_9_1 : p088_sort_array_entail_wit_9_1.
Proof.
  pre_process.
  assert (Hi : i = array_size_pre ÷ 2) by lia.
  subst i.
  Exists (reverse_loop array_size_pre (array_size_pre ÷ 2) sorted_l).
  split_pure_spatial.
  - cancel (IntArray.full array_pre array_size_pre input_l).
    cancel.
  - split_pures; dump_pre_spatial; try lia; auto.
Qed.

Lemma proof_of_p088_sort_array_entail_wit_9_2 : p088_sort_array_entail_wit_9_2.
Proof.
  pre_process.
  Exists sorted_l.
  split_pure_spatial.
  - cancel (IntArray.full array_pre array_size_pre input_l).
    cancel.
  - split_pures; dump_pre_spatial; try lia; auto.
Qed.

Lemma proof_of_p088_sort_array_return_wit_2 : p088_sort_array_return_wit_2.
Proof.
  pre_process.
  Exists output_l_2 data_2.
  split_pure_spatial.
  - cancel (IntArray.full array_pre array_size_pre input_l).
    cancel.
  - subst output_l_2.
    split_pures; dump_pre_spatial; simpl; try lia; auto.
Qed.
