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
From SimpleC.EE.CAV.verify_20260626_01240421616_p126_is_sorted Require Import p126_is_sorted_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p126_is_sorted.
Local Open Scope sac.

Lemma proof_of_p126_is_sorted_entail_wit_1 : p126_is_sorted_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    unfold sorted_no_triple_prefix. split; intros j Hj; lia.
Qed.

Lemma proof_of_p126_is_sorted_entail_wit_2_1 : p126_is_sorted_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    unfold sorted_no_triple_prefix.
    match goal with H : sorted_no_triple_prefix i lv |- _ => destruct H as [Hs Ht] end.
    split.
    + intros j Hj.
      destruct (Z.eq_dec j i) as [Hjeq | Hjne].
      * subst j. lia.
      * apply Hs. lia.
    + intros j Hj.
      destruct (Z.eq_dec j i) as [Hjeq | Hjne].
      * subst j. intros [Ha Hb].
        match goal with H : Znth i lv 0 <> Znth (i - 1) lv 0 |- _ => apply H; exact Ha end.
      * apply Ht. lia.
Qed.

Lemma proof_of_p126_is_sorted_entail_wit_2_2 : p126_is_sorted_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    unfold sorted_no_triple_prefix.
    match goal with H : sorted_no_triple_prefix i lv |- _ => destruct H as [Hs Ht] end.
    split.
    + intros j Hj.
      destruct (Z.eq_dec j i) as [Hjeq | Hjne].
      * subst j. lia.
      * apply Hs. lia.
    + intros j Hj. lia.
Qed.

Lemma proof_of_p126_is_sorted_entail_wit_2_3 : p126_is_sorted_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    unfold sorted_no_triple_prefix.
    match goal with H : sorted_no_triple_prefix i lv |- _ => destruct H as [Hs Ht] end.
    split.
    + intros j Hj.
      destruct (Z.eq_dec j i) as [Hjeq | Hjne].
      * subst j. lia.
      * apply Hs. lia.
    + intros j Hj.
      destruct (Z.eq_dec j i) as [Hjeq | Hjne].
      * subst j. intros [Ha Hb].
        match goal with H : Znth i lv 0 <> Znth (i - 2) lv 0 |- _ => apply H; exact Hb end.
      * apply Ht. lia.
Qed.

Lemma proof_of_p126_is_sorted_return_wit_1 : p126_is_sorted_return_wit_1.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    unfold problem_126_spec.
    split.
    + intros _. reflexivity.
    + intros _.
      match goal with
      | H : sorted_no_triple_prefix i lv |- _ =>
        assert (Hi : i = Zlength lv) by lia; rewrite <- Hi; exact H
      end.
Qed.

Lemma proof_of_p126_is_sorted_return_wit_2 : p126_is_sorted_return_wit_2.
Proof.
  pre_process.
  Left.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    unfold problem_126_spec.
    split.
    + intros Hsnt.
      exfalso.
      unfold sorted_no_triple_prefix in Hsnt.
      destruct Hsnt as [_ Htriple].
      assert (Hi : 2 <= i < Zlength lv) by lia.
      pose proof (Htriple i Hi) as Hnotriple.
      apply Hnotriple. split; assumption.
    + intros Hff. discriminate.
Qed.

Lemma proof_of_p126_is_sorted_return_wit_3 : p126_is_sorted_return_wit_3.
Proof.
  pre_process.
  Left.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    unfold problem_126_spec.
    split.
    + intros Hsnt.
      exfalso.
      unfold sorted_no_triple_prefix in Hsnt.
      destruct Hsnt as [Hsorted _].
      assert (Hi : 1 <= i < Zlength lv) by lia.
      pose proof (Hsorted i Hi) as Hle.
      lia.
    + intros Hff. discriminate.
Qed.
