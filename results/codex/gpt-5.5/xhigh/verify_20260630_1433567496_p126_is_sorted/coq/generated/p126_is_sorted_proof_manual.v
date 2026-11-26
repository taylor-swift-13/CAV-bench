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
From SimpleC.EE.CAV.verify_20260630_1433567496_p126_is_sorted Require Import p126_is_sorted_goal.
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
  - split_pures; try (dump_pre_spatial; try assumption; try lia).
    unfold sorted_no_triple_prefix.
    split; intros j ?; lia.
Qed.

Lemma proof_of_p126_is_sorted_entail_wit_2 : p126_is_sorted_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures; try (dump_pre_spatial; try assumption; try lia).
    unfold problem_126_spec.
    split.
    + intro Hfull.
      destruct Hfull as [Hmono _].
      specialize (Hmono i).
      assert (1 <= i < Zlength lv) by lia.
      specialize (Hmono H9).
      lia.
    + intro Hfalse.
      discriminate Hfalse.
Qed.

Lemma proof_of_p126_is_sorted_entail_wit_3 : p126_is_sorted_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures; try (dump_pre_spatial; try assumption; try lia).
    unfold problem_126_spec.
    split.
    + intro Hfull.
      destruct Hfull as [_ Hnot].
      specialize (Hnot i).
      assert (2 <= i < Zlength lv) by lia.
      specialize (Hnot H12).
      exfalso.
      apply Hnot.
      split; assumption.
    + intro Hfalse.
      discriminate Hfalse.
Qed.

Lemma proof_of_p126_is_sorted_entail_wit_4_1 : p126_is_sorted_entail_wit_4_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures; try (dump_pre_spatial; try assumption; try lia).
    destruct H10 as [Hmono Hnot].
    unfold sorted_no_triple_prefix.
    split.
    + intros j Hj.
      assert (j < i \/ j = i) as [Hji | Hji] by lia.
      * apply Hmono; lia.
      * subst j; lia.
    + intros j Hj.
      assert (j < i \/ j = i) as [Hji | Hji] by lia.
      * apply Hnot; lia.
      * subst j.
        intro Htriple.
        destruct Htriple as [Heq _].
        contradiction.
Qed.

Lemma proof_of_p126_is_sorted_entail_wit_4_2 : p126_is_sorted_entail_wit_4_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures; try (dump_pre_spatial; try assumption; try lia).
    destruct H9 as [Hmono Hnot].
    unfold sorted_no_triple_prefix.
    split.
    + intros j Hj.
      assert (j < i \/ j = i) as [Hji | Hji] by lia.
      * apply Hmono; lia.
      * subst j; lia.
    + intros j Hj.
      assert (j < i \/ j = i) as [Hji | Hji] by lia.
      * apply Hnot; lia.
      * subst j; lia.
Qed.

Lemma proof_of_p126_is_sorted_entail_wit_4_3 : p126_is_sorted_entail_wit_4_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures; try (dump_pre_spatial; try assumption; try lia).
    destruct H11 as [Hmono Hnot].
    unfold sorted_no_triple_prefix.
    split.
    + intros j Hj.
      assert (j < i \/ j = i) as [Hji | Hji] by lia.
      * apply Hmono; lia.
      * subst j; lia.
    + intros j Hj.
      assert (j < i \/ j = i) as [Hji | Hji] by lia.
      * apply Hnot; lia.
      * subst j.
        intro Htriple.
        destruct Htriple as [_ Heq].
        contradiction.
Qed.

Lemma proof_of_p126_is_sorted_entail_wit_6 : p126_is_sorted_entail_wit_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures; try (dump_pre_spatial; try assumption; try lia).
    + replace lst_size_pre with i by lia.
      assumption.
    + unfold problem_126_spec.
      split.
      * intro Hprefix; reflexivity.
      * intro Htrue.
        replace (Zlength lv) with i by lia.
        assumption.
Qed.
