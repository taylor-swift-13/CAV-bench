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
From SimpleC.EE.CAV.verify_20260621_1125197843_p126_is_sorted Require Import p126_is_sorted_goal.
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
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold sorted_no_triple_prefix.
      split; intros j ?; lia.
Qed.

Lemma proof_of_p126_is_sorted_entail_wit_2 : p126_is_sorted_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_126_spec.
      split; intros Hspec.
      * exfalso.
        destruct Hspec as [Hmono _].
        specialize (Hmono i).
        lia.
      * discriminate.
Qed.

Lemma proof_of_p126_is_sorted_entail_wit_3 : p126_is_sorted_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_126_spec.
      split; intros Hspec.
      * exfalso.
        destruct Hspec as [_ Htriple].
        assert (2 <= i < Zlength lv) by lia.
        specialize (Htriple i H9).
        apply Htriple.
        split; assumption.
      * discriminate.
Qed.

Lemma proof_of_p126_is_sorted_entail_wit_4_1 : p126_is_sorted_entail_wit_4_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold sorted_no_triple_prefix in *.
      destruct H7 as [Hmono Htriple].
      split.
      * intros j Hj.
        destruct (Z.eq_dec j i).
        -- subst j. lia.
        -- apply Hmono. lia.
      * intros j Hj.
        destruct (Z.eq_dec j i).
        -- subst j. intros [Heq1 _]. contradiction.
        -- apply Htriple. lia.
Qed.

Lemma proof_of_p126_is_sorted_entail_wit_4_2 : p126_is_sorted_entail_wit_4_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold sorted_no_triple_prefix in *.
      destruct H6 as [Hmono Htriple].
      split.
      * intros j Hj.
        destruct (Z.eq_dec j i).
        -- subst j. lia.
        -- apply Hmono. lia.
      * intros j Hj. lia.
Qed.

Lemma proof_of_p126_is_sorted_entail_wit_4_3 : p126_is_sorted_entail_wit_4_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold sorted_no_triple_prefix in *.
      destruct H8 as [Hmono Htriple].
      split.
      * intros j Hj.
        destruct (Z.eq_dec j i).
        -- subst j. lia.
        -- apply Hmono. lia.
      * intros j Hj.
        destruct (Z.eq_dec j i).
        -- subst j. intros [_ Heq2]. contradiction.
        -- apply Htriple. lia.
Qed.

Lemma proof_of_p126_is_sorted_entail_wit_6 : p126_is_sorted_entail_wit_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      rewrite <- H2.
      assert (i = lst_size_pre) by lia.
      congruence.
    + dump_pre_spatial.
      assert (Hi : i = Zlength lv) by lia.
      unfold problem_126_spec.
      split; intros _.
      * reflexivity.
      * rewrite <- Hi. assumption.
Qed.
