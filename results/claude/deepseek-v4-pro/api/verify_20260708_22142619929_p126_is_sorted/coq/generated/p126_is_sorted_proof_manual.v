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
From SimpleC.EE.CAV.verify_20260708_22142619929_p126_is_sorted Require Import p126_is_sorted_goal.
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
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold sorted_no_triple_prefix.
      split; intros j Hj; lia.
Qed.

Lemma proof_of_p126_is_sorted_entail_wit_2_1 : p126_is_sorted_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold sorted_no_triple_prefix in *.
      destruct H6 as [Hsorted Hnotriple].
      split.
      * intros j Hj.
        destruct (Z.eq_dec j i).
        -- subst j. lia.
        -- apply Hsorted. lia.
      * intros j Hj.
        destruct (Z.eq_dec j i).
        -- subst j.
           intro Hcontra. destruct Hcontra as [Heq1 Heq2].
           apply H. exact Heq1.
        -- apply Hnotriple. lia.
Qed.

Lemma proof_of_p126_is_sorted_entail_wit_2_2 : p126_is_sorted_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold sorted_no_triple_prefix in *.
      destruct H5 as [Hsorted Hnotriple].
      split.
      * intros j Hj.
        destruct (Z.eq_dec j i).
        -- subst j. lia.
        -- apply Hsorted. lia.
      * intros j Hj.
        destruct (Z.eq_dec j i).
        -- subst j. lia.
        -- apply Hnotriple. lia.
Qed.

Lemma proof_of_p126_is_sorted_entail_wit_2_3 : p126_is_sorted_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold sorted_no_triple_prefix in *.
      destruct H7 as [Hsorted Hnotriple].
      split.
      * intros j Hj.
        destruct (Z.eq_dec j i).
        -- subst j. lia.
        -- apply Hsorted. lia.
      * intros j Hj.
        destruct (Z.eq_dec j i).
        -- subst j.
           intro Hcontra. destruct Hcontra as [Heq1 Heq2].
           apply H. exact Heq2.
        -- apply Hnotriple. lia.
Qed.

Lemma proof_of_p126_is_sorted_return_wit_1 : p126_is_sorted_return_wit_1.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. discriminate.
    + dump_pre_spatial.
      unfold problem_126_spec.
      split.
      * intros. reflexivity.
      * intros _.
        assert (i = lst_size_pre) by lia.
        subst i. rewrite <- H0. exact H3.
Qed.

Lemma proof_of_p126_is_sorted_return_wit_2 : p126_is_sorted_return_wit_2.
Proof.
  pre_process.
  Left.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      unfold problem_126_spec.
      split.
      * intros Hcontra.
        exfalso.
        unfold sorted_no_triple_prefix in Hcontra.
        destruct Hcontra as [_ Hnotriple].
        assert (Hi_range: 2 <= i < Zlength lv).
        { rewrite <- H4. lia. }
        apply (Hnotriple i Hi_range).
        split; [exact H0 | exact H].
      * intros Hfalse. discriminate Hfalse.
Qed.

Lemma proof_of_p126_is_sorted_return_wit_3 : p126_is_sorted_return_wit_3.
Proof.
  pre_process.
  Left.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      unfold problem_126_spec.
      split.
      * intros Hcontra.
        exfalso.
        unfold sorted_no_triple_prefix in Hcontra.
        destruct Hcontra as [Hsorted _].
        assert (Hi_range: 1 <= i < Zlength lv).
        { rewrite <- H1. lia. }
        pose proof (Hsorted i Hi_range) as Hle.
        apply Zle_not_lt in Hle.
        apply Hle. exact H.
      * intros Hfalse. discriminate Hfalse.
Qed.
