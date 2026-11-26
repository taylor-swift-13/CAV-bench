Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260613_15472529317_p126_is_sorted Require Import p126_is_sorted_goal.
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
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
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
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold sorted_no_triple_prefix in H6 |- *.
      destruct H6 as [Hsorted Htriple].
      split.
      * intros j Hj.
        destruct (Z.eq_dec j i) as [Hji | Hji].
        -- subst j. lia.
        -- apply Hsorted. lia.
      * intros j Hj.
        destruct (Z.eq_dec j i) as [Hji | Hji].
        -- subst j. intro Hcontra. destruct Hcontra as [Heq1 Heq2].
           exfalso. apply H. exact Heq1.
        -- apply Htriple. lia.
Qed.

Lemma proof_of_p126_is_sorted_entail_wit_2_2 : p126_is_sorted_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold sorted_no_triple_prefix in H5 |- *.
      destruct H5 as [Hsorted _].
      split.
      * intros j Hj.
        assert (Hi : i = 1) by lia.
        subst i. replace j with 1 by lia.
        lia.
      * intros j Hj. lia.
Qed.

Lemma proof_of_p126_is_sorted_entail_wit_2_3 : p126_is_sorted_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold sorted_no_triple_prefix in H7 |- *.
      destruct H7 as [Hsorted Htriple].
      split.
      * intros j Hj.
        destruct (Z.eq_dec j i) as [Hji | Hji].
        -- subst j. lia.
        -- apply Hsorted. lia.
      * intros j Hj.
        destruct (Z.eq_dec j i) as [Hji | Hji].
        -- subst j. intro Hcontra. destruct Hcontra as [Heq1 Heq2].
           exfalso. apply H. exact Heq2.
        -- apply Htriple. lia.
Qed.

Lemma proof_of_p126_is_sorted_return_wit_1 : p126_is_sorted_return_wit_1.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold problem_126_spec.
      split.
      * intros _. reflexivity.
      * intros _. 
        assert (Hi : i = Zlength lv) by lia.
        subst i.
        apply H3.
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
      * intros Hsorted.
        unfold sorted_no_triple_prefix in Hsorted.
        destruct Hsorted as [_ Htriple].
        assert (Hcontra : ~ (Znth i lv 0 = Znth (i - 1) lv 0 /\
                             Znth i lv 0 = Znth (i - 2) lv 0)).
        { apply Htriple. lia. }
        exfalso. apply Hcontra. split; assumption.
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
      * intros Hsorted.
        unfold sorted_no_triple_prefix in Hsorted.
        destruct Hsorted as [Hsorted _].
        assert (Hcontra : Znth (i - 1) lv 0 <= Znth i lv 0).
        { apply Hsorted. lia. }
        lia.
      * intros Hfalse. discriminate Hfalse.
Qed.
