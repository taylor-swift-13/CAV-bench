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
From SimpleC.EE.CAV.verify_20260615_18204427663_p126_is_sorted Require Import p126_is_sorted_goal.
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
  unfold sorted_no_triple_prefix.
  entailer!.
Qed.

Lemma proof_of_p126_is_sorted_entail_wit_2_1 : p126_is_sorted_entail_wit_2_1.
Proof.
  pre_process.
  unfold sorted_no_triple_prefix in H9 |- *.
  destruct H9 as [Hsorted Htriple].
  split_pure_spatial.
  - cancel.
  - entailer!.
    + intros j Hj.
      assert (j < i \/ j = i) by lia.
      destruct H9 as [Hlt | ->].
      * apply Hsorted; lia.
      * lia.
    + intros j Hj.
      assert (j < i \/ j = i) by lia.
      destruct H9 as [Hlt | ->].
      * apply Htriple; lia.
      * intros [Heq1 Heq2].
        apply H.
        exact Heq1.
Qed.

Lemma proof_of_p126_is_sorted_entail_wit_2_2 : p126_is_sorted_entail_wit_2_2.
Proof.
  pre_process.
  unfold sorted_no_triple_prefix in H8 |- *.
  destruct H8 as [Hsorted Htriple].
  split_pure_spatial.
  - cancel.
  - entailer!.
    + intros j Hj.
      assert (j = i) by lia.
      subst j.
      lia.
Qed.

Lemma proof_of_p126_is_sorted_entail_wit_2_3 : p126_is_sorted_entail_wit_2_3.
Proof.
  pre_process.
  unfold sorted_no_triple_prefix in H10 |- *.
  destruct H10 as [Hsorted Htriple].
  split_pure_spatial.
  - cancel.
  - entailer!.
    + intros j Hj.
      assert (j < i \/ j = i) by lia.
      destruct H10 as [Hlt | ->].
      * apply Hsorted; lia.
      * rewrite H0.
        lia.
    + intros j Hj.
      assert (j < i \/ j = i) by lia.
      destruct H10 as [Hlt | ->].
      * apply Htriple; lia.
      * intros [Heq1 Heq2].
        apply H.
        exact Heq2.
Qed.

Lemma proof_of_p126_is_sorted_return_wit_1 : p126_is_sorted_return_wit_1.
Proof.
  pre_process.
  Right.
  unfold problem_126_spec.
  entailer!.
  split.
  - intro Htmp. reflexivity.
  - intro Htmp.
    assert (i = lst_size_pre) by lia.
    subst i.
    rewrite <- H2.
    exact H6.
Qed.

Lemma proof_of_p126_is_sorted_return_wit_2 : p126_is_sorted_return_wit_2.
Proof.
  pre_process.
  Left.
  unfold problem_126_spec.
  entailer!.
  split.
  - intro Hbad.
    exfalso.
    unfold sorted_no_triple_prefix in Hbad.
    destruct Hbad as [_ Hbad].
    specialize (Hbad i).
    assert (2 <= i < Zlength lv) by (rewrite <- H6; lia).
    specialize (Hbad H11).
    apply Hbad.
    split; assumption.
  - intro Hfalse.
    discriminate Hfalse.
Qed.

Lemma proof_of_p126_is_sorted_return_wit_3 : p126_is_sorted_return_wit_3.
Proof.
  pre_process.
  Left.
  unfold problem_126_spec.
  entailer!.
  split.
  - intro Hbad.
    exfalso.
    unfold sorted_no_triple_prefix in Hbad.
    destruct Hbad as [Hbad _].
    specialize (Hbad i).
    assert (1 <= i < Zlength lv) by (rewrite <- H3; lia).
    specialize (Hbad H8).
    lia.
  - intro Hfalse.
    discriminate Hfalse.
Qed.
