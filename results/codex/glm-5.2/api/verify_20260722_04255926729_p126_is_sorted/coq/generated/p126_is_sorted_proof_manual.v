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
From SimpleC.EE.CAV.verify_20260722_04255926729_p126_is_sorted Require Import p126_is_sorted_goal.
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
  split_pures.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H1.
    + unfold sorted_no_triple_prefix. split; intros j Hj; lia.
Qed.

Lemma proof_of_p126_is_sorted_entail_wit_2_1 : p126_is_sorted_entail_wit_2_1.
Proof.
  pre_process.
  split_pures.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + unfold sorted_no_triple_prefix.
      match goal with H : sorted_no_triple_prefix i lv |- _ => unfold sorted_no_triple_prefix in H; destruct H as [Hs Ht] end.
      split.
      * intros j Hj.
        assert (Hji : j < i \/ j = i) by lia.
        destruct Hji as [Hjlt | Hjeq].
        -- apply Hs. lia.
        -- subst j. lia.
      * intros j Hj.
        assert (Hji : j < i \/ j = i) by lia.
        destruct Hji as [Hjlt | Hjeq].
        -- apply Ht. lia.
        -- subst j. intro Htriple. destruct Htriple as [Heq1 Heq2].
           exfalso. apply H. exact Heq1.
Qed.

Lemma proof_of_p126_is_sorted_entail_wit_2_2 : p126_is_sorted_entail_wit_2_2.
Proof.
  pre_process.
  split_pures.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + unfold sorted_no_triple_prefix.
      match goal with H : sorted_no_triple_prefix i lv |- _ => unfold sorted_no_triple_prefix in H; destruct H as [Hs Ht] end.
      split.
      * intros j Hj.
        assert (Hji : j < i \/ j = i) by lia.
        destruct Hji as [Hjlt | Hjeq].
        -- apply Hs. lia.
        -- subst j. lia.
      * intros j Hj.
        assert (Hji : j < i \/ j = i) by lia.
        destruct Hji as [Hjlt | Hjeq].
        -- apply Ht. lia.
        -- subst j. intro Htriple. exfalso. lia.
Qed.

Lemma proof_of_p126_is_sorted_entail_wit_2_3 : p126_is_sorted_entail_wit_2_3.
Proof.
  pre_process.
  split_pures.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + unfold sorted_no_triple_prefix.
      match goal with H : sorted_no_triple_prefix i lv |- _ => unfold sorted_no_triple_prefix in H; destruct H as [Hs Ht] end.
      split.
      * intros j Hj.
        assert (Hji : j < i \/ j = i) by lia.
        destruct Hji as [Hjlt | Hjeq].
        -- apply Hs. lia.
        -- subst j. lia.
      * intros j Hj.
        assert (Hji : j < i \/ j = i) by lia.
        destruct Hji as [Hjlt | Hjeq].
        -- apply Ht. lia.
        -- subst j. intro Htriple. destruct Htriple as [Heq1 Heq2].
           exfalso. apply H. exact Heq2.
Qed.

Lemma proof_of_p126_is_sorted_return_wit_1 : p126_is_sorted_return_wit_1.
Proof.
  pre_process.
  right.
  split.
  - unfold coq_prop. lia.
  - split.
    + unfold coq_prop.
      unfold problem_126_spec.
      assert (Hi : i = lst_size_pre) by lia.
      rewrite Hi in H3.
      rewrite H2 in H3.
      split.
      * intros _. reflexivity.
      * intros _. exact H3.
    + exact H4.
Qed.

Lemma proof_of_p126_is_sorted_return_wit_2 : p126_is_sorted_return_wit_2.
Proof.
  pre_process.
  left.
  split.
  - unfold coq_prop. reflexivity.
  - split.
    + unfold coq_prop.
      unfold problem_126_spec.
      split.
      * intro Hsorted.
        exfalso.
        unfold sorted_no_triple_prefix in Hsorted.
        destruct Hsorted as [_ Hnotriple].
        assert (Hirange : 2 <= i < Zlength lv).
        { split. lia. rewrite <- H6. exact H3. }
        apply (Hnotriple i Hirange).
        split. exact H0. exact H.
      * intro Hfalse. discriminate.
    + exact H8.
Qed.

Lemma proof_of_p126_is_sorted_return_wit_3 : p126_is_sorted_return_wit_3.
Proof.
  pre_process.
  left.
  split.
  - unfold coq_prop. reflexivity.
  - split.
    + unfold coq_prop.
      unfold problem_126_spec.
      split.
      * intro Hsorted.
        exfalso.
        unfold sorted_no_triple_prefix in Hsorted.
        destruct Hsorted as [Hsorted' _].
        assert (Hirange : 1 <= i < Zlength lv).
        { split. lia. rewrite <- H3. exact H0. }
        specialize (Hsorted' i Hirange).
        lia.
      * intro Hfalse. discriminate.
    + exact H5.
Qed.
