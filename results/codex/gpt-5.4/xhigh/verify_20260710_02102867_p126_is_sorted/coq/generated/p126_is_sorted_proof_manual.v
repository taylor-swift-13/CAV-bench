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
From SimpleC.EE.CAV.verify_20260710_02102867_p126_is_sorted Require Import p126_is_sorted_goal.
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
    + dump_pre_spatial. auto.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold sorted_no_triple_prefix.
      split.
      * intros j Hj. lia.
      * intros j Hj. lia.
Qed.

Lemma proof_of_p126_is_sorted_entail_wit_2_1 : p126_is_sorted_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      match goal with
      | Hsorted : sorted_no_triple_prefix i lv |- _ =>
          unfold sorted_no_triple_prefix in Hsorted;
          destruct Hsorted as [Hord Htriple]
      end.
      unfold sorted_no_triple_prefix.
      split.
      * intros j Hj.
        assert (Hcase : j < i \/ j = i) by lia.
        destruct Hcase as [Hlt | Heq].
        -- assert (1 <= j < i) as Hrange.
           { split; [lia | exact Hlt]. }
           specialize (Hord j Hrange).
           exact Hord.
        -- subst j. lia.
      * intros j Hj.
        assert (Hcase : j < i \/ j = i) by lia.
        destruct Hcase as [Hlt | Heq].
        -- assert (2 <= j < i) as Hrange.
           { split; [lia | exact Hlt]. }
           specialize (Htriple j Hrange).
           exact Htriple.
        -- subst j. intros [Heq1 Heq2]. contradiction.
Qed.

Lemma proof_of_p126_is_sorted_entail_wit_2_2 : p126_is_sorted_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      match goal with
      | Hsorted : sorted_no_triple_prefix i lv |- _ =>
          unfold sorted_no_triple_prefix in Hsorted;
          destruct Hsorted as [Hord Htriple]
      end.
      unfold sorted_no_triple_prefix.
      split.
      * intros j Hj.
        assert (Hcase : j < i \/ j = i) by lia.
        destruct Hcase as [Hlt | Heq].
        -- assert (1 <= j < i) as Hrange.
           { split; [lia | exact Hlt]. }
           specialize (Hord j Hrange).
           exact Hord.
        -- subst j. lia.
      * intros j Hj. lia.
Qed.

Lemma proof_of_p126_is_sorted_entail_wit_2_3 : p126_is_sorted_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      match goal with
      | Hsorted : sorted_no_triple_prefix i lv |- _ =>
          unfold sorted_no_triple_prefix in Hsorted;
          destruct Hsorted as [Hord Htriple]
      end.
      unfold sorted_no_triple_prefix.
      split.
      * intros j Hj.
        assert (Hcase : j < i \/ j = i) by lia.
        destruct Hcase as [Hlt | Heq].
        -- assert (1 <= j < i) as Hrange.
           { split; [lia | exact Hlt]. }
           specialize (Hord j Hrange).
           exact Hord.
        -- subst j. lia.
      * intros j Hj.
        assert (Hcase : j < i \/ j = i) by lia.
        destruct Hcase as [Hlt | Heq].
        -- assert (2 <= j < i) as Hrange.
           { split; [lia | exact Hlt]. }
           specialize (Htriple j Hrange).
           exact Htriple.
        -- subst j. intros [Heq1 Heq2]. contradiction.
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
      assert (Hi : i = Zlength lv) by lia.
      unfold problem_126_spec.
      rewrite <- Hi.
      split.
      * intro Htrue. reflexivity.
      * intro Htrue. exact H5.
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
      * intro Hfull.
        exfalso.
        unfold sorted_no_triple_prefix in Hfull.
        destruct Hfull as [_ Htriple].
        specialize (Htriple i).
        assert (Hrange : 2 <= i < Zlength lv) by lia.
        specialize (Htriple Hrange).
        apply Htriple.
        split; assumption.
      * intro Hfalse. discriminate Hfalse.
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
      * intro Hfull.
        exfalso.
        unfold sorted_no_triple_prefix in Hfull.
        destruct Hfull as [Hord _].
        specialize (Hord i).
        assert (Hrange : 1 <= i < Zlength lv) by lia.
        specialize (Hord Hrange).
        lia.
      * intro Hfalse. discriminate Hfalse.
Qed.
