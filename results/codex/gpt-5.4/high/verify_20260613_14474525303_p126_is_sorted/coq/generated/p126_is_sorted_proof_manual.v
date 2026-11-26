Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
Require Import Lia.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260613_14474525303_p126_is_sorted Require Import p126_is_sorted_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string.
Local Open Scope list.
Import naive_C_Rules.
Require Import p126_is_sorted.
Local Open Scope sac.

Lemma proof_of_p126_is_sorted_entail_wit_1 : p126_is_sorted_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - entailer!.
    unfold sorted_no_triple_prefix.
    split; intros j Hj; lia.
Qed.

Lemma proof_of_p126_is_sorted_entail_wit_2_1 : p126_is_sorted_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - entailer!.
    match goal with
    | Hprefix: sorted_no_triple_prefix i lv |- _ =>
        destruct Hprefix as [Hsorted Hno_triple]
    end.
    split.
    + intros j Hj.
      assert (Hjcase: j = i \/ j < i) by lia.
      destruct Hjcase as [-> | Hjlt].
      * lia.
      * apply Hsorted; lia.
    + intros j Hj.
      assert (Hjcase: j = i \/ j < i) by lia.
      destruct Hjcase as [-> | Hjlt].
      * intros [Heq1 _].
        match goal with
        | Hneq: Znth i lv 0 <> Znth (i - 1) lv 0 |- _ => contradiction
        end.
      * apply Hno_triple; lia.
Qed.

Lemma proof_of_p126_is_sorted_entail_wit_2_2 : p126_is_sorted_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - entailer!.
    unfold sorted_no_triple_prefix in *.
    assert (i = 1) by lia.
    subst i.
    split.
    + intros j Hj.
      assert (j = 1) by lia.
      subst j.
      replace (1 - 1) with 0 by lia.
      replace (1 - 1) with 0 in H0 by lia.
      lia.
    + intros j Hj.
      lia.
Qed.

Lemma proof_of_p126_is_sorted_entail_wit_2_3 : p126_is_sorted_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - entailer!.
    match goal with
    | Hprefix: sorted_no_triple_prefix i lv |- _ =>
        destruct Hprefix as [Hsorted Hno_triple]
    end.
    split.
    + intros j Hj.
      assert (Hjcase: j = i \/ j < i) by lia.
      destruct Hjcase as [-> | Hjlt].
      * lia.
      * apply Hsorted; lia.
    + intros j Hj.
      assert (Hjcase: j = i \/ j < i) by lia.
      destruct Hjcase as [-> | Hjlt].
      * intros [_ Heq2].
        match goal with
        | Hneq: Znth i lv 0 <> Znth (i - 2) lv 0 |- _ => contradiction
        end.
      * apply Hno_triple; lia.
Qed.

Lemma proof_of_p126_is_sorted_return_wit_1 : p126_is_sorted_return_wit_1.
Proof.
  pre_process.
  right.
  unfold andp; simpl.
  split.
  - discriminate.
  - split.
    + unfold problem_126_spec.
      match goal with
      | Hprefix: sorted_no_triple_prefix i lv, Hlen: lst_size_pre = Zlength lv |- _ =>
          pose proof Hprefix as Hprefix_full;
          assert (Hi : i = Zlength lv) by lia;
          rewrite Hi in Hprefix_full
      end.
      split.
      * intros _. reflexivity.
      * intros _. exact Hprefix_full.
    + match goal with
      | Hsp: IntArray.full lst_pre lst_size_pre lv m |- _ => exact Hsp
      end.
Qed.

Lemma proof_of_p126_is_sorted_return_wit_2 : p126_is_sorted_return_wit_2.
Proof.
  pre_process.
  left.
  unfold andp; simpl.
  split.
  - reflexivity.
  - split.
    + unfold problem_126_spec.
      split.
      * intros Hfull.
        exfalso.
        unfold sorted_no_triple_prefix in Hfull.
        destruct Hfull as [_ Hno_triple].
        match goal with
        | Hlen: lst_size_pre = Zlength lv |- _ =>
            assert (Hrange : 2 <= i < Zlength lv) by lia;
            specialize (Hno_triple i Hrange)
        end.
        apply Hno_triple.
        split.
        -- match goal with
           | Heq: Znth i lv 0 = Znth (i - 1) lv 0 |- _ => exact Heq
           end.
        -- match goal with
           | Heq: Znth i lv 0 = Znth (i - 2) lv 0 |- _ => exact Heq
           end.
      * intros Hfalse.
        discriminate Hfalse.
    + match goal with
      | Hsp: IntArray.full lst_pre lst_size_pre lv m |- _ => exact Hsp
      end.
Qed.

Lemma proof_of_p126_is_sorted_return_wit_3 : p126_is_sorted_return_wit_3.
Proof.
  pre_process.
  left.
  unfold andp; simpl.
  split.
  - reflexivity.
  - split.
    + unfold problem_126_spec.
      split.
      * intros Hfull.
        exfalso.
        unfold sorted_no_triple_prefix in Hfull.
        destruct Hfull as [Hsorted _].
        match goal with
        | Hlen: lst_size_pre = Zlength lv |- _ =>
            assert (Hrange : 1 <= i < Zlength lv) by lia;
            specialize (Hsorted i Hrange)
        end.
        lia.
      * intros Hfalse.
        discriminate Hfalse.
    + match goal with
      | Hsp: IntArray.full lst_pre lst_size_pre lv m |- _ => exact Hsp
      end.
Qed.
