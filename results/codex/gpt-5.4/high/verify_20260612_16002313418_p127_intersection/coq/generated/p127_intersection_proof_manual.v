Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
Require Import Lia.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260612_16002313418_p127_intersection Require Import p127_intersection_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
From SimpleC.EE.CAV.verify_20260612_16002313418_p127_intersection Require Import p127_intersection_case_spec.
Local Open Scope sac.

Lemma proof_of_p127_intersection_safety_wit_5 : p127_intersection_safety_wit_5.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    subst.
    match goal with
    | H: interval_int_range i2 |- _ =>
        pose proof H as Hi2;
        unfold interval_int_range in Hi2;
        destruct Hi2 as [_ Hi2];
        assert (-1000000000 <= Znth 0 i2 0 <= 1000000000) by (apply Hi2; lia);
        assert (-1000000000 <= Znth 1 i2 0 <= 1000000000) by (apply Hi2; lia);
        lia
    end.
  - dump_pre_spatial.
    subst.
    match goal with
    | H: interval_int_range i2 |- _ =>
        pose proof H as Hi2;
        unfold interval_int_range in Hi2;
        destruct Hi2 as [_ Hi2];
        assert (-1000000000 <= Znth 0 i2 0 <= 1000000000) by (apply Hi2; lia);
        assert (-1000000000 <= Znth 1 i2 0 <= 1000000000) by (apply Hi2; lia);
        lia
    end.
Qed.

Lemma proof_of_p127_intersection_safety_wit_6 : p127_intersection_safety_wit_6.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    subst.
    match goal with
    | H1: interval_int_range i1, H2: interval_int_range i2 |- _ =>
        pose proof H1 as Hi1;
        pose proof H2 as Hi2;
        unfold interval_int_range in Hi1, Hi2;
        destruct Hi1 as [_ Hi1];
        destruct Hi2 as [_ Hi2];
        assert (-1000000000 <= Znth 0 i1 0 <= 1000000000) by (apply Hi1; lia);
        assert (-1000000000 <= Znth 1 i2 0 <= 1000000000) by (apply Hi2; lia);
        lia
    end.
  - dump_pre_spatial.
    subst.
    match goal with
    | H1: interval_int_range i1, H2: interval_int_range i2 |- _ =>
        pose proof H1 as Hi1;
        pose proof H2 as Hi2;
        unfold interval_int_range in Hi1, Hi2;
        destruct Hi1 as [_ Hi1];
        destruct Hi2 as [_ Hi2];
        assert (-1000000000 <= Znth 0 i1 0 <= 1000000000) by (apply Hi1; lia);
        assert (-1000000000 <= Znth 1 i2 0 <= 1000000000) by (apply Hi2; lia);
        lia
    end.
Qed.

Lemma proof_of_p127_intersection_safety_wit_7 : p127_intersection_safety_wit_7.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    subst.
    match goal with
    | H1: interval_int_range i1, H2: interval_int_range i2 |- _ =>
        pose proof H1 as Hi1;
        pose proof H2 as Hi2;
        unfold interval_int_range in Hi1, Hi2;
        destruct Hi1 as [_ Hi1];
        destruct Hi2 as [_ Hi2];
        assert (-1000000000 <= Znth 1 i1 0 <= 1000000000) by (apply Hi1; lia);
        assert (-1000000000 <= Znth 0 i2 0 <= 1000000000) by (apply Hi2; lia);
        lia
    end.
  - dump_pre_spatial.
    subst.
    match goal with
    | H1: interval_int_range i1, H2: interval_int_range i2 |- _ =>
        pose proof H1 as Hi1;
        pose proof H2 as Hi2;
        unfold interval_int_range in Hi1, Hi2;
        destruct Hi1 as [_ Hi1];
        destruct Hi2 as [_ Hi2];
        assert (-1000000000 <= Znth 1 i1 0 <= 1000000000) by (apply Hi1; lia);
        assert (-1000000000 <= Znth 0 i2 0 <= 1000000000) by (apply Hi2; lia);
        lia
    end.
Qed.

Lemma proof_of_p127_intersection_safety_wit_8 : p127_intersection_safety_wit_8.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    subst.
    match goal with
    | H: interval_int_range i1 |- _ =>
        pose proof H as Hi1;
        unfold interval_int_range in Hi1;
        destruct Hi1 as [_ Hi1];
        assert (-1000000000 <= Znth 0 i1 0 <= 1000000000) by (apply Hi1; lia);
        assert (-1000000000 <= Znth 1 i1 0 <= 1000000000) by (apply Hi1; lia);
        lia
    end.
  - dump_pre_spatial.
    subst.
    match goal with
    | H: interval_int_range i1 |- _ =>
        pose proof H as Hi1;
        unfold interval_int_range in Hi1;
        destruct Hi1 as [_ Hi1];
        assert (-1000000000 <= Znth 0 i1 0 <= 1000000000) by (apply Hi1; lia);
        assert (-1000000000 <= Znth 1 i1 0 <= 1000000000) by (apply Hi1; lia);
        lia
    end.
Qed.

Lemma proof_of_p127_intersection_safety_wit_12 : p127_intersection_safety_wit_12.
Proof.
  pre_process.
Qed.

Lemma proof_of_p127_intersection_entail_wit_2_1 : p127_intersection_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - repeat split_pures; dump_pre_spatial; subst; try reflexivity; try assumption.
    + unfold inter_start. simpl. symmetry. apply Z.max_r. lia.
    + unfold inter_end. simpl. symmetry. apply Z.min_r. lia.
    + unfold inter_len, inter_start, inter_end. simpl.
      rewrite Z.max_r by lia.
      rewrite Z.min_r by lia.
      lia.
    + pose proof H5 as Hi2.
      unfold interval_int_range in Hi2.
      destruct Hi2 as [_ Hi2].
      assert (-1000000000 <= Znth 0 i2 0 <= 1000000000) by (apply Hi2; lia).
      assert (-1000000000 <= Znth 1 i2 0 <= 1000000000) by (apply Hi2; lia).
      lia.
    + pose proof H5 as Hi2.
      unfold interval_int_range in Hi2.
      destruct Hi2 as [_ Hi2].
      assert (-1000000000 <= Znth 0 i2 0 <= 1000000000) by (apply Hi2; lia).
      assert (-1000000000 <= Znth 1 i2 0 <= 1000000000) by (apply Hi2; lia).
      lia.
Qed.

Lemma proof_of_p127_intersection_entail_wit_2_2 : p127_intersection_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - repeat split_pures; dump_pre_spatial; subst; try reflexivity; try assumption.
    + unfold inter_start. simpl. symmetry. apply Z.max_l. lia.
    + unfold inter_end. simpl. symmetry. apply Z.min_r. lia.
    + unfold inter_len, inter_start, inter_end. simpl.
      rewrite Z.max_l by lia.
      rewrite Z.min_r by lia.
      lia.
    + pose proof H4 as Hi1.
      pose proof H5 as Hi2.
      unfold interval_int_range in Hi1, Hi2.
      destruct Hi1 as [_ Hi1].
      destruct Hi2 as [_ Hi2].
      assert (-1000000000 <= Znth 0 i1 0 <= 1000000000) by (apply Hi1; lia).
      assert (-1000000000 <= Znth 1 i2 0 <= 1000000000) by (apply Hi2; lia).
      lia.
    + pose proof H4 as Hi1.
      pose proof H5 as Hi2.
      unfold interval_int_range in Hi1, Hi2.
      destruct Hi1 as [_ Hi1].
      destruct Hi2 as [_ Hi2].
      assert (-1000000000 <= Znth 0 i1 0 <= 1000000000) by (apply Hi1; lia).
      assert (-1000000000 <= Znth 1 i2 0 <= 1000000000) by (apply Hi2; lia).
      lia.
Qed.

Lemma proof_of_p127_intersection_entail_wit_2_3 : p127_intersection_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - repeat split_pures; dump_pre_spatial; subst; try reflexivity; try assumption.
    + unfold inter_start. simpl. symmetry. apply Z.max_r. lia.
    + unfold inter_end. simpl. symmetry. apply Z.min_l. lia.
    + unfold inter_len, inter_start, inter_end. simpl.
      rewrite Z.max_r by lia.
      rewrite Z.min_l by lia.
      lia.
    + pose proof H4 as Hi1.
      pose proof H5 as Hi2.
      unfold interval_int_range in Hi1, Hi2.
      destruct Hi1 as [_ Hi1].
      destruct Hi2 as [_ Hi2].
      assert (-1000000000 <= Znth 1 i1 0 <= 1000000000) by (apply Hi1; lia).
      assert (-1000000000 <= Znth 0 i2 0 <= 1000000000) by (apply Hi2; lia).
      lia.
    + pose proof H4 as Hi1.
      pose proof H5 as Hi2.
      unfold interval_int_range in Hi1, Hi2.
      destruct Hi1 as [_ Hi1].
      destruct Hi2 as [_ Hi2].
      assert (-1000000000 <= Znth 1 i1 0 <= 1000000000) by (apply Hi1; lia).
      assert (-1000000000 <= Znth 0 i2 0 <= 1000000000) by (apply Hi2; lia).
      lia.
Qed.

Lemma proof_of_p127_intersection_entail_wit_2_4 : p127_intersection_entail_wit_2_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - repeat split_pures; dump_pre_spatial; subst; try reflexivity; try assumption.
    + unfold inter_start. simpl. symmetry. apply Z.max_l. lia.
    + unfold inter_end. simpl. symmetry. apply Z.min_l. lia.
    + unfold inter_len, inter_start, inter_end. simpl.
      rewrite Z.max_l by lia.
      rewrite Z.min_l by lia.
      lia.
    + pose proof H4 as Hi1.
      unfold interval_int_range in Hi1.
      destruct Hi1 as [_ Hi1].
      assert (-1000000000 <= Znth 0 i1 0 <= 1000000000) by (apply Hi1; lia).
      assert (-1000000000 <= Znth 1 i1 0 <= 1000000000) by (apply Hi1; lia).
      lia.
    + pose proof H4 as Hi1.
      unfold interval_int_range in Hi1.
      destruct Hi1 as [_ Hi1].
      assert (-1000000000 <= Znth 0 i1 0 <= 1000000000) by (apply Hi1; lia).
      assert (-1000000000 <= Znth 1 i1 0 <= 1000000000) by (apply Hi1; lia).
      lia.
Qed.

Lemma proof_of_p127_intersection_entail_wit_3 : p127_intersection_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - repeat split_pures;
      dump_pre_spatial;
      subst;
      try reflexivity;
      try assumption;
      try lia.
    unfold problem_127_spec.
    right.
    split; [reflexivity |].
    right.
    unfold not, prime_len.
    intros [? _].
    lia.
Qed.

Lemma proof_of_p127_intersection_entail_wit_4 : p127_intersection_entail_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - repeat split_pures;
      dump_pre_spatial;
      subst;
      try reflexivity;
      try assumption;
      try lia.
    unfold prime_prefix.
    intros d Hd.
    lia.
Qed.

Lemma proof_of_p127_intersection_entail_wit_6 : p127_intersection_entail_wit_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - repeat split_pures;
      dump_pre_spatial;
      subst;
      try reflexivity;
      try assumption;
      try lia.
    unfold problem_127_spec.
    right.
    split; [reflexivity |].
    right.
    unfold not, prime_len.
    intros [_ Hprime].
    specialize (Hprime i).
    assert (2 <= i /\ i * i <= inter_len i1 i2) by (unfold inter_len; lia).
    specialize (Hprime H0).
    contradiction.
Qed.

Lemma proof_of_p127_intersection_entail_wit_7 : p127_intersection_entail_wit_7.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - repeat split_pures;
      dump_pre_spatial;
      subst;
      try reflexivity;
      try assumption;
      try lia.
    + destruct H3 as [_ Hi1].
      destruct H4 as [_ Hi2].
      pose proof (Hi1 0 ltac:(lia)) as Hi10.
      pose proof (Hi1 1 ltac:(lia)) as Hi11.
      pose proof (Hi2 0 ltac:(lia)) as Hi20.
      pose proof (Hi2 1 ltac:(lia)) as Hi21.
      unfold inter_len, inter_end, inter_start.
      destruct (Z_le_gt_dec (Znth 0 i1 0) (Znth 0 i2 0));
      destruct (Z_le_gt_dec (Znth 1 i1 0) (Znth 1 i2 0));
      rewrite ?Z.max_r by lia;
      rewrite ?Z.max_l by lia;
      rewrite ?Z.min_l by lia;
      rewrite ?Z.min_r by lia;
      lia.
    + unfold prime_prefix in H16 |- *.
      intros d Hd.
      destruct (Z_lt_ge_dec d i).
      * apply H16. lia.
      * assert (d = i) by lia.
        subst d.
        exact H.
Qed.

Lemma proof_of_p127_intersection_entail_wit_8 : p127_intersection_entail_wit_8.
Proof.
  pre_process.
Qed.

Lemma proof_of_p127_intersection_entail_wit_9 : p127_intersection_entail_wit_9.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - repeat split_pures;
      dump_pre_spatial;
      subst;
      try reflexivity;
      try assumption;
      try lia.
    unfold problem_127_spec.
    left.
    split; [reflexivity |].
    split.
    + unfold inter_len in H12. lia.
    + unfold prime_len.
      split; [lia |].
      intros d [Hd2 Hd_sq].
      unfold prime_prefix in H17.
      assert (d < i) by lia.
      apply H17.
      lia.
Qed.
