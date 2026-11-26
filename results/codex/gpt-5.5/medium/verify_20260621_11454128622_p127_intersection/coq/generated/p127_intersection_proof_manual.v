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
From SimpleC.EE.CAV.verify_20260621_11454128622_p127_intersection Require Import p127_intersection_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p127_intersection.
Local Open Scope sac.

Lemma proof_of_p127_intersection_safety_wit_5 : p127_intersection_safety_wit_5.
Proof.
  pre_process; entailer!.
  all:
    subst; unfold inter_start, inter_end in *;
    unfold interval_int_range in *;
    destruct H2 as [_ H2_range]; destruct H3 as [_ H3_range];
    pose proof (H2_range 0 ltac:(lia)) as H2_0;
    pose proof (H2_range 1 ltac:(lia)) as H2_1;
    pose proof (H3_range 0 ltac:(lia)) as H3_0;
    pose proof (H3_range 1 ltac:(lia)) as H3_1;
    pose proof (Z.max_spec (Znth 0 i1 0) (Znth 0 i2 0)) as Hmax;
    pose proof (Z.min_spec (Znth 1 i1 0) (Znth 1 i2 0)) as Hmin;
    destruct Hmax as [[_ Hmax] | [_ Hmax]];
    destruct Hmin as [[_ Hmin] | [_ Hmin]];
    rewrite Hmax, Hmin; lia.
Qed.

Lemma proof_of_p127_intersection_safety_wit_9 : p127_intersection_safety_wit_9.
Proof.
  pre_process; entailer!.
Qed.

Lemma proof_of_p127_intersection_entail_wit_1_1 : p127_intersection_entail_wit_1_1.
Proof.
  unfold p127_intersection_entail_wit_1_1.
  intros.
  Intros_p Hlt_e.
  Intros_p Hgt_s.
  unfold inter_start, inter_end.
  assert (Znth 0 i1 0 = Z.max (Znth 0 i1 0) (Znth 0 i2 0)) by
    (symmetry; apply Z.max_l; lia).
  assert (Znth 1 i1 0 = Z.min (Znth 1 i1 0) (Znth 1 i2 0)) by
    (symmetry; apply Z.min_l; lia).
  entailer!.
Qed.

Lemma proof_of_p127_intersection_entail_wit_1_2 : p127_intersection_entail_wit_1_2.
Proof.
  unfold p127_intersection_entail_wit_1_2.
  intros.
  Intros_p Hlt_e.
  Intros_p Hle_s.
  unfold inter_start, inter_end.
  assert (Znth 0 i2 0 = Z.max (Znth 0 i1 0) (Znth 0 i2 0)) by
    (symmetry; apply Z.max_r; lia).
  assert (Znth 1 i1 0 = Z.min (Znth 1 i1 0) (Znth 1 i2 0)) by
    (symmetry; apply Z.min_l; lia).
  entailer!.
Qed.

Lemma proof_of_p127_intersection_entail_wit_1_3 : p127_intersection_entail_wit_1_3.
Proof.
  unfold p127_intersection_entail_wit_1_3.
  intros.
  Intros_p Hge_e.
  Intros_p Hgt_s.
  unfold inter_start, inter_end.
  assert (Znth 0 i1 0 = Z.max (Znth 0 i1 0) (Znth 0 i2 0)) by
    (symmetry; apply Z.max_l; lia).
  assert (Znth 1 i2 0 = Z.min (Znth 1 i1 0) (Znth 1 i2 0)) by
    (symmetry; apply Z.min_r; lia).
  entailer!.
Qed.

Lemma proof_of_p127_intersection_entail_wit_1_4 : p127_intersection_entail_wit_1_4.
Proof.
  unfold p127_intersection_entail_wit_1_4.
  intros.
  Intros_p Hge_e.
  Intros_p Hle_s.
  unfold inter_start, inter_end.
  assert (Znth 0 i2 0 = Z.max (Znth 0 i1 0) (Znth 0 i2 0)) by
    (symmetry; apply Z.max_r; lia).
  assert (Znth 1 i2 0 = Z.min (Znth 1 i1 0) (Znth 1 i2 0)) by
    (symmetry; apply Z.min_r; lia).
  entailer!.
Qed.

Lemma proof_of_p127_intersection_entail_wit_2 : p127_intersection_entail_wit_2.
Proof.
  pre_process; entailer!.
  all:
    subst; unfold inter_len, inter_start, inter_end in *;
    unfold interval_int_range in *;
    destruct H2 as [_ H2_range]; destruct H3 as [_ H3_range];
    pose proof (H2_range 0 ltac:(lia)) as H2_0;
    pose proof (H2_range 1 ltac:(lia)) as H2_1;
    pose proof (H3_range 0 ltac:(lia)) as H3_0;
    pose proof (H3_range 1 ltac:(lia)) as H3_1;
    pose proof (Z.max_spec (Znth 0 i1 0) (Znth 0 i2 0)) as Hmax;
    pose proof (Z.min_spec (Znth 1 i1 0) (Znth 1 i2 0)) as Hmin;
    destruct Hmax as [[_ Hmax] | [_ Hmax]];
    destruct Hmin as [[_ Hmin] | [_ Hmin]];
    rewrite Hmax, Hmin; lia.
Qed.

Lemma proof_of_p127_intersection_entail_wit_3 : p127_intersection_entail_wit_3.
Proof.
  pre_process; entailer!.
  unfold prime_prefix; intros; lia.
Qed.

Lemma proof_of_p127_intersection_entail_wit_4 : p127_intersection_entail_wit_4.
Proof.
  pre_process; entailer!.
  unfold prime_prefix in *.
  intros d Hd.
  assert (d < i \/ d = i) as [Hd_lt | Hd_eq] by lia.
  - apply H17; lia.
  - subst; exact H.
Qed.

Lemma proof_of_p127_intersection_return_wit_1 : p127_intersection_return_wit_1.
Proof.
  pre_process; entailer!.
  unfold problem_127_spec.
  left.
  subst l.
  repeat split; try lia.
  - unfold inter_len in H12; lia.
  - intros d [Hd_ge Hd_sq].
    unfold prime_prefix in H16.
    apply H16.
    split; [lia | nia].
Qed.

Lemma proof_of_p127_intersection_return_wit_2 : p127_intersection_return_wit_2.
Proof.
  pre_process; entailer!.
  unfold problem_127_spec.
  right.
  split; [reflexivity |].
  right.
  subst l.
  unfold prime_len.
  intros [_ Hprime].
  specialize (Hprime i ltac:(lia)).
  lia.
Qed.

Lemma proof_of_p127_intersection_return_wit_3 : p127_intersection_return_wit_3.
Proof.
  pre_process; entailer!.
  unfold problem_127_spec.
  right.
  split; [reflexivity |].
  right.
  subst l.
  unfold prime_len.
  intros [Hge _].
  lia.
Qed.
