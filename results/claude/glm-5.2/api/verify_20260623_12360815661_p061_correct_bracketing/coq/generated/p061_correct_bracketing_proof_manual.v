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
From SimpleC.EE.CAV.verify_20260623_12360815661_p061_correct_bracketing Require Import p061_correct_bracketing_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p061_correct_bracketing.
Local Open Scope sac.

(* ========== Helper lemmas on paren_level_upto / paren_nonnegative_prefix ========== *)

Lemma paren_level_upto_0_eq : forall l, paren_level_upto 0 l = 0.
Proof. intros. unfold paren_level_upto. simpl. reflexivity. Qed.

Lemma paren_level_upto_step : forall i l,
  0 <= i ->
  paren_level_upto (i + 1) l = paren_level_upto i l + paren_delta (Znth i l 0).
Proof.
  intros i l Hi. unfold paren_level_upto.
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)).
  - simpl. rewrite Z2Nat.id by lia. reflexivity.
  - rewrite Z2Nat.inj_add by lia. simpl. lia.
Qed.

Lemma paren_nonnegative_prefix_0_holds : forall l, paren_nonnegative_prefix 0 l.
Proof. intros l. unfold paren_nonnegative_prefix. intros k Hk. lia. Qed.

Lemma paren_nonnegative_prefix_step : forall i l,
  0 <= i ->
  paren_nonnegative_prefix i l ->
  0 <= paren_level_upto (i + 1) l ->
  paren_nonnegative_prefix (i + 1) l.
Proof.
  intros i l Hi Hprev Hnext.
  unfold paren_nonnegative_prefix in *.
  intros k Hk.
  destruct (Z.eq_dec k i).
  - subst. exact Hnext.
  - apply Hprev. lia.
Qed.

Lemma problem_61_pre_Znth : forall l i,
  problem_61_pre l -> 0 <= i < Zlength l ->
  Znth i l 0 = 40 \/ Znth i l 0 = 41.
Proof.
  intros l i Hpre Hi. unfold problem_61_pre in Hpre.
  rewrite Forall_forall in Hpre.
  apply Hpre.
  unfold Znth. apply nth_In.
  rewrite Zlength_correct in Hi. lia.
Qed.

Lemma Znth_app_left_z : forall (l : list Z) (i : Z),
  0 <= i < Zlength l -> Znth i (l ++ (0 :: nil)) 0 = Znth i l 0.
Proof. intros. apply app_Znth1. exact H. Qed.

(* spec implications *)

Lemma paren_balanced_iff_spec_true_1 : forall l,
  paren_balanced l -> problem_61_spec l 1.
Proof.
  intros l Hb. unfold problem_61_spec. unfold bool_of.
  simpl. split; intros; auto.
Qed.

Lemma not_paren_balanced_spec_0 : forall l,
  ~ paren_balanced l -> problem_61_spec l 0.
Proof.
  intros l Hnb. unfold problem_61_spec. unfold bool_of.
  simpl. split.
  - intros H; discriminate.
  - intros H. contradiction.
Qed.

(* ========== Witness lemmas ========== *)

Lemma proof_of_p061_correct_bracketing_entail_wit_1 : p061_correct_bracketing_entail_wit_1.
Proof.
  pre_process.
  subst.
  split_pure_spatial.
  - cancel.
  - split_pures;
    try (dump_pre_spatial; lia);
    try (dump_pre_spatial; assumption);
    try (dump_pre_spatial; symmetry; apply paren_level_upto_0_eq);
    try (dump_pre_spatial; apply paren_nonnegative_prefix_0_holds).
Qed.

Lemma proof_of_p061_correct_bracketing_entail_wit_2_1 : p061_correct_bracketing_entail_wit_2_1.
Proof.
  pre_process.
  (* contradiction: char must be 40 or 41 by problem_61_pre *)
  assert (Hi : 0 <= i < Zlength l) by lia.
  rewrite Znth_app_left_z in * by lia.
  destruct (problem_61_pre_Znth l i ltac:(assumption) Hi); congruence.
Qed.

Lemma proof_of_p061_correct_bracketing_entail_wit_2_2 : p061_correct_bracketing_entail_wit_2_2.
Proof.
  pre_process.
  assert (Hbnd : 0 <= i < Zlength l) by lia.
  rewrite Znth_app_left_z in * by lia.
  rename H0 into Hch.   (* Znth i l 0 = 41 *)
  split_pure_spatial.
  - cancel.
  - split_pures;
    try (dump_pre_spatial; lia);
    try (dump_pre_spatial; assumption).
    + (* level - 1 = paren_level_upto (i+1) l *)
      dump_pre_spatial.
      rewrite paren_level_upto_step by lia.
      rewrite Hch. unfold paren_delta. simpl. lia.
    + (* paren_nonnegative_prefix (i+1) l *)
      dump_pre_spatial.
      apply paren_nonnegative_prefix_step; auto; try lia.
      rewrite paren_level_upto_step by lia.
      rewrite Hch. unfold paren_delta. simpl. lia.
Qed.

Lemma proof_of_p061_correct_bracketing_entail_wit_2_3 : p061_correct_bracketing_entail_wit_2_3.
Proof.
  pre_process.
  assert (Hbnd : 0 <= i < Zlength l) by lia.
  rewrite Znth_app_left_z in * by lia.
  rename H0 into Hch.    (* Znth i l 0 = 40 *)
  split_pure_spatial.
  - cancel.
  - split_pures;
    try (dump_pre_spatial; lia);
    try (dump_pre_spatial; assumption).
    + dump_pre_spatial.
      rewrite paren_level_upto_step by lia.
      rewrite Hch. unfold paren_delta. simpl. lia.
    + dump_pre_spatial.
      apply paren_nonnegative_prefix_step; auto; try lia.
      rewrite paren_level_upto_step by lia.
      rewrite Hch. unfold paren_delta. simpl. lia.
Qed.

Lemma proof_of_p061_correct_bracketing_return_wit_1 : p061_correct_bracketing_return_wit_1.
Proof.
  pre_process.
  assert (Hieq : i = len) by lia.
  subst i.
  assert (Hlen : len = Zlength l) by lia.
  split_pure_spatial.
  - cancel.
  - split_pures;
    try (dump_pre_spatial; assumption).
    dump_pre_spatial.
    apply paren_balanced_iff_spec_true_1.
    unfold paren_balanced. split.
    + rewrite <- Hlen. congruence.
    + rewrite <- Hlen. assumption.
Qed.

Lemma proof_of_p061_correct_bracketing_return_wit_2 : p061_correct_bracketing_return_wit_2.
Proof.
  pre_process.
  assert (Hieq : i = len) by lia.
  subst i.
  assert (Hlen : len = Zlength l) by lia.
  split_pure_spatial.
  - cancel.
  - split_pures;
    try (dump_pre_spatial; assumption).
    dump_pre_spatial.
    apply not_paren_balanced_spec_0.
    unfold paren_balanced. intros [Hbal _].
    rewrite <- Hlen in Hbal.
    apply H. (* level <> 0 *)
    congruence.
Qed.

Lemma proof_of_p061_correct_bracketing_return_wit_3 : p061_correct_bracketing_return_wit_3.
Proof.
  pre_process.
  assert (Hbnd : 0 <= i < Zlength l) by lia.
  rewrite Znth_app_left_z in * by lia.
  rename H0 into Hch.   (* Znth i l 0 = 41 *)
  split_pure_spatial.
  - cancel.
  - split_pures;
    try (dump_pre_spatial; assumption).
    dump_pre_spatial.
    apply not_paren_balanced_spec_0.
    unfold paren_balanced. intros [_ Hnp].
    unfold paren_nonnegative_prefix in Hnp.
    specialize (Hnp i).
    assert (Hii : 0 <= i < Zlength l) by lia.
    specialize (Hnp Hii).
    rewrite paren_level_upto_step in Hnp by lia.
    rewrite Hch in Hnp.
    unfold paren_delta in Hnp. simpl in Hnp.
    lia.
Qed.
