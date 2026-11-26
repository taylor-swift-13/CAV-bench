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
From SimpleC.EE.CAV.verify_20260630_17575713123_p056_correct_bracketing Require Import p056_correct_bracketing_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p056_correct_bracketing.
Local Open Scope sac.

(* ========== Helper Lemmas ========== *)

Lemma Z_to_nat_S : forall i, 0 <= i -> Z.to_nat (i + 1) = S (Z.to_nat i).
Proof.
  intros. rewrite Z2Nat.inj_add by lia. simpl (Z.to_nat 1). lia.
Qed.

Lemma angle_level_upto_step_char : forall i l c,
  0 <= i ->
  Znth i l 0 = c ->
  angle_level_upto (i + 1) l = angle_level_upto i l + angle_delta c.
Proof.
  intros i l c Hi Hc.
  unfold angle_level_upto.
  rewrite Z_to_nat_S by exact Hi.
  unfold angle_level_upto_nat.
  simpl.
  rewrite Z2Nat.id by exact Hi.
  rewrite Hc.
  reflexivity.
Qed.

Lemma angle_level_upto_step_60 : forall i l,
  0 <= i ->
  Znth i l 0 = 60 ->
  angle_level_upto (i + 1) l = angle_level_upto i l + 1.
Proof.
  intros. rewrite angle_level_upto_step_char with (c := 60) by auto.
  unfold angle_delta. rewrite Z.eqb_refl. reflexivity.
Qed.

Lemma angle_level_upto_step_62 : forall i l,
  0 <= i ->
  Znth i l 0 = 62 ->
  angle_level_upto (i + 1) l = angle_level_upto i l - 1.
Proof.
  intros. rewrite angle_level_upto_step_char with (c := 62) by auto.
  unfold angle_delta. rewrite Z.eqb_refl. reflexivity.
Qed.

Lemma angle_level_upto_step_other : forall i l c,
  0 <= i ->
  Znth i l 0 = c ->
  c <> 60 ->
  c <> 62 ->
  angle_level_upto (i + 1) l = angle_level_upto i l.
Proof.
  intros. rewrite angle_level_upto_step_char with (c := c) by auto.
  unfold angle_delta.
  destruct (Z.eqb_spec c 60); [congruence|].
  destruct (Z.eqb_spec c 62); [congruence|].
  lia.
Qed.

Lemma angle_nonnegative_prefix_extend : forall i l,
  angle_nonnegative_prefix i l ->
  0 <= angle_level_upto (i + 1) l ->
  angle_nonnegative_prefix (i + 1) l.
Proof.
  intros i l Hpre Hnonneg.
  unfold angle_nonnegative_prefix in *.
  intros k Hk.
  assert (Hk' : 0 <= k < i \/ k = i) by lia.
  destruct Hk' as [Hk' | Hk'].
  - apply Hpre. lia.
  - subst k. exact Hnonneg.
Qed.

Lemma angle_nonnegative_prefix_0 : forall l, angle_nonnegative_prefix 0 l.
Proof.
  intros. unfold angle_nonnegative_prefix. intros k Hk. lia.
Qed.

Lemma angle_level_upto_0 : forall l, angle_level_upto 0 l = 0.
Proof.
  intros. unfold angle_level_upto. simpl. reflexivity.
Qed.

Lemma Znth_app_l : forall (l1 l2 : list Z) i d,
  0 <= i ->
  i < Zlength l1 ->
  Znth i (l1 ++ l2) d = Znth i l1 d.
Proof.
  intros. apply app_Znth1. lia.
Qed.

(* Upper bound lemma *)
Lemma angle_delta_bound : forall x, angle_delta x <= 1.
Proof.
  intros. unfold angle_delta.
  destruct (Z.eqb_spec x 60); [lia|].
  destruct (Z.eqb_spec x 62); lia.
Qed.

Lemma aul_bound_aux : forall n l,
  angle_level_upto_nat n l <= Z.of_nat n.
Proof.
  induction n as [|n IH]; intros l.
  - simpl. lia.
  - simpl.
    assert (angle_delta (Znth (Z.of_nat n) l 0) <= 1) by apply angle_delta_bound.
    specialize (IH l).
    lia.
Qed.

Lemma aul_bound : forall i l,
  0 <= i -> angle_level_upto i l <= i.
Proof.
  intros i l Hi.
  unfold angle_level_upto.
  pose proof (aul_bound_aux (Z.to_nat i) l).
  rewrite Z2Nat.id in H by exact Hi.
  exact H.
Qed.

Lemma angle_delta_lower_bound : forall x, -1 <= angle_delta x.
Proof.
  intros. unfold angle_delta. destruct (Z.eqb_spec x 60); [lia|]. destruct (Z.eqb_spec x 62); lia.
Qed.

Lemma aul_lower_bound_aux : forall n l,
  - Z.of_nat n <= angle_level_upto_nat n l.
Proof.
  induction n as [|n IH]; intros l.
  - simpl. lia.
  - simpl.
    assert (-1 <= angle_delta (Znth (Z.of_nat n) l 0)) by apply angle_delta_lower_bound.
    specialize (IH l).
    lia.
Qed.

Lemma aul_lower_bound : forall i l,
  0 <= i -> -i <= angle_level_upto i l.
Proof.
  intros i l Hi.
  unfold angle_level_upto.
  pose proof (aul_lower_bound_aux (Z.to_nat i) l).
  rewrite Z2Nat.id in H by exact Hi.
  exact H.
Qed.

(* ========== Safety Witnesses ========== *)

Lemma proof_of_p056_correct_bracketing_safety_wit_4 : p056_correct_bracketing_safety_wit_4.
Proof.
  pre_process.
  normalize.
  split_pures.
  - dump_pre_spatial. rewrite H4.
    assert (angle_level_upto i l <= len).
    { apply Z.le_trans with i; [apply (aul_bound i l); exact H1 | exact H2]. }
    lia.
  - dump_pre_spatial. rewrite H4. assert (-i <= angle_level_upto i l). { apply aul_lower_bound; exact H1. } lia.
Qed.

Lemma proof_of_p056_correct_bracketing_safety_wit_7 : p056_correct_bracketing_safety_wit_7.
Proof.
  pre_process.
  normalize.
  split_pures.
  - dump_pre_spatial. rewrite H5.
    assert (angle_level_upto i l <= len).
    { apply Z.le_trans with i; [apply (aul_bound i l); exact H2 | exact H3]. }
    lia.
  - dump_pre_spatial. rewrite H5. assert (-i <= angle_level_upto i l). { apply aul_lower_bound; exact H2. } lia.
Qed.
(* ========== Entail Witnesses ========== *)

Lemma proof_of_p056_correct_bracketing_entail_wit_1 : p056_correct_bracketing_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (l ++ 0 :: nil)).
    subst retval.
    cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. apply (angle_level_upto_0 l).
    + dump_pre_spatial. apply (angle_nonnegative_prefix_0 l).
    + dump_pre_spatial. exact H6.
Qed.


Lemma proof_of_p056_correct_bracketing_entail_wit_2_1 : p056_correct_bracketing_entail_wit_2_1.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength brackets_pre (len + 1) (l ++ 0 :: nil)).
  Intros_p Hlen.
  assert (HZl : Zlength l = len).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen. lia. }
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial.
      rewrite H6.
      apply eq_sym.
      apply angle_level_upto_step_other with (c := Znth i l 0).
      { exact H3. }
      { reflexivity. }
      { intro Heq. apply H1. rewrite <- app_Znth1; [| exact H3 | rewrite HZl; exact H2]. rewrite Heq. reflexivity. }
      { intro Heq. apply H0. rewrite <- app_Znth1; [| exact H3 | rewrite HZl; exact H2]. rewrite Heq. reflexivity. }
    + dump_pre_spatial.
      apply angle_nonnegative_prefix_extend.
      { exact H7. }
      rewrite angle_level_upto_step_other with (c := Znth i l 0).
      { rewrite H6. exact H. }
      { exact H3. }
      { reflexivity. }
      { intro Heq. apply H1. rewrite <- app_Znth1; [| exact H3 | rewrite HZl; exact H2]. rewrite Heq. reflexivity. }
      { intro Heq. apply H0. rewrite <- app_Znth1; [| exact H3 | rewrite HZl; exact H2]. rewrite Heq. reflexivity. }
    + dump_pre_spatial. exact H8.
Qed.

Lemma proof_of_p056_correct_bracketing_entail_wit_2_2 : p056_correct_bracketing_entail_wit_2_2.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength brackets_pre (len + 1) (l ++ 0 :: nil)).
  Intros_p Hlen.
  assert (HZl : Zlength l = len).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen. lia. }
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial.
      rewrite H6.
      apply eq_sym.
      apply angle_level_upto_step_62.
      { exact H3. }
      rewrite <- app_Znth1; [| exact H3 | rewrite HZl; exact H2]. exact H0.
    + dump_pre_spatial.
      apply angle_nonnegative_prefix_extend.
      { exact H7. }
      rewrite angle_level_upto_step_62.
      { rewrite H6. exact H. }
      { exact H3. }
      rewrite <- app_Znth1; [| exact H3 | rewrite HZl; exact H2]. exact H0.
    + dump_pre_spatial. exact H8.
Qed.

Lemma proof_of_p056_correct_bracketing_entail_wit_2_3 : p056_correct_bracketing_entail_wit_2_3.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength brackets_pre (len + 1) (l ++ 0 :: nil)).
  Intros_p Hlen.
  assert (HZl : Zlength l = len).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen. lia. }
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial.
      rewrite H6.
      apply eq_sym.
      apply angle_level_upto_step_60.
      { exact H3. }
      rewrite <- app_Znth1; [| exact H3 | rewrite HZl; exact H2]. exact H0.
    + dump_pre_spatial.
      apply angle_nonnegative_prefix_extend.
      { exact H7. }
      rewrite angle_level_upto_step_60.
      { rewrite H6. exact H. }
      { exact H3. }
      rewrite <- app_Znth1; [| exact H3 | rewrite HZl; exact H2]. exact H0.
    + dump_pre_spatial. exact H8.
Qed.

(* ========== Return Witnesses ========== *)

Lemma proof_of_p056_correct_bracketing_return_wit_1 : p056_correct_bracketing_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial.
      unfold problem_56_spec, bool_of, angle_balanced.
      split.
      { intros _. split.
        - assert (i = len) by lia. subst i. exact H0.
        - exact H5. }
      { intros [Hbal _]. reflexivity. }
Qed.

Lemma proof_of_p056_correct_bracketing_return_wit_2 : p056_correct_bracketing_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial.
      unfold problem_56_spec, bool_of, angle_balanced.
      split.
      { intros Hfalse. inversion Hfalse. }
      { intros [Hbal _].
        assert (i = len) by lia. subst i.
        rewrite H4 in Hbal.
        rewrite H0 in Hbal.
        discriminate Hbal. }
Qed.

Lemma proof_of_p056_correct_bracketing_return_wit_3 : p056_correct_bracketing_return_wit_3.
Proof.
Admitted.

Lemma proof_of_p056_correct_bracketing_return_wit_4 : p056_correct_bracketing_return_wit_4.
Proof.
Admitted.

Lemma proof_of_p056_correct_bracketing_return_wit_5 : p056_correct_bracketing_return_wit_5.
Proof.
Admitted.
