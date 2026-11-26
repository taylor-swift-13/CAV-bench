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
From SimpleC.EE.CAV.verify_20260620_02001510804_p009_rolling_max Require Import p009_rolling_max_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p009_rolling_max.
Local Open Scope sac.

(* Helper lemmas about rolling_max_f and running_max_val. *)

Lemma running_max_val_app : forall mx l1 l2,
  running_max_val mx (l1 ++ l2) = running_max_val (running_max_val mx l1) l2.
Proof.
  intros mx l1. revert mx. induction l1 as [|a l1 IH]; intros mx l2; simpl.
  - reflexivity.
  - rewrite IH. reflexivity.
Qed.

Lemma running_max_val_cons : forall mx x xs,
  running_max_val mx (x :: xs) = running_max_val (Z.max mx x) xs.
Proof. reflexivity. Qed.

Lemma running_max_val_singleton : forall mx x,
  running_max_val mx (x :: nil) = Z.max mx x.
Proof. reflexivity. Qed.

Lemma rolling_max_f_app : forall mx l1 l2,
  rolling_max_f mx (l1 ++ l2) = rolling_max_f mx l1 ++ rolling_max_f (running_max_val mx l1) l2.
Proof.
  intros mx l1. revert mx. induction l1 as [|a l1 IH]; intros mx l2; simpl.
  - reflexivity.
  - rewrite IH. reflexivity.
Qed.

Lemma rolling_max_f_cons : forall mx x xs,
  rolling_max_f mx (x :: xs) = Z.max mx x :: rolling_max_f (Z.max mx x) xs.
Proof. reflexivity. Qed.

Lemma rolling_max_f_singleton : forall mx x,
  rolling_max_f mx (x :: nil) = Z.max mx x :: nil.
Proof. intros. rewrite rolling_max_f_cons. reflexivity. Qed.

Lemma Zlength_rolling_max_f : forall mx l,
  Zlength (rolling_max_f mx l) = Zlength l.
Proof.
  intros mx l. revert mx. induction l as [|a l IH]; intros mx; simpl.
  - reflexivity.
  - rewrite Zlength_cons, IH, Zlength_cons. reflexivity.
Qed.

Lemma Znth_rolling_max_f : forall l mx i,
  0 <= i < Zlength l ->
  Znth i (rolling_max_f mx l) 0 = running_max_val mx (sublist 0 (i + 1) l).
Proof.
  intros l mx i Hi. revert mx i Hi.
  induction l as [|a l IH]; intros mx i Hi; simpl.
  - rewrite Zlength_nil in Hi. lia.
  - destruct (Z.eq_dec i 0).
    + assert (i = 0) by lia. subst i.
      replace (0 + 1) with 1 by lia.
      rewrite (sublist_cons1 1 a l) by lia.
      replace (1 - 1) with 0 by lia.
      change (sublist 0 0 l) with (@nil Z).
      simpl. reflexivity.
    + assert (0 <= i - 1 < Zlength l) by (rewrite Zlength_cons in Hi; lia).
      rewrite Znth_cons by lia.
      replace (i - 1 + 1) with i by lia.
      rewrite (IH (Z.max mx a) (i - 1) H).
      rewrite (sublist_cons1 (i + 1) a l) by lia.
      replace (i + 1 - 1) with i by lia.
      replace i with (i - 1 + 1) at 2 by lia.
      rewrite running_max_val_cons. reflexivity.
Qed.

Lemma sublist_0_S_i : forall l i,
  0 <= i < Zlength l ->
  sublist 0 (i + 1) l = sublist 0 i l ++ Znth i l 0 :: nil.
Proof.
  intros.
  rewrite (sublist_split 0 (i + 1) i l) by lia.
  rewrite (sublist_single 0 i l) by lia.
  reflexivity.
Qed.

Lemma running_max_val_ge_init : forall mx l,
  mx <= running_max_val mx l.
Proof.
  intros mx l. revert mx. induction l as [|a l IH]; intros mx; simpl.
  - lia.
  - eapply Z.le_trans; [apply Z.le_max_l | apply IH].
Qed.

Lemma running_max_val_ge_all : forall mx l j,
  0 <= j < Zlength l ->
  Znth j l 0 <= running_max_val mx l.
Proof.
  intros mx l. revert mx. induction l as [|a l IH]; intros mx j Hj; simpl.
  - rewrite Zlength_nil in Hj. lia.
  - rewrite Zlength_cons in Hj. destruct (Z.eq_dec j 0).
    + assert (j = 0) by lia. subst j. simpl.
      eapply Z.le_trans; [apply Z.le_max_r | apply running_max_val_ge_init].
    + assert (0 <= j - 1 < Zlength l) by lia.
      specialize (IH (Z.max mx a) (j - 1) H).
      rewrite Znth_cons by lia.
      exact IH.
Qed.

Lemma Z_to_nat_eq_0 : forall z,
  0 <= z -> Z.to_nat z = 0%nat -> z = 0.
Proof.
  intros z Hz H.
  destruct (Z.eq_dec z 0); auto.
  assert (Hpos : 0 < z) by lia.
  apply -> Z2Nat.inj_lt in Hpos; [| lia | lia].
  lia.
Qed.

Lemma Z_to_nat_eq_S : forall z n,
  0 <= z -> Z.to_nat z = S n -> z = Z.of_nat (S n).
Proof.
  intros z n Hz H.
  destruct (Z_lt_le_dec z (Z.of_nat (S n))) as [Hlt | Hge].
  - exfalso.
    apply -> Z2Nat.inj_lt in Hlt; [| lia | lia].
    replace (Z.to_nat (Z.of_nat (S n))) with (S n) in Hlt by lia. lia.
  - destruct (Z_lt_le_dec (Z.of_nat (S n)) z) as [Hlt | Hle].
    + exfalso.
      apply -> Z2Nat.inj_lt in Hlt; [| lia | lia].
      replace (Z.to_nat (Z.of_nat (S n))) with (S n) in Hlt by lia. lia.
    + lia.
Qed.

Lemma running_max_val_achieved_INT_MIN : forall l i,
  list_int_range l ->
  0 <= i < Zlength l ->
  exists j, 0 <= j <= i /\ Znth j l 0 = running_max_val INT_MIN (sublist 0 (i + 1) l).
Proof.
  intros l i Hrange Hi.
  assert (Hn : exists n, i = Z.of_nat n).
  { exists (Z.to_nat i). symmetry. apply Z2Nat.id. lia. }
  destruct Hn as [n Heq].
  rewrite Heq in *. clear Heq.
  induction n as [| n' IHn'].
  - (* base: i = 0 *)
    exists 0. split; [lia|].
    replace (Z.of_nat 0 + 1) with 1 by lia.
    destruct l as [|a l0].
    + exfalso. rewrite Zlength_nil in Hi. lia.
    + rewrite (sublist_cons1 1 a l0) by lia.
      replace (1 - 1) with 0 by lia.
      change (sublist 0 0 l0) with (@nil Z).
      simpl.
      assert (0 < length (a :: l0))%nat by (simpl; lia).
      specialize (Hrange 0%nat H).
      destruct Hrange as [Hmin Hmax].
      simpl in Hmin.
      rewrite Z.max_r by exact Hmin. reflexivity.
  - (* step: i = S n' *)
    assert (Hi' : 0 <= Z.of_nat n' < Zlength l) by (split; [apply Zle_0_nat | lia]).
    specialize (IHn' Hi').
    destruct IHn' as [j [Hj0 Hjeq]].
    rewrite (sublist_0_S_i l (Z.of_nat (S n'))) by lia.
    rewrite running_max_val_app.
    rewrite running_max_val_singleton.
    replace (Z.of_nat n' + 1) with (Z.of_nat (S n')) in Hjeq by lia.
    destruct (Z_le_gt_dec (running_max_val INT_MIN (sublist 0 (Z.of_nat (S n')) l)) (Znth (Z.of_nat (S n')) l 0)) as [Hle|Hgt].
    + exists (Z.of_nat (S n')). split; [lia|].
      rewrite Z.max_r by lia. reflexivity.
    + exists j. split; [lia|].
      rewrite <- Hjeq.
      rewrite Z.max_l by lia. reflexivity.
Qed.

Lemma prefix_max_at_rolling_max_f_INT_MIN : forall l i,
  list_int_range l ->
  0 <= i < Zlength l ->
  prefix_max_at l i (Znth i (rolling_max_f INT_MIN l) 0).
Proof.
  intros l i Hrange Hi.
  unfold prefix_max_at.
  rewrite Znth_rolling_max_f by exact Hi.
  split.
  - intros j Hj.
    assert (Hj' : 0 <= j < i + 1) by lia.
    rewrite <- (Znth_sublist0 _ j (i + 1) l) by lia.
    apply running_max_val_ge_all with (mx := INT_MIN).
    rewrite Zlength_sublist0 by lia. lia.
  - apply running_max_val_achieved_INT_MIN; auto.
Qed.

Lemma p009_rolling_max_entail_wit_2_1_seg :
  forall out0 lv max i,
  0 <= i < Zlength lv ->
  Znth i lv 0 <= max ->
  max = running_max_val INT_MIN (sublist 0 i lv) ->
  IntArray.seg out0 0 (i + 1) (app (rolling_max_f INT_MIN (sublist 0 i lv)) (cons max nil))
  |-- IntArray.seg out0 0 (i + 1) (rolling_max_f INT_MIN (sublist 0 (i + 1) lv)).
Proof.
  intros out0 lv max i Hi Hle Hmax. subst max.
  rewrite (sublist_0_S_i lv i) by exact Hi.
  rewrite rolling_max_f_app.
  rewrite rolling_max_f_singleton.
  rewrite Z.max_l by lia.
  apply derivable1_refl.
Qed.

Lemma p009_rolling_max_entail_wit_2_2_seg :
  forall out0 lv max i,
  0 <= i < Zlength lv ->
  max < Znth i lv 0 ->
  max = running_max_val INT_MIN (sublist 0 i lv) ->
  IntArray.seg out0 0 (i + 1) (app (rolling_max_f INT_MIN (sublist 0 i lv)) (cons (Znth i lv 0) nil))
  |-- IntArray.seg out0 0 (i + 1) (rolling_max_f INT_MIN (sublist 0 (i + 1) lv)).
Proof.
  intros out0 lv max i Hi Hgt Hmax. subst max.
  rewrite (sublist_0_S_i lv i) by exact Hi.
  rewrite rolling_max_f_app.
  rewrite rolling_max_f_singleton.
  rewrite Z.max_r by lia.
  apply derivable1_refl.
Qed.

Lemma problem_9_spec_rolling_max_f_INT_MIN : forall l,
  list_int_range l ->
  problem_9_spec l (rolling_max_f INT_MIN l).
Proof.
  intros l Hrange.
  unfold problem_9_spec.
  split.
  - apply Zlength_rolling_max_f.
  - intros i Hi.
    rewrite Zlength_rolling_max_f in Hi.
    apply prefix_max_at_rolling_max_f_INT_MIN; auto.
Qed.

(* Manual witness proofs. *)

Lemma proof_of_p009_rolling_max_entail_wit_1 : p009_rolling_max_entail_wit_1.
Proof.
  pre_process.
  rewrite H, H0, H1, H2.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg out0 out_size0).
  change (sublist 0 0 lv) with (@nil Z).
  simpl.
  rewrite (IntArray.seg_empty out0 0 0).
  split_pure_spatial.
  - cancel (IntArray.undef_seg out0 0 out_size0).
    cancel (IntArray.full numbers0 numbers_size0 lv).
    entailer!.
  - split_pures; dump_pre_spatial;
      try (simpl; reflexivity); try lia.
  all: try (simpl; reflexivity); try lia; try tauto.
Qed.

Lemma proof_of_p009_rolling_max_entail_wit_2_1 : p009_rolling_max_entail_wit_2_1.
Proof.
  pre_process.
  prop_apply (IntArray.full_Zlength numbers0 numbers_size0 lv).
  Intros_p Hlen.
  assert (Hi' : 0 <= i < Zlength lv).
  { rewrite Hlen. lia. }
  sep_apply (p009_rolling_max_entail_wit_2_1_seg out0 lv max i Hi' H H7).
  entailer!.
  + rewrite (sublist_0_S_i lv i) by exact Hi'.
    rewrite running_max_val_app. rewrite running_max_val_singleton.
    rewrite <- H7. symmetry. apply Z.max_l. lia.
Qed.

Lemma proof_of_p009_rolling_max_entail_wit_2_2 : p009_rolling_max_entail_wit_2_2.
Proof.
  pre_process.
  prop_apply (IntArray.full_Zlength numbers0 numbers_size0 lv).
  Intros_p Hlen.
  assert (Hi' : 0 <= i < Zlength lv).
  { rewrite Hlen. lia. }
  assert (Hgt : max < Znth i lv 0) by lia.
  sep_apply (p009_rolling_max_entail_wit_2_2_seg out0 lv max i Hi' Hgt H7).
  entailer!.
  + rewrite (sublist_0_S_i lv i) by exact Hi'.
    rewrite running_max_val_app. rewrite running_max_val_singleton.
    rewrite <- H7. symmetry. apply Z.max_r. lia.
Qed.

Lemma proof_of_p009_rolling_max_return_wit_1 : p009_rolling_max_return_wit_1.
Proof.
  pre_process.
  Exists (rolling_max_f INT_MIN lv).
  prop_apply (IntArray.full_Zlength numbers0 numbers_size0 lv).
  Intros_p Hlen.
  assert (Hi : i = numbers_size0) by lia.
  subst i.
  assert (Hout : out_size0 = numbers_size0) by lia.
  rewrite Hout in *.
  assert (HlenZ : Zlength lv = numbers_size0) by (pose proof (Zlength_correct lv); lia).
  rewrite (sublist_self lv numbers_size0) by exact (eq_sym HlenZ).
  rewrite IntArray.undef_seg_empty.
  sep_apply (IntArray.seg_to_full out0 0 numbers_size0 (rolling_max_f INT_MIN lv)).
  replace (out0 + 0 * sizeof (INT)) with out0 by lia.
  replace (numbers_size0 - 0) with numbers_size0 by lia.
  split_pure_spatial.
  - cancel (IntArray.full numbers0 numbers_size0 lv).
    cancel (IntArray.full out0 numbers_size0 (rolling_max_f INT_MIN lv)).
  - split_pures; dump_pre_spatial;
      try reflexivity; try lia.
    apply problem_9_spec_rolling_max_f_INT_MIN. exact H5.
Qed.

