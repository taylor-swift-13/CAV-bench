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
From SimpleC.EE.CAV.verify_20260630_0321183433_p121_solutions Require Import p121_solutions_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p121_solutions.
Local Open Scope sac.

Lemma sum_odd_at_even_upto_0 : forall l, sum_odd_at_even_upto 0 l = 0.
Proof.
  intros l. unfold sum_odd_at_even_upto. simpl. reflexivity.
Qed.

Lemma ZtoNat_S_nonneg : forall i, 0 <= i -> Z.to_nat (i + 1) = S (Z.to_nat i).
Proof.
  intros i Hi. rewrite <- Z2Nat.inj_succ by lia. reflexivity.
Qed.

Lemma ZofNat_ZtoNat_nonneg : forall i, 0 <= i -> Z.of_nat (Z.to_nat i) = i.
Proof.
  intros i Hi. apply Z2Nat.id. lia.
Qed.

Lemma sum_odd_at_even_upto_S_odd : forall i l,
  0 <= i ->
  Z.rem (Znth (2 * i) l 0) 2 = 1 ->
  sum_odd_at_even_upto (i + 1) l = sum_odd_at_even_upto i l + Znth (2 * i) l 0.
Proof.
  intros i l Hi Hodd.
  unfold sum_odd_at_even_upto.
  rewrite ZtoNat_S_nonneg by lia.
  unfold sum_odd_at_even_upto_nat.
  fold (sum_odd_at_even_upto_nat (Z.to_nat i) l).
  rewrite ZofNat_ZtoNat_nonneg by lia.
  rewrite Hodd. reflexivity.
Qed.

Lemma sum_odd_at_even_upto_S_not_odd : forall i l,
  0 <= i ->
  Z.rem (Znth (2 * i) l 0) 2 <> 1 ->
  sum_odd_at_even_upto (i + 1) l = sum_odd_at_even_upto i l.
Proof.
  intros i l Hi Hnotodd.
  unfold sum_odd_at_even_upto.
  rewrite ZtoNat_S_nonneg by lia.
  unfold sum_odd_at_even_upto_nat.
  fold (sum_odd_at_even_upto_nat (Z.to_nat i) l).
  rewrite ZofNat_ZtoNat_nonneg by lia.
  destruct (Z.eqb (Z.rem (Znth (2 * i) l 0) 2) 1) eqn:Heq.
  - apply Z.eqb_eq in Heq. contradiction.
  - reflexivity.
Qed.

Lemma Znth_out_range_Z : forall {A} (l : list A) (n : Z) (d : A),
  Zlength l <= n -> Znth n l d = d.
Proof.
  intros A l n d Hlen.
  unfold Znth.
  destruct n as [|p|p].
  - simpl. destruct l; simpl; auto.
    rewrite Zlength_correct in Hlen. simpl in Hlen. lia.
  - rewrite nth_overflow.
    + reflexivity.
    + rewrite Zlength_correct in Hlen. lia.
  - rewrite Z2Nat.inj_neg. simpl.
    destruct l; simpl; auto.
    rewrite Zlength_correct in Hlen. simpl in Hlen. lia.
Qed.

Lemma sum_odd_at_even_upto_saturation_step : forall i l,
  0 <= i ->
  2 * i >= Zlength l ->
  sum_odd_at_even_upto (i + 1) l = sum_odd_at_even_upto i l.
Proof.
  intros i l Hi Hsatur.
  apply sum_odd_at_even_upto_S_not_odd; auto.
  rewrite Znth_out_range_Z with (n := 2 * i) (d := 0%Z).
  - simpl. discriminate.
  - lia.
Qed.

Lemma sum_odd_at_even_upto_saturation_n_steps : forall (steps : nat) i l,
  0 <= i ->
  2 * i >= Zlength l ->
  sum_odd_at_even_upto (i + Z.of_nat steps) l = sum_odd_at_even_upto i l.
Proof.
  induction steps as [|s IH]; intros i l Hi Hsatur.
  - f_equal; lia.
  - rewrite Nat2Z.inj_succ.
    (* Goal: sum_odd_at_even_upto (i + Z.succ (Z.of_nat s)) l = sum_odd_at_even_upto i l *)
    (* Z.succ x = x + 1, and x + 1 = x + 1, so this is sum_odd_at_even_upto (i + Z.of_nat s + 1) l *)
    (* But the associativity issue... let's use a different rewrite *)
    assert (Htmp: i + Z.succ (Z.of_nat s) = (i + Z.of_nat s) + 1) by lia.
    rewrite Htmp.
    pose proof (sum_odd_at_even_upto_saturation_step (i + Z.of_nat s) l) as Hstep.
    assert (Hpos: 0 <= i + Z.of_nat s) by
      (assert (i + Z.of_nat s >= i) by lia; lia).
    assert (Hsatur2: 2 * (i + Z.of_nat s) >= Zlength l) by
      (assert (2 * (i + Z.of_nat s) >= 2 * i) by lia; lia).
    specialize (Hstep Hpos Hsatur2).
    rewrite Hstep.
    apply IH; [lia|lia].
Qed.

Lemma proof_of_p121_solutions_safety_wit_10 : p121_solutions_safety_wit_10.
Proof.
  pre_process.
  assert (Hpos_i: 0 <= i) by lia.
  assert (H_bound: 2 * i < Zlength lv) by lia.
  unfold sum_odd_at_even_int_range in *.
  match goal with
  | H: sum_odd_at_even_int_range lv |- _ =>
      pose proof (H i Hpos_i H_bound) as [[_ _] [Hsum_plus_lo Hsum_plus_hi]]
  end.
  split_pures.
  - dump_pre_spatial.
    match goal with H: s = sum_odd_at_even_upto i lv |- _ => rewrite H end.
    exact Hsum_plus_hi.
  - dump_pre_spatial.
    match goal with H: s = sum_odd_at_even_upto i lv |- _ => rewrite H end.
    exact Hsum_plus_lo.
Qed.

Lemma proof_of_p121_solutions_entail_wit_1 : p121_solutions_entail_wit_1.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. assumption.
  - dump_pre_spatial. assumption.
  - dump_pre_spatial. assumption.
  - dump_pre_spatial. assumption.
  - dump_pre_spatial. rewrite sum_odd_at_even_upto_0. reflexivity.
Qed.

Lemma proof_of_p121_solutions_entail_wit_2_1 : p121_solutions_entail_wit_2_1.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. assumption.
  - dump_pre_spatial. assumption.
  - dump_pre_spatial. assumption.
  - dump_pre_spatial. assumption.
  - dump_pre_spatial.
    rewrite H7.
    rewrite sum_odd_at_even_upto_S_odd with (i := i) (l := lv); auto; try lia.
    f_equal. lia.
Qed.

Lemma proof_of_p121_solutions_entail_wit_2_2 : p121_solutions_entail_wit_2_2.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. assumption.
  - dump_pre_spatial. assumption.
  - dump_pre_spatial. assumption.
  - dump_pre_spatial. assumption.
  - dump_pre_spatial.
    rewrite H7.
    rewrite sum_odd_at_even_upto_S_not_odd with (i := i) (l := lv); auto; try lia.
Qed.

Lemma proof_of_p121_solutions_return_wit_1 : p121_solutions_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - unfold problem_121_spec.
    rewrite H6.
    assert (Hcases: 2 * i = Zlength lv \/ 2 * i = Zlength lv + 1) by lia.
    destruct Hcases as [Hc|Hc].
    + (* 2*i = Zlength lv *)
      rewrite Hc.
      replace (2 * i) with (i + i) by lia.
      apply sum_odd_at_even_upto_saturation_n_steps
        with (steps := Z.to_nat i); auto; try lia.
      rewrite Z2Nat.id; lia.
    + (* 2*i = Zlength lv + 1 *)
      rewrite Hc.
      replace (2 * i) with (i + i) by lia.
      apply sum_odd_at_even_upto_saturation_n_steps
        with (steps := Z.to_nat i); auto; try lia.
      rewrite Z2Nat.id; lia.
  - dump_pre_spatial. assumption.
Qed.
