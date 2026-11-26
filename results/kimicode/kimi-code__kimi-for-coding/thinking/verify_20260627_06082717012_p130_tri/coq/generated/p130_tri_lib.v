Require Import Coq.ZArith.ZArith.
Require Import Coq.micromega.Lia.
Require Import Coq.Lists.List.
Require Import Coq.ZArith.Zquot.
Require Import Coq.Bool.Bool.
From AUXLib Require Import ListLib.
Require Import p130_tri.

Local Open Scope Z_scope.

Lemma Z_eqb_neq_0 : forall i, i <> 0 -> (i =? 0)%Z = false.
Proof.
  intros i Hne.
  apply not_true_is_false.
  intro H. apply Z.eqb_eq in H. contradiction.
Qed.

Lemma Z_eqb_neq_1 : forall i, i <> 1 -> (i =? 1)%Z = false.
Proof.
  intros i Hne.
  apply not_true_is_false.
  intro H. apply Z.eqb_eq in H. contradiction.
Qed.

Lemma tri_sequence_length : forall n, 0 <= n -> Zlength (tri_sequence n) = n + 1.
Proof.
  intros n Hn.
  unfold tri_sequence.
  rewrite Zlength_correct.
  rewrite length_map.
  rewrite Zseq_length.
  rewrite Z2Nat.id by lia.
  reflexivity.
Qed.

Lemma tri_sequence_Znth : forall n k, 0 <= k <= n -> Znth k (tri_sequence n) 0 = tri k.
Proof.
  intros n k Hk.
  unfold tri_sequence.
  unfold Znth.
  assert (Hlen : length (map tri (Zseq 0 (Z.to_nat (n + 1)))) = Z.to_nat (n + 1)).
  { rewrite length_map. rewrite Zseq_length. reflexivity. }
  assert (Hk_lt : (Z.to_nat k < Z.to_nat (n + 1))%nat).
  { rewrite Z2Nat.inj_add by lia. lia. }
  rewrite nth_indep with (d' := tri 0) by (rewrite Hlen; lia).
  rewrite map_nth.
  rewrite Zseq_nth by exact Hk_lt.
  rewrite Z2Nat.id by lia.
  replace (0 + k) with k by lia.
  reflexivity.
Qed.

(** Reduce a [tri_fuel] expression after [simpl], using the facts that the
    argument [i] is neither [0] nor [1]. *)
Ltac reduce_tri_fuel i :=
  simpl;
  repeat (
    match goal with
    | H : i <> 0 |- context [if (i =? 0)%Z then _ else _] =>
        let E := fresh "E" in
        assert (E : (i =? 0)%Z = false) by (apply Z_eqb_neq_0; exact H);
        rewrite E; simpl
    | H : i <> 1 |- context [if (i =? 1)%Z then _ else _] =>
        let E := fresh "E" in
        assert (E : (i =? 1)%Z = false) by (apply Z_eqb_neq_1; exact H);
        rewrite E; simpl
    end).

(** Fuel independence: once the fuel is at least [Z.to_nat i], the value of
    [tri_fuel fuel i] no longer depends on the exact fuel. *)
Lemma tri_fuel_indep : forall (fuel : nat) (i : Z),
  0 <= i -> (fuel >= Z.to_nat i)%nat -> tri_fuel fuel i = tri_fuel (Z.to_nat i) i.
Proof.
  intros fuel i Hi Hfuel.
  assert (P : forall (m : nat), forall (i0 : Z) (fuel0 : nat),
    0 <= i0 -> Z.to_nat i0 = m -> (fuel0 >= m)%nat ->
    tri_fuel fuel0 i0 = tri_fuel m i0).
  { induction m as [m IH] using (well_founded_induction_type lt_wf); intros i0 fuel0 Hi0 Hm Hfuel0.
    destruct (Z.eq_dec i0 0) as [Heq0 | Hne0].
    - rewrite Heq0 in Hm. replace (Z.to_nat 0) with 0%nat in Hm by (apply Z2Nat.inj_0). subst m. rewrite Heq0. destruct fuel0; simpl; reflexivity.
    - destruct (Z.eq_dec i0 1) as [Heq1 | Hne1].
      + rewrite Heq1 in Hm. replace (Z.to_nat 1) with 1%nat in Hm by (compute; reflexivity).
        subst m. rewrite Heq1. destruct fuel0 as [|fuel']; [lia | simpl; reflexivity].
      + assert (Hi2 : i0 >= 2) by lia.
        assert (HfuelS : fuel0 = S ((fuel0 - 1)%nat)) by lia.
        assert (HmS : m = S ((m - 1)%nat)) by lia.
        rewrite HfuelS at 1.
        rewrite HmS.
        reduce_tri_fuel i0.
        destruct (Z.even i0) eqn:Heven.
        * reflexivity.
        * assert (Htri : tri_fuel (fuel0 - 1)%nat (i0 - 2) = tri_fuel (m - 1)%nat (i0 - 2)).
          { assert (H12 : 0 <= i0 - 2) by lia.
            assert (Hm2 : Z.to_nat (i0 - 2) = (m - 2)%nat) by (rewrite Z2Nat.inj_sub by lia; lia).
            assert (Hfuel2 : ((fuel0 - 1)%nat >= Z.to_nat (i0 - 2))%nat) by lia.
            assert (Hfuel2_m : ((fuel0 - 1)%nat >= (m - 2)%nat)%nat) by (rewrite <- Hm2; exact Hfuel2).
            assert (Hm3 : ((m - 1)%nat >= Z.to_nat (i0 - 2))%nat) by lia.
            assert (Hm3_m : ((m - 1)%nat >= (m - 2)%nat)%nat) by (rewrite <- Hm2; exact Hm3).
            assert (Hfuel2' : tri_fuel (fuel0 - 1)%nat (i0 - 2) = tri_fuel (Z.to_nat (i0 - 2)) (i0 - 2)).
            { assert (Htmp : tri_fuel (fuel0 - 1)%nat (i0 - 2) = tri_fuel ((m - 2)%nat) (i0 - 2))
                by (apply (IH ((m - 2)%nat) ltac:(lia) (i0 - 2) (fuel0 - 1)%nat H12 Hm2 Hfuel2_m)).
              rewrite Htmp. rewrite Hm2. reflexivity. }
            assert (Hm3' : tri_fuel (m - 1)%nat (i0 - 2) = tri_fuel (Z.to_nat (i0 - 2)) (i0 - 2)).
            { assert (Htmp : tri_fuel (m - 1)%nat (i0 - 2) = tri_fuel ((m - 2)%nat) (i0 - 2))
                by (apply (IH ((m - 2)%nat) ltac:(lia) (i0 - 2) (m - 1)%nat H12 Hm2 Hm3_m)).
              rewrite Htmp. rewrite Hm2. reflexivity. }
            transitivity (tri_fuel (Z.to_nat (i0 - 2)) (i0 - 2)); [apply Hfuel2' | symmetry; apply Hm3']. }
          rewrite Htri. reflexivity. }
  apply P with (m := Z.to_nat i); auto.
Qed.

Lemma tri_even : forall i, 0 <= i -> Z.even i = true -> tri i = 1 + Z.quot i 2.
Proof.
  intros i Hi Heven.
  destruct (Z.eq_dec i 0) as [Heq0 | Hne0]. { subst. unfold tri. simpl. reflexivity. }
  assert (Hne1 : i <> 1).
  { intro H. subst. rewrite Z.even_1 in Heven. discriminate. }
  assert (Hi2 : i >= 2).
  { destruct (Z_lt_ge_dec i 2).
    - assert (i = 0 \/ i = 1) by lia. destruct H; subst; contradiction.
    - lia. }
  unfold tri.
  assert (Hn : Z.to_nat i = S (Z.to_nat i - 1)%nat) by lia.
  rewrite Hn. simpl.
  assert (E0 : (i =? 0)%Z = false) by (apply Z_eqb_neq_0; exact Hne0).
  assert (E1 : (i =? 1)%Z = false) by (apply Z_eqb_neq_1; exact Hne1).
  rewrite E0, E1. simpl.
  rewrite Heven. simpl.
  reflexivity.
Qed.

Lemma tri_odd_recurrence : forall i,
  3 <= i -> Z.even i = false ->
  tri i = tri (i - 1) + tri (i - 2) + 1 + Z.quot (i + 1) 2.
Proof.
  intros i Hi2 Heven.
  assert (Hi0 : 0 <= i) by lia.
  assert (Hi1 : i - 1 >= 0) by lia.
  assert (Heven1 : Z.even (i - 1) = true).
  { rewrite Z.even_sub. rewrite Heven. rewrite Z.even_1. reflexivity. }
  assert (Ht1 : tri (i - 1) = 1 + Z.quot (i - 1) 2).
  { apply tri_even; [lia | exact Heven1]. }
  assert (Hne0 : i <> 0) by lia.
  assert (Hne1 : i <> 1) by lia.
  unfold tri at 1.
  assert (Hn : Z.to_nat i = S (Z.to_nat i - 1)%nat) by lia.
  rewrite Hn. cbn [tri_fuel].
  assert (E0 : (i =? 0)%Z = false) by (apply Z_eqb_neq_0; exact Hne0).
  assert (E1 : (i =? 1)%Z = false) by (apply Z_eqb_neq_1; exact Hne1).
  rewrite E0, E1. cbn iota.
  rewrite Heven. cbn iota.
  rewrite tri_fuel_indep with (fuel := (Z.to_nat i - 1)%nat) (i := i - 2).
  - fold (tri (i - 2)). rewrite Ht1. lia.
  - lia.
  - rewrite Z2Nat.inj_sub by lia. lia.
Qed.

Lemma tri_nonneg : forall i, 0 <= i -> 0 <= tri i.
Proof.
  intros i Hi.
  remember (Z.to_nat i) as n eqn:Hn.
  revert i Hi Hn.
  induction n as [n IH] using (well_founded_induction_type lt_wf); intros i Hi Hn.
  destruct (Z.eq_dec i 0) as [Heq0 | Hne0]. { subst. unfold tri. simpl. lia. }
  destruct (Z.eq_dec i 1) as [Heq1 | Hne1]. { subst. unfold tri. simpl. lia. }
  assert (Hi2 : i >= 2) by lia.
  destruct (Z.even i) eqn:Heven.
  - pose proof (tri_even i Hi Heven) as Heven_eq.
    rewrite Heven_eq.
    assert (0 <= Z.quot i 2) by (apply Z.quot_pos; lia). lia.
  - assert (Hodd : Z.even i = false) by exact Heven.
    assert (Hi3 : 3 <= i).
    { destruct (Z.eq_dec i 2) as [Heq2 | Hne2].
      - subst. rewrite Z.even_2 in Heven. discriminate.
      - lia. }
    pose proof (tri_odd_recurrence i Hi3 Hodd) as Hodd_eq.
    rewrite Hodd_eq.
    assert (Hn1 : (Z.to_nat (i - 1) < n)%nat) by (rewrite Z2Nat.inj_sub by lia; lia).
    assert (Hn2 : (Z.to_nat (i - 2) < n)%nat) by (rewrite Z2Nat.inj_sub by lia; lia).
    assert (0 <= tri (i - 1)).
    { apply (IH (Z.to_nat (i - 1)) Hn1 (i - 1) ltac:(lia) eq_refl). }
    assert (0 <= tri (i - 2)).
    { apply (IH (Z.to_nat (i - 2)) Hn2 (i - 2) ltac:(lia) eq_refl). }
    assert (0 <= Z.quot (i + 1) 2) by (apply Z.quot_pos; lia). lia.
Qed.

Lemma sublist_0_Zlength : forall {A} (l : list A), sublist 0 (Zlength l) l = l.
Proof.
  intros A l.
  unfold sublist.
  rewrite skipn_O.
  assert (Hlen : Z.to_nat (Zlength l) = length l) by (rewrite Zlength_correct; apply Nat2Z.id).
  rewrite Hlen.
  apply firstn_all.
Qed.

Lemma tri_sequence_prefix_app : forall n i,
  0 <= i <= n ->
  sublist 0 (i + 1) (tri_sequence n) = sublist 0 i (tri_sequence n) ++ (tri i :: nil).
Proof.
  intros n i Hi.
  unfold tri_sequence.
  unfold sublist.
  rewrite !skipn_O.
  rewrite !firstn_map.
  rewrite !Zseq_firstn by (try rewrite Zseq_length; lia).
  replace (Z.to_nat (i + 1)) with (Z.to_nat i + 1)%nat
    by (rewrite Z2Nat.inj_add by lia; lia).
  rewrite Zseq_app.
  simpl. rewrite map_app. simpl.
  rewrite Z2Nat.id by lia. reflexivity.
Qed.

Lemma tri_sequence_first2 : forall n,
  1 <= n -> sublist 0 2 (tri_sequence n) = 1 :: 3 :: nil.
Proof.
  intros n Hn.
  assert (H : sublist 0 2 (tri_sequence n) = sublist 0 1 (tri_sequence n) ++ (tri 1 :: nil))
    by (apply (tri_sequence_prefix_app n 1); lia).
  assert (H0 : sublist 0 1 (tri_sequence n) = tri 0 :: nil).
  { replace 1 with (0 + 1) by lia.
    rewrite (tri_sequence_prefix_app n 0) by lia.
    unfold sublist. simpl. reflexivity. }
  rewrite H, H0.
  unfold tri. simpl. reflexivity.
Qed.
