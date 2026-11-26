Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
Require Import p121_solutions.
Local Open Scope Z_scope.

Lemma sum_odd_at_even_upto_0 :
  forall l, sum_odd_at_even_upto 0 l = 0.
Proof.
  intros l.
  unfold sum_odd_at_even_upto.
  simpl.
  reflexivity.
Qed.

Lemma sum_odd_at_even_upto_nat_S_odd :
  forall n l,
    Z.rem (Znth (2 * Z.of_nat n) l 0) 2 = 1 ->
    sum_odd_at_even_upto_nat (S n) l =
    sum_odd_at_even_upto_nat n l + Znth (2 * Z.of_nat n) l 0.
Proof.
  intros n l Hrem.
  unfold sum_odd_at_even_upto_nat at 1.
  fold sum_odd_at_even_upto_nat.
  rewrite Hrem.
  reflexivity.
Qed.

Lemma sum_odd_at_even_upto_nat_S_not_odd :
  forall n l,
    Z.rem (Znth (2 * Z.of_nat n) l 0) 2 <> 1 ->
    sum_odd_at_even_upto_nat (S n) l = sum_odd_at_even_upto_nat n l.
Proof.
  intros n l Hrem.
  unfold sum_odd_at_even_upto_nat at 1.
  fold sum_odd_at_even_upto_nat.
  destruct (Z.eqb (Z.rem (Znth (2 * Z.of_nat n) l 0) 2) 1) eqn:Heq.
  - apply Z.eqb_eq in Heq. contradiction.
  - reflexivity.
Qed.

Lemma sum_odd_at_even_upto_S_odd :
  forall i l,
    0 <= i ->
    Z.rem (Znth (2 * i) l 0) 2 = 1 ->
    sum_odd_at_even_upto (i + 1) l =
    sum_odd_at_even_upto i l + Znth (2 * i) l 0.
Proof.
  intros i l Hi Hrem.
  unfold sum_odd_at_even_upto.
  rewrite Z2Nat.inj_add by lia.
  replace (Z.to_nat i + Z.to_nat 1)%nat with (S (Z.to_nat i)) by lia.
  rewrite sum_odd_at_even_upto_nat_S_odd.
  - rewrite Z2Nat.id by lia. reflexivity.
  - rewrite Z2Nat.id by lia. exact Hrem.
Qed.

Lemma sum_odd_at_even_upto_S_not_odd :
  forall i l,
    0 <= i ->
    Z.rem (Znth (2 * i) l 0) 2 <> 1 ->
    sum_odd_at_even_upto (i + 1) l = sum_odd_at_even_upto i l.
Proof.
  intros i l Hi Hrem.
  unfold sum_odd_at_even_upto.
  rewrite Z2Nat.inj_add by lia.
  replace (Z.to_nat i + Z.to_nat 1)%nat with (S (Z.to_nat i)) by lia.
  rewrite sum_odd_at_even_upto_nat_S_not_odd.
  - reflexivity.
  - rewrite Z2Nat.id by lia. exact Hrem.
Qed.

Lemma Znth_out_of_range :
  forall A (l : list A) n (d : A),
    n >= Zlength l ->
    Znth n l d = d.
Proof.
  intros A l n d H.
  unfold Znth.
  apply nth_overflow.
  rewrite Zlength_correct in H.
  lia.
Qed.

Lemma sum_odd_at_even_upto_nat_S_eq :
  forall n l,
    sum_odd_at_even_upto_nat (S n) l =
    let s := sum_odd_at_even_upto_nat n l in
    let x := Znth (2 * Z.of_nat n) l 0 in
    if Z.eqb (Z.rem x 2) 1 then s + x else s.
Proof.
  intros. unfold sum_odd_at_even_upto_nat. reflexivity.
Qed.

Lemma sum_odd_at_even_upto_nat_S_stable :
  forall n l,
    2 * Z.of_nat n >= Zlength l ->
    sum_odd_at_even_upto_nat (S n) l = sum_odd_at_even_upto_nat n l.
Proof.
  intros n l Hbound.
  assert (HZnth : Znth (2 * Z.of_nat n) l 0 = 0).
  { apply Znth_out_of_range. lia. }
  assert (Hrem : Z.rem 0 2 = 0).
  { apply Z.rem_small; lia. }
  rewrite sum_odd_at_even_upto_nat_S_eq.
  change ((let s := sum_odd_at_even_upto_nat n l in
           let x := Znth (2 * Z.of_nat n) l 0 in
           if Z.eqb (Z.rem x 2) 1 then s + x else s)
          = sum_odd_at_even_upto_nat n l)
    with ((if Z.eqb (Z.rem (Znth (2 * Z.of_nat n) l 0) 2) 1
           then sum_odd_at_even_upto_nat n l + Znth (2 * Z.of_nat n) l 0
           else sum_odd_at_even_upto_nat n l)
          = sum_odd_at_even_upto_nat n l).
  rewrite HZnth.
  rewrite Hrem.
  destruct (Z.eqb 0 1) eqn:Heq.
  - apply Z.eqb_eq in Heq. discriminate.
  - reflexivity.
Qed.

Lemma sum_odd_at_even_upto_nat_stable :
  forall n m l,
    (2 * Z.of_nat n >= Zlength l) ->
    (n <= m)%nat ->
    sum_odd_at_even_upto_nat m l = sum_odd_at_even_upto_nat n l.
Proof.
  intros n m l Hbound Hle.
  revert n l Hbound Hle.
  induction m as [| m' IHm]; intros n l Hbound Hle.
  - apply Nat.le_0_r in Hle. subst. reflexivity.
  - apply Nat.le_succ_r in Hle. destruct Hle as [Hle | Heq].
    + rewrite sum_odd_at_even_upto_nat_S_stable.
      { apply IHm; assumption. }
      { 
        assert (Hge : Z.of_nat n <= Z.of_nat m') by (apply Nat2Z.inj_le; exact Hle).
        lia.
      }
    + subst. reflexivity.
Qed.

Lemma sum_odd_at_even_upto_stable :
  forall i l,
    0 <= i ->
    2 * i >= Zlength l ->
    sum_odd_at_even_upto i l = sum_odd_at_even_upto (Zlength l) l.
Proof.
  intros i l Hi Hbound.
  unfold sum_odd_at_even_upto.
  rewrite Zlength_correct.
  rewrite Nat2Z.id.
  assert (Hcase : (Z.to_nat i <= length l)%nat \/ (length l <= Z.to_nat i)%nat) by lia.
  destruct Hcase as [Hcase | Hcase].
  - rewrite sum_odd_at_even_upto_nat_stable
      with (n := Z.to_nat i) (m := length l) (l := l).
    + reflexivity.
    + rewrite Z2Nat.id by lia. exact Hbound.
    + exact Hcase.
  - rewrite sum_odd_at_even_upto_nat_stable
      with (n := length l) (m := Z.to_nat i) (l := l).
    + reflexivity.
    + rewrite Zlength_correct. lia.
    + exact Hcase.
Qed.
