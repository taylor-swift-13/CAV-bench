Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Lia.
Import ListNotations.
From AUXLib Require Import ListLib.
Require Import p106_f.
Local Open Scope Z_scope.

(** Helper lemmas for triangular *)
Lemma triangular_0 : triangular 0 = 0.
Proof.
  unfold triangular, triangular_fuel.
  simpl. reflexivity.
Qed.

Lemma triangular_fuel_0 : forall (fuel : nat),
  triangular_fuel fuel 0 = 0.
Proof.
  induction fuel; simpl; auto.
Qed.

Lemma triangular_fuel_succ : forall (fuel : nat) (i : Z),
  i >= 0 ->
  Z.of_nat (S fuel) >= i + 1 ->
  triangular_fuel (S fuel) (i + 1) = triangular_fuel fuel i + (i + 1).
Proof.
  induction fuel; intros.
  - (* base case: fuel = 0 *)
    simpl triangular_fuel at 1.
    destruct (Z.leb (i + 1) 0) eqn:Hle.
    + (* i + 1 <= 0, but i >= 0, so i = 0 and i+1=1 <= 0 is impossible *)
      lia.
    + (* i + 1 > 0 *)
      replace (i + 1 - 1) with i by lia.
      simpl. lia.
  - (* induction step *)
    simpl triangular_fuel at 1.
    destruct (Z.leb (i + 1) 0) eqn:Hle.
    + lia.
    + replace (i + 1 - 1) with i by lia.
      reflexivity.
Qed.

Lemma triangular_succ : forall (i : Z),
  i >= 0 ->
  triangular (i + 1) = triangular i + (i + 1).
Proof.
  intros. unfold triangular.
  assert (Z.to_nat (i + 1) = S (Z.to_nat i)).
  { rewrite Z2Nat.inj_add by lia. rewrite Nat.add_1_r. reflexivity. }
  rewrite H0.
  assert (Z.of_nat (S (Z.to_nat i)) >= i + 1).
  { rewrite Nat2Z.inj_succ. rewrite Z2Nat.id by lia. lia. }
  apply triangular_fuel_succ; lia.
Qed.

(** Helper lemmas for factorial *)
Lemma factorial_0 : factorial 0 = 1.
Proof.
  unfold factorial, factorial_fuel_106.
  simpl. reflexivity.
Qed.

Lemma factorial_fuel_106_0 : forall (fuel : nat),
  factorial_fuel_106 fuel 0 = 1.
Proof.
  induction fuel; simpl; auto.
Qed.

Lemma factorial_fuel_106_succ : forall (fuel : nat) (i : Z),
  i >= 0 ->
  Z.of_nat (S fuel) >= i + 1 ->
  factorial_fuel_106 (S fuel) (i + 1) = (i + 1) * factorial_fuel_106 fuel i.
Proof.
  induction fuel; intros.
  - (* base case: fuel = 0 *)
    simpl factorial_fuel_106 at 1.
    destruct (Z.leb (i + 1) 1) eqn:Hle.
    + (* i + 1 <= 1, so i = 0 *)
      assert (i = 0) by lia. subst i.
      simpl. lia.
    + (* i + 1 > 1 *)
      replace (i + 1 - 1) with i by lia.
      simpl. lia.
  - (* induction step *)
    simpl factorial_fuel_106 at 1.
    destruct (Z.leb (i + 1) 1) eqn:Hle.
    + assert (i = 0) by lia. subst i.
      rewrite factorial_fuel_106_0. simpl. ring.
    + replace (i + 1 - 1) with i by lia.
      reflexivity.
Qed.

Lemma factorial_succ : forall (i : Z),
  i >= 0 ->
  factorial (i + 1) = (i + 1) * factorial i.
Proof.
  intros. unfold factorial.
  assert (Z.to_nat (i + 1) = S (Z.to_nat i)).
  { rewrite Z2Nat.inj_add by lia. rewrite Nat.add_1_r. reflexivity. }
  rewrite H0.
  assert (Z.of_nat (S (Z.to_nat i)) >= i + 1).
  { rewrite Nat2Z.inj_succ. rewrite Z2Nat.id by lia. lia. }
  apply factorial_fuel_106_succ; lia.
Qed.

(** Helper lemmas for f_seq *)
Lemma f_seq_0 : f_seq 0 = [].
Proof.
  unfold f_seq. simpl. reflexivity.
Qed.

Lemma f_seq_succ : forall (i : Z),
  i >= 0 ->
  f_seq (i + 1) = f_seq i ++ [f_elem (i + 1)].
Proof.
  intros.
  unfold f_seq.
  rewrite Z2Nat.inj_add by lia.
  rewrite Zseq_app with (len1 := Z.to_nat i) (len2 := 1%nat).
  simpl.
  rewrite map_app.
  simpl.
  rewrite Z2Nat.id by lia.
  rewrite app_nil_r.
  reflexivity.
Qed.

Lemma f_elem_even : forall (i : Z),
  Z.even i = true -> f_elem i = factorial i.
Proof.
  intros. unfold f_elem. rewrite H. reflexivity.
Qed.

Lemma f_elem_odd : forall (i : Z),
  Z.even i = false -> f_elem i = triangular i.
Proof.
  intros. unfold f_elem. rewrite H. reflexivity.
Qed.

Lemma f_elem_mod2_even : forall (i : Z),
  i mod 2 = 0 -> f_elem i = factorial i.
Proof.
  intros. apply f_elem_even.
  apply Z.even_spec. rewrite H. reflexivity.
Qed.

Lemma f_elem_mod2_odd : forall (i : Z),
  i mod 2 <> 0 -> f_elem i = triangular i.
Proof.
  intros. apply f_elem_odd.
  destruct (Z.even_spec i) as [Heven|Hodd]; auto.
  exfalso. apply H. apply Zmod_divide. 2: assumption.
  exists (i / 2). lia.
Qed.

Lemma Z_mod_2_eq_0_even : forall (i : Z),
  i mod 2 = 0 -> Z.even i = true.
Proof.
  intros. apply Z.even_spec. rewrite H. reflexivity.
Qed.

Lemma Z_mod_2_ne_0_not_even : forall (i : Z),
  i mod 2 <> 0 -> Z.even i = false.
Proof.
  intros.
  destruct (Z.even_spec i) as [Heven|Hodd]; auto.
  exfalso. apply H. apply Zmod_divide. 2: assumption.
  exists (i / 2). lia.
Qed.

Lemma Zlength_f_seq : forall (n : Z),
  n >= 0 -> Zlength (f_seq n) = n.
Proof.
  intros.
  unfold f_seq.
  rewrite Zlength_correct.
  rewrite map_length.
  rewrite Zseq_length.
  rewrite Z2Nat.id; auto.
Qed.

Lemma Z_mod_2_eq_0_even : forall (i : Z),
  i mod 2 = 0 -> Z.even i = true.
Proof.
  intros. apply Zeven_mod2. assumption.
Qed.

Lemma Z_mod_2_ne_0_not_even : forall (i : Z),
  i mod 2 <> 0 -> Z.even i = false.
Proof.
  intros.
  destruct (Z.even_spec i); auto.
  exfalso. apply H. apply Zmod_even. assumption.
Qed.