Require Import Coq.ZArith.ZArith.
Require Import Coq.micromega.Psatz.
Local Open Scope Z_scope.

Require Import p139_special_factorial.

Lemma factorial_0_eq : factorial 0 = 1.
Proof. unfold factorial, factorial_fuel. simpl. reflexivity. Qed.

Lemma factorial_1_eq : factorial 1 = 1.
Proof. unfold factorial, factorial_fuel. simpl. reflexivity. Qed.

Lemma factorial_2_eq : factorial 2 = 2.
Proof. unfold factorial, factorial_fuel. simpl. reflexivity. Qed.

Lemma factorial_3_eq : factorial 3 = 6.
Proof. unfold factorial, factorial_fuel. simpl. reflexivity. Qed.

Lemma factorial_4_eq : factorial 4 = 24.
Proof. unfold factorial, factorial_fuel. simpl. reflexivity. Qed.

Lemma factorial_5_eq : factorial 5 = 120.
Proof. unfold factorial, factorial_fuel. simpl. reflexivity. Qed.

Lemma factorial_6_eq : factorial 6 = 720.
Proof. unfold factorial, factorial_fuel. simpl. reflexivity. Qed.

Lemma factorial_7_eq : factorial 7 = 5040.
Proof. unfold factorial, factorial_fuel. simpl. reflexivity. Qed.

Lemma bfact_coq_0_eq : bfact_coq 0 = 1.
Proof. unfold bfact_coq, bfact_fuel. simpl. reflexivity. Qed.

Lemma bfact_coq_1_eq : bfact_coq 1 = 1.
Proof. unfold bfact_coq, bfact_fuel, factorial_fuel. simpl. reflexivity. Qed.

Lemma bfact_coq_2_eq : bfact_coq 2 = 2.
Proof. unfold bfact_coq, bfact_fuel, factorial_fuel. simpl. reflexivity. Qed.

Lemma bfact_coq_3_eq : bfact_coq 3 = 12.
Proof. unfold bfact_coq, bfact_fuel, factorial_fuel. simpl. reflexivity. Qed.

Lemma bfact_coq_4_eq : bfact_coq 4 = 288.
Proof. unfold bfact_coq, bfact_fuel, factorial_fuel. simpl. reflexivity. Qed.

Lemma bfact_coq_5_eq : bfact_coq 5 = 34560.
Proof. unfold bfact_coq, bfact_fuel, factorial_fuel. simpl. reflexivity. Qed.

Lemma bfact_coq_6_eq : bfact_coq 6 = 24883200.
Proof. unfold bfact_coq, bfact_fuel, factorial_fuel. simpl. reflexivity. Qed.

Lemma bfact_coq_7_eq : bfact_coq 7 = 125411328000.
Proof. unfold bfact_coq, bfact_fuel, factorial_fuel. simpl. reflexivity. Qed.

Lemma bfact_coq_8_eq : bfact_coq 8 = 5056584744960000.
Proof. unfold bfact_coq, bfact_fuel, factorial_fuel. simpl. reflexivity. Qed.

Lemma factorial_case_analysis : forall (i : Z) (fi : Z),
  1 <= i <= 8 ->
  fi = factorial (i - 1) ->
  fi * i <= 9223372036854775807.
Proof.
  intros i fi Hi Hfi.
  subst fi.
  assert (Hcases : i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8).
  { lia. }
  destruct Hcases as [H1 | [H2 | [H3 | [H4 | [H5 | [H6 | [H7 | H8]]]]]]];
    subst i; simpl; lia.
Qed.

Lemma bfact_coq_case_analysis : forall (i : Z) (bi : Z) (fi : Z),
  1 <= i <= 8 ->
  bi = bfact_coq (i - 1) ->
  fi = factorial (i - 1) ->
  bi * (fi * i) <= 9223372036854775807.
Proof.
  intros i bi fi Hi Hbi Hfi.
  subst bi fi.
  assert (Hcases : i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8).
  { lia. }
  destruct Hcases as [H1 | [H2 | [H3 | [H4 | [H5 | [H6 | [H7 | H8]]]]]]];
    subst i; simpl; lia.
Qed.

Lemma factorial_step : forall (i : Z),
  1 <= i <= 8 ->
  factorial i = factorial (i - 1) * i.
Proof.
  intros i Hi.
  assert (Hcases : i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8).
  { lia. }
  destruct Hcases as [H1 | [H2 | [H3 | [H4 | [H5 | [H6 | [H7 | H8]]]]]]];
    subst i; simpl; reflexivity.
Qed.

Lemma bfact_coq_step : forall (i : Z),
  1 <= i <= 8 ->
  bfact_coq i = bfact_coq (i - 1) * factorial i.
Proof.
  intros i Hi.
  assert (Hcases : i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8).
  { lia. }
  destruct Hcases as [H1 | [H2 | [H3 | [H4 | [H5 | [H6 | [H7 | H8]]]]]]];
    subst i; simpl; reflexivity.
Qed.
