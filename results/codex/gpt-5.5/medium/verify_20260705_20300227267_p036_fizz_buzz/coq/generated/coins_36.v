Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.funind.Recdef.
Require Import Coq.funind.FunInd.
Require Import Coq.micromega.Lia.

Local Open Scope Z_scope.

Function count_digit7 (q : Z) {measure Z.to_nat q} : Z :=
  match Z_lt_dec 0 q with
  | left _ =>
      match Z.eq_dec (q mod 10) 7 with
      | left _ => 1 + count_digit7 (q / 10)
      | right _ => count_digit7 (q / 10)
      end
  | right _ => 0
  end.
Proof.
  all: intros q H Hdec e Heq;
    apply Z2Nat.inj_lt;
    [apply Z.div_pos; lia | lia | apply Z.div_lt; lia].
Defined.

Function fizzbuzz_upto (n : Z) {measure Z.to_nat n} : Z :=
  match Z_lt_dec 0 n with
  | left _ =>
      match Z.eq_dec ((n - 1) mod 11) 0 with
      | left _ => fizzbuzz_upto (n - 1) + count_digit7 (n - 1)
      | right _ =>
          match Z.eq_dec ((n - 1) mod 13) 0 with
          | left _ => fizzbuzz_upto (n - 1) + count_digit7 (n - 1)
          | right _ => fizzbuzz_upto (n - 1)
          end
      end
  | right _ => 0
  end.
Proof.
  all: intros n H Hdec; try intros e Heq; try intros e2 Heq2;
    apply Z2Nat.inj_lt; lia.
Defined.

Definition problem_36_spec_z (n output : Z) : Prop :=
  output = fizzbuzz_upto n.

Lemma count_digit7_nonneg : forall q, 0 <= count_digit7 q.
Proof.
  intros q.
  functional induction (count_digit7 q); lia.
Qed.

Lemma count_digit7_step_pos : forall q,
  q > 0 ->
  count_digit7 q =
    (if q mod 10 =? 7 then 1 else 0) + count_digit7 (q / 10).
Proof.
  intros q Hq.
  rewrite count_digit7_equation.
  destruct (Z_lt_dec 0 q); [|lia].
  destruct (Z.eq_dec (q mod 10) 7) as [Heq|Hneq].
  - destruct (q mod 10 =? 7) eqn:Hb.
    + reflexivity.
    + apply Z.eqb_neq in Hb; lia.
  - destruct (q mod 10 =? 7) eqn:Hb.
    + apply Z.eqb_eq in Hb; lia.
    + reflexivity.
Qed.

Lemma count_digit7_zero_nonpos : forall q,
  q <= 0 ->
  count_digit7 q = 0.
Proof.
  intros q Hq.
  rewrite count_digit7_equation.
  destruct (Z_lt_dec 0 q); [lia|].
  reflexivity.
Qed.

Lemma count_digit7_div10_nonneg : forall q,
  q > 0 ->
  0 <= q / 10.
Proof.
  intros q Hq.
  apply Z.div_pos; lia.
Qed.

Lemma count_digit7_le_self : forall q,
  0 <= q ->
  count_digit7 q <= q.
Proof.
  intros q Hq.
  functional induction (count_digit7 q); try lia.
  - assert (0 <= q / 10) by (apply Z.div_pos; lia).
    specialize (IHz H).
    assert (q / 10 < q) by (apply Z.div_lt; lia).
    lia.
  - assert (0 <= q / 10) by (apply Z.div_pos; lia).
    specialize (IHz H).
    assert (q / 10 < q) by (apply Z.div_lt; lia).
    lia.
Qed.

Lemma fizzbuzz_upto_step : forall i,
  0 <= i ->
  fizzbuzz_upto (i + 1) =
    fizzbuzz_upto i +
      (if (i mod 11 =? 0) || (i mod 13 =? 0)
       then count_digit7 i
       else 0).
Proof.
  intros i Hi.
  rewrite fizzbuzz_upto_equation.
  destruct (Z_lt_dec 0 (i + 1)); [|lia].
  replace (i + 1 - 1) with i by lia.
  destruct (Z.eq_dec (i mod 11) 0) as [H11|H11].
  - destruct (i mod 11 =? 0) eqn:Hb11.
    + reflexivity.
    + apply Z.eqb_neq in Hb11; lia.
  - destruct (i mod 11 =? 0) eqn:Hb11.
    + apply Z.eqb_eq in Hb11; lia.
    + destruct (Z.eq_dec (i mod 13) 0) as [H13|H13].
      * destruct (i mod 13 =? 0) eqn:Hb13.
        { reflexivity. }
        { apply Z.eqb_neq in Hb13; lia. }
      * destruct (i mod 13 =? 0) eqn:Hb13.
        { apply Z.eqb_eq in Hb13; lia. }
        { simpl. lia. }
Qed.

Lemma fizzbuzz_upto_step_11 : forall i,
  0 <= i ->
  i mod 11 = 0 ->
  fizzbuzz_upto (i + 1) = fizzbuzz_upto i + count_digit7 i.
Proof.
  intros i Hi Hmod.
  rewrite fizzbuzz_upto_step by lia.
  destruct (i mod 11 =? 0) eqn:Hb11.
  - reflexivity.
  - apply Z.eqb_neq in Hb11; lia.
Qed.

Lemma fizzbuzz_upto_step_13 : forall i,
  0 <= i ->
  i mod 13 = 0 ->
  fizzbuzz_upto (i + 1) = fizzbuzz_upto i + count_digit7 i.
Proof.
  intros i Hi Hmod.
  rewrite fizzbuzz_upto_step by lia.
  destruct (i mod 11 =? 0) eqn:Hb11.
  - reflexivity.
  - destruct (i mod 13 =? 0) eqn:Hb13.
    + reflexivity.
    + apply Z.eqb_neq in Hb13; lia.
Qed.

Lemma fizzbuzz_upto_step_none : forall i,
  0 <= i ->
  i mod 11 <> 0 ->
  i mod 13 <> 0 ->
  fizzbuzz_upto (i + 1) = fizzbuzz_upto i.
Proof.
  intros i Hi H11 H13.
  rewrite fizzbuzz_upto_step by lia.
  destruct (i mod 11 =? 0) eqn:Hb11.
  - apply Z.eqb_eq in Hb11; lia.
  - destruct (i mod 13 =? 0) eqn:Hb13.
    + apply Z.eqb_eq in Hb13; lia.
    + simpl; lia.
Qed.

Lemma problem_36_spec_z_intro : forall n output,
  output = fizzbuzz_upto n ->
  problem_36_spec_z n output.
Proof.
  unfold problem_36_spec_z; auto.
Qed.
