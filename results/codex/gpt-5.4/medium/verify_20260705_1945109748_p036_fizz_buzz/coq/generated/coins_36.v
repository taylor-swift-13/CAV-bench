Require Import Coq.ZArith.ZArith.
Require Import Coq.Program.Wf.
Require Import Coq.Arith.Wf_nat.
Require Import Coq.micromega.Lia.

Local Open Scope Z_scope.

Program Fixpoint count_digit7 (q : Z) {measure (Z.to_nat q)} : Z :=
  match Z_gt_dec q 0 with
  | left _ =>
      (if Z.eqb (Z.modulo q 10) 7 then 1 else 0) +
      count_digit7 (Z.div q 10)
  | right _ => 0
  end.
Next Obligation.
  apply Nat2Z.inj_lt.
  rewrite Z2Nat.id by (apply Z.div_pos; lia).
  rewrite Z2Nat.id by lia.
  destruct (Z_lt_ge_dec q 10).
  - rewrite Z.div_small; lia.
  - apply Z.div_lt_upper_bound; lia.
Qed.

Fixpoint fizzbuzz_upto_nat (n : nat) : Z :=
  match n with
  | O => 0
  | S n' =>
      fizzbuzz_upto_nat n' +
        let i := Z.of_nat n' in
        if orb (Z.eqb (Z.modulo i 11) 0) (Z.eqb (Z.modulo i 13) 0)
        then count_digit7 i
        else 0
  end.

Definition fizzbuzz_upto (n : Z) : Z :=
  fizzbuzz_upto_nat (Z.to_nat n).

Definition problem_36_spec_z (n output : Z) : Prop :=
  0 <= n /\ output = fizzbuzz_upto n.

Lemma count_digit7_nonneg : forall q, 0 <= count_digit7 q.
Proof.
  apply (well_founded_induction
           (Wf_nat.well_founded_ltof _ Z.to_nat)).
  intros q IH.
  rewrite count_digit7_equation.
  destruct (Z_gt_dec q 0).
  - specialize (IH (q / 10)).
    assert (Z.to_nat (q / 10) < Z.to_nat q).
    {
      apply Nat2Z.inj_lt.
      rewrite Z2Nat.id by (apply Z.div_pos; lia).
      rewrite Z2Nat.id by lia.
      destruct (Z_lt_ge_dec q 10).
      + rewrite Z.div_small; lia.
      + apply Z.div_lt_upper_bound; lia.
    }
    specialize (IH H).
    destruct (Z.eqb (q mod 10) 7); lia.
  - lia.
Qed.

Lemma count_digit7_le_self : forall q, 0 <= q -> count_digit7 q <= q.
Proof.
  apply (well_founded_induction
           (Wf_nat.well_founded_ltof _ Z.to_nat)).
  intros q IH Hq.
  rewrite count_digit7_equation.
  destruct (Z_gt_dec q 0).
  - specialize (IH (q / 10)).
    assert (Z.to_nat (q / 10) < Z.to_nat q).
    {
      apply Nat2Z.inj_lt.
      rewrite Z2Nat.id by (apply Z.div_pos; lia).
      rewrite Z2Nat.id by lia.
      destruct (Z_lt_ge_dec q 10).
      + rewrite Z.div_small; lia.
      + apply Z.div_lt_upper_bound; lia.
    }
    specialize (IH H0).
    assert (0 <= q / 10) by (apply Z.div_pos; lia).
    specialize (IH H1).
    destruct (Z.eqb (q mod 10) 7); lia.
  - lia.
Qed.

Lemma count_digit7_zero : count_digit7 0 = 0.
Proof.
  rewrite count_digit7_equation.
  destruct (Z_gt_dec 0 0); lia.
Qed.

Lemma count_digit7_step_hit : forall q,
  0 < q ->
  q mod 10 = 7 ->
  count_digit7 q = 1 + count_digit7 (q / 10).
Proof.
  intros q Hq Hmod.
  rewrite count_digit7_equation.
  destruct (Z_gt_dec q 0); try lia.
  rewrite Hmod.
  simpl.
  lia.
Qed.

Lemma count_digit7_step_miss : forall q,
  0 < q ->
  q mod 10 <> 7 ->
  count_digit7 q = count_digit7 (q / 10).
Proof.
  intros q Hq Hmod.
  rewrite count_digit7_equation.
  destruct (Z_gt_dec q 0); try lia.
  destruct (Z.eqb_spec (q mod 10) 7); try contradiction.
  lia.
Qed.

Lemma fizzbuzz_upto_nonneg : forall n, 0 <= fizzbuzz_upto n.
Proof.
  intros n.
  unfold fizzbuzz_upto.
  induction (Z.to_nat n); simpl; lia.
Qed.

Lemma fizzbuzz_upto_step_div11 : forall i,
  0 <= i ->
  i mod 11 = 0 ->
  fizzbuzz_upto (i + 1) = fizzbuzz_upto i + count_digit7 i.
Proof.
  intros i Hi Hmod.
  unfold fizzbuzz_upto.
  rewrite Z2Nat.inj_add by lia.
  simpl.
  replace (Z.of_nat (Z.to_nat i)) with i by (rewrite Z2Nat.id; lia).
  rewrite Hmod.
  reflexivity.
Qed.

Lemma fizzbuzz_upto_step_div13 : forall i,
  0 <= i ->
  i mod 13 = 0 ->
  i mod 11 <> 0 ->
  fizzbuzz_upto (i + 1) = fizzbuzz_upto i + count_digit7 i.
Proof.
  intros i Hi Hmod13 Hmod11.
  unfold fizzbuzz_upto.
  rewrite Z2Nat.inj_add by lia.
  simpl.
  replace (Z.of_nat (Z.to_nat i)) with i by (rewrite Z2Nat.id; lia).
  destruct (Z.eqb_spec (i mod 11) 0); try contradiction.
  rewrite Hmod13.
  reflexivity.
Qed.

Lemma fizzbuzz_upto_step_none : forall i,
  0 <= i ->
  i mod 11 <> 0 ->
  i mod 13 <> 0 ->
  fizzbuzz_upto (i + 1) = fizzbuzz_upto i.
Proof.
  intros i Hi Hmod11 Hmod13.
  unfold fizzbuzz_upto.
  rewrite Z2Nat.inj_add by lia.
  simpl.
  replace (Z.of_nat (Z.to_nat i)) with i by (rewrite Z2Nat.id; lia).
  destruct (Z.eqb_spec (i mod 11) 0); try contradiction.
  destruct (Z.eqb_spec (i mod 13) 0); try contradiction.
  reflexivity.
Qed.

Lemma problem_36_spec_z_unfold : forall n output,
  problem_36_spec_z n output <-> 0 <= n /\ output = fizzbuzz_upto n.
Proof.
  intros; unfold problem_36_spec_z; tauto.
Qed.
