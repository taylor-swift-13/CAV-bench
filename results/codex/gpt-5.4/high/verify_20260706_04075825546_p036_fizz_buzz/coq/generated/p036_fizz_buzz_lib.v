Require Import Coq.ZArith.ZArith.
Require Import Coq.micromega.Lia.

Local Open Scope Z_scope.

Definition digit7 (d : Z) : Z :=
  if Z.eqb d 7 then 1 else 0.

Definition count_digit7 (k : Z) : Z :=
  digit7 (k mod 10) +
  digit7 ((k / 10) mod 10) +
  digit7 ((k / 100) mod 10) +
  digit7 ((k / 1000) mod 10) +
  digit7 ((k / 10000) mod 10) +
  digit7 ((k / 100000) mod 10).

Fixpoint fizzbuzz_upto_nat (n : nat) : Z :=
  match n with
  | O => 0
  | S n' =>
      fizzbuzz_upto_nat n' +
      if Z.eqb (Z.of_nat n' mod 11) 0 then count_digit7 (Z.of_nat n')
      else if Z.eqb (Z.of_nat n' mod 13) 0 then count_digit7 (Z.of_nat n')
      else 0
  end.

Definition fizzbuzz_upto (n : Z) : Z :=
  fizzbuzz_upto_nat (Z.to_nat n).

Definition problem_36_spec_z (n output : Z) : Prop :=
  output = fizzbuzz_upto n.

Lemma digit7_range : forall d, 0 <= digit7 d <= 1.
Proof.
  intros d.
  unfold digit7.
  destruct (Z.eqb_spec d 7); lia.
Qed.

Lemma count_digit7_nonneg : forall k, 0 <= count_digit7 k.
Proof.
  intros k.
  unfold count_digit7.
  pose proof (digit7_range (k mod 10)).
  pose proof (digit7_range ((k / 10) mod 10)).
  pose proof (digit7_range ((k / 100) mod 10)).
  pose proof (digit7_range ((k / 1000) mod 10)).
  pose proof (digit7_range ((k / 10000) mod 10)).
  pose proof (digit7_range ((k / 100000) mod 10)).
  lia.
Qed.

Lemma count_digit7_0 : count_digit7 0 = 0.
Proof.
  reflexivity.
Qed.

Lemma count_digit7_last_digit_7_ge_1 :
  forall k, 0 <= k -> k mod 10 = 7 -> 1 <= count_digit7 k.
Proof.
  intros k Hk Hmod.
  unfold count_digit7.
  unfold digit7 at 1.
  rewrite Hmod, Z.eqb_refl.
  pose proof (digit7_range ((k / 10) mod 10)).
  pose proof (digit7_range ((k / 100) mod 10)).
  pose proof (digit7_range ((k / 1000) mod 10)).
  pose proof (digit7_range ((k / 10000) mod 10)).
  pose proof (digit7_range ((k / 100000) mod 10)).
  lia.
Qed.

Lemma count_digit7_le_6 :
  forall k, count_digit7 k <= 6.
Proof.
  intros k.
  unfold count_digit7.
  pose proof (digit7_range (k mod 10)).
  pose proof (digit7_range ((k / 10) mod 10)).
  pose proof (digit7_range ((k / 100) mod 10)).
  pose proof (digit7_range ((k / 1000) mod 10)).
  pose proof (digit7_range ((k / 10000) mod 10)).
  pose proof (digit7_range ((k / 100000) mod 10)).
  lia.
Qed.

Lemma count_digit7_peel :
  forall k,
    0 <= k ->
    k <= 46340 ->
    count_digit7 k = digit7 (k mod 10) + count_digit7 (k / 10).
Proof.
  intros k Hk Hbound.
  unfold count_digit7 at 1 2.
  replace (((k / 10) / 10) mod 10) with ((k / 100) mod 10)
    by (rewrite Z.div_div by lia; reflexivity).
  replace (((k / 10) / 100) mod 10) with ((k / 1000) mod 10)
    by (rewrite Z.div_div by lia; reflexivity).
  replace (((k / 10) / 1000) mod 10) with ((k / 10000) mod 10)
    by (rewrite Z.div_div by lia; reflexivity).
  replace (((k / 10) / 10000) mod 10) with ((k / 100000) mod 10)
    by (rewrite Z.div_div by lia; reflexivity).
  replace (((k / 10) / 100000) mod 10) with 0.
  2:{
    assert (Hsmall : (k / 10) / 100000 = 0).
    {
      apply Z.div_small.
      split.
      - apply Z.div_pos; lia.
      - assert (k / 10 <= 4634) by (apply Z.div_le_upper_bound; lia).
        lia.
    }
    rewrite Hsmall.
    reflexivity.
  }
  unfold digit7.
  destruct (Z.eqb_spec 0 7); lia.
Qed.

Lemma count_digit7_peel_eq7 :
  forall k,
    0 < k ->
    k <= 46340 ->
    k mod 10 = 7 ->
    count_digit7 k = 1 + count_digit7 (k / 10).
Proof.
  intros k Hpos Hbound Hmod.
  rewrite count_digit7_peel by lia.
  unfold digit7.
  rewrite Hmod, Z.eqb_refl.
  lia.
Qed.

Lemma count_digit7_peel_neq7 :
  forall k,
    0 < k ->
    k <= 46340 ->
    k mod 10 <> 7 ->
    count_digit7 k = count_digit7 (k / 10).
Proof.
  intros k Hpos Hbound Hmod.
  rewrite count_digit7_peel by lia.
  unfold digit7.
  destruct (Z.eqb_spec (k mod 10) 7); lia.
Qed.

Lemma fizzbuzz_upto_0 : fizzbuzz_upto 0 = 0.
Proof.
  reflexivity.
Qed.

Lemma fizzbuzz_upto_succ_raw :
  forall i,
    0 <= i ->
    fizzbuzz_upto (i + 1) =
      fizzbuzz_upto i +
      if Z.eqb (i mod 11) 0 then count_digit7 i
      else if Z.eqb (i mod 13) 0 then count_digit7 i
      else 0.
Proof.
  intros i Hi.
  unfold fizzbuzz_upto.
  rewrite Z2Nat.inj_add by lia.
  change (Z.to_nat 1) with 1%nat.
  replace (Z.to_nat i + 1)%nat with (S (Z.to_nat i)) by lia.
  change (fizzbuzz_upto_nat (S (Z.to_nat i))) with
    (fizzbuzz_upto_nat (Z.to_nat i) +
      if Z.eqb (Z.of_nat (Z.to_nat i) mod 11) 0
      then count_digit7 (Z.of_nat (Z.to_nat i))
      else if Z.eqb (Z.of_nat (Z.to_nat i) mod 13) 0
      then count_digit7 (Z.of_nat (Z.to_nat i))
      else 0).
  do 3 (replace (Z.of_nat (Z.to_nat i)) with i by lia).
  reflexivity.
Qed.

Lemma fizzbuzz_upto_succ_div11 :
  forall i,
    0 <= i ->
    i mod 11 = 0 ->
    fizzbuzz_upto (i + 1) = fizzbuzz_upto i + count_digit7 i.
Proof.
  intros i Hi Hmod.
  rewrite fizzbuzz_upto_succ_raw by lia.
  rewrite Hmod, Z.eqb_refl.
  lia.
Qed.

Lemma fizzbuzz_upto_succ_div13_only :
  forall i,
    0 <= i ->
    i mod 13 = 0 ->
    i mod 11 <> 0 ->
    fizzbuzz_upto (i + 1) = fizzbuzz_upto i + count_digit7 i.
Proof.
  intros i Hi H13 H11.
  rewrite fizzbuzz_upto_succ_raw by lia.
  destruct (Z.eqb_spec (i mod 11) 0); try contradiction.
  rewrite H13, Z.eqb_refl.
  lia.
Qed.

Lemma fizzbuzz_upto_succ_other :
  forall i,
    0 <= i ->
    i mod 11 <> 0 ->
    i mod 13 <> 0 ->
    fizzbuzz_upto (i + 1) = fizzbuzz_upto i.
Proof.
  intros i Hi H11 H13.
  rewrite fizzbuzz_upto_succ_raw by lia.
  destruct (Z.eqb_spec (i mod 11) 0); try contradiction.
  destruct (Z.eqb_spec (i mod 13) 0); try contradiction.
  lia.
Qed.
