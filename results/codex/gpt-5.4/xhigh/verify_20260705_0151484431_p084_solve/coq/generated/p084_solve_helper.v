Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Lia.
From AUXLib Require Import ListLib.
Require Import string_bridge.
Require Import p084_solve.

Import ListNotations.

Local Open Scope Z_scope.
Local Open Scope list_scope.

Lemma decimal_digit_sum_fuel_le :
  forall fuel n,
    0 <= n ->
    decimal_digit_sum_fuel fuel n <= n.
Proof.
  induction fuel as [|fuel IH]; intros n Hn; simpl.
  - lia.
  - destruct (Z.leb_spec n 0).
    + lia.
    + assert (Hq : 0 <= n ÷ 10) by (apply Z.quot_pos; lia).
      assert (Hr : 0 <= Z.rem n 10 < 10) by (apply Z.rem_bound_pos; lia).
      specialize (IH (n ÷ 10) Hq).
      assert (Hdecomp : n = 10 * (n ÷ 10) + Z.rem n 10) by
        (apply Z.quot_rem; lia).
      lia.
Qed.

Lemma decimal_digit_sum_le :
  forall n,
    0 <= n ->
    decimal_digit_sum n <= n.
Proof.
  intros n Hn.
  unfold decimal_digit_sum.
  apply decimal_digit_sum_fuel_le.
  exact Hn.
Qed.

Lemma decimal_sum_value_le :
  forall orig sum,
    0 <= orig ->
    decimal_sum_value orig sum ->
    sum <= orig.
Proof.
  intros orig sum Horig Hval.
  unfold decimal_sum_value in Hval.
  subst sum.
  apply decimal_digit_sum_le.
  exact Horig.
Qed.

Lemma base_digits_pos_fuel_length_le :
  forall fuel n,
    0 <= n ->
    Zlength (base_digits_pos_fuel fuel n 2) <= n.
Proof.
  induction fuel as [|fuel IH]; intros n Hn; simpl.
  - exact Hn.
  - destruct (Z.leb_spec n 0).
    + exact Hn.
    + destruct (Z.eqb_spec (n ÷ 2) 0).
      * simpl. change (1 <= n)%Z. lia.
      * rewrite Zlength_app.
        simpl.
        assert (Hqnonneg : 0 <= n ÷ 2) by (apply Z.quot_pos; lia).
        specialize (IH (n ÷ 2) Hqnonneg).
        assert (Hqlt : n ÷ 2 < n) by (apply Z.quot_lt; lia).
        assert (Hstep :
                  Zlength (base_digits_pos_fuel fuel (n ÷ 2) 2) + 1 <=
                  (n ÷ 2) + 1) by lia.
        eapply Z.le_trans; [exact Hstep|lia].
Qed.

Lemma binary_digits_length_le :
  forall n,
    0 <= n ->
    Zlength (binary_digits n) <= n.
Proof.
  intros n Hn.
  unfold binary_digits.
  destruct (Z.leb_spec n 0).
  - exact Hn.
  - apply base_digits_pos_fuel_length_le; lia.
Qed.

Lemma binary_digits_positive_nonempty :
  forall n,
    0 < n ->
    0 < Zlength (binary_digits n).
Proof.
  intros n Hn.
  unfold binary_digits.
  destruct (Z.leb n 0) eqn:Hle.
  - apply Z.leb_le in Hle; lia.
  - destruct (Z.to_nat n) as [|fuel] eqn:Hfuel.
    + apply Z2Nat.inj_0 in Hfuel; lia.
    + rewrite base_digits_pos_fuel_step by lia.
      rewrite Zlength_app.
      simpl.
      lia.
Qed.

Lemma binary_count_state_bits_le :
  forall orig t bits,
    0 <= orig ->
    binary_count_state orig t bits ->
    bits <= orig.
Proof.
  intros orig t bits Horig Hstate.
  unfold binary_count_state in Hstate.
  destruct Hstate as (_ & Hbits & fuel & _ & Hlen).
  assert (Hlen_le :
            Zlength (base_digits_pos_fuel fuel t 2) <= t)
    by (apply base_digits_pos_fuel_length_le; lia).
  assert (Hbin_le : Zlength (binary_digits orig) <= orig)
    by (apply binary_digits_length_le; lia).
  lia.
Qed.
