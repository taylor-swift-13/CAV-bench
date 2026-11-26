Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.micromega.Lia.
Require Import p031_is_prime.

Local Open Scope Z_scope.

Definition IsPrimeZ (n : Z) : Prop :=
  1 < n /\
  forall d : Z, 1 < d -> d < n -> Z.rem n d <> 0.

Definition problem_31_spec_z (n output : Z) : Prop :=
  0 <= n /\
  (output = 0 \/ output = 1) /\
  (IsPrimeZ n <-> output = 1).

Lemma not_prime_lt_2 :
  forall n, 0 <= n -> n < 2 -> ~ IsPrimeZ n.
Proof.
  intros n Hn Hlt [Hgt _].
  lia.
Qed.

Lemma prime_by_trial_division :
  forall n i,
    0 <= n ->
    2 <= n ->
    2 <= i ->
    (i - 1) * (i - 1) <= n ->
    i * i > n ->
    (forall k, 2 <= k < i -> Z.rem n k <> 0) ->
    IsPrimeZ n.
Proof.
  intros n i Hn Hn2 Hi Hsq_prev Hsq Hnodiv.
  split.
  - lia.
  - intros d Hd1 Hdlt Hrem.
    destruct (Z_lt_ge_dec d i) as [Hdlt_i | Hdge_i].
    + assert (Hd_range : 2 <= d < i) by lia.
      exact ((Hnodiv d Hd_range) Hrem).
    + pose (q := Z.quot n d).
      assert (Hdecomp : n = d * q).
      { unfold q.
        destruct (Z.quot_exact n d) as [_ Hqexact].
        - lia.
        - apply Hqexact. exact Hrem. }
      assert (Hqpos : 0 < q).
      { nia. }
      assert (Hqne1 : q <> 1).
      { intro Hq1. rewrite Hq1 in Hdecomp. nia. }
      assert (Hqge2 : 2 <= q) by lia.
      assert (Hqlt : q < i) by nia.
      assert (Hqdiv : Z.rem n q = 0).
      { rewrite Hdecomp.
        apply Z.rem_mul. lia. }
      assert (Hqrange : 2 <= q < i) by lia.
      exact ((Hnodiv q Hqrange) Hqdiv).
Qed.

Lemma composite_by_divisor :
  forall n i,
    0 <= n ->
    2 <= i ->
    i < n ->
    Z.rem n i = 0 ->
    ~ IsPrimeZ n.
Proof.
  intros n i Hn Hi Hiltn Hmod [Hprime Hnodiv].
  assert (Hi1 : 1 < i) by lia.
  specialize (Hnodiv i Hi1 Hiltn Hmod).
  contradiction.
Qed.
