Require Import Coq.ZArith.ZArith.
Require Import Coq.micromega.Lia.

Local Open Scope Z_scope.

Definition problem_31_spec_z (n output : Z) : Prop :=
  if Z.eq_dec output 1 then
    1 < n /\ forall d, 2 <= d /\ d * d <= n -> Z.rem n d <> 0
  else if Z.eq_dec output 0 then
    n < 2 \/ exists d, 2 <= d /\ d * d <= n /\ Z.rem n d = 0
  else False.

Lemma prime_by_trial_division :
  forall n i,
    0 <= n ->
    2 <= n ->
    2 <= i ->
    (i - 1) * (i - 1) <= n ->
    i * i > n ->
    (forall k, 2 <= k < i -> Z.rem n k <> 0) ->
    problem_31_spec_z n 1.
Proof.
  intros n i Hn Hn2 Hi Hlower Hexit Hnodiv.
  unfold problem_31_spec_z.
  destruct (Z.eq_dec 1 1) as [_ | Hcontra].
  2: contradiction.
  split.
  - lia.
  - intros d [Hd2 Hdsq].
    assert (d < i) by nia.
    now apply Hnodiv.
Qed.

Lemma composite_by_divisor :
  forall n i,
    0 <= n ->
    2 <= i ->
    i * i <= n ->
    Z.rem n i = 0 ->
    problem_31_spec_z n 0.
Proof.
  intros n i Hn Hi Hisq Hmod.
  unfold problem_31_spec_z.
  destruct (Z.eq_dec 0 1) as [Hcontra | _].
  1: lia.
  destruct (Z.eq_dec 0 0) as [_ | Hcontra].
  2: contradiction.
  right.
  exists i.
  repeat split; try lia.
Qed.

Lemma not_prime_lt_2 :
  forall n,
    0 <= n ->
    n < 2 ->
    problem_31_spec_z n 0.
Proof.
  intros n Hn Hlt.
  unfold problem_31_spec_z.
  destruct (Z.eq_dec 0 1) as [Hcontra | _].
  1: lia.
  destruct (Z.eq_dec 0 0) as [_ | Hcontra].
  2: contradiction.
  now left.
Qed.
