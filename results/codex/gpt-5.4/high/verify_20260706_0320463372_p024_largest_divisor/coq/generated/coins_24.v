Require Import Coq.ZArith.ZArith.
Require Import Coq.micromega.Lia.

Local Open Scope Z_scope.

Definition problem_24_pre_z (input : Z) : Prop :=
  2 <= input.

Definition problem_24_spec_z (input output : Z) : Prop :=
  Z.rem input output = 0 /\
  0 < output /\
  output < input /\
  (forall i : Z, 0 < i < input -> Z.rem input i = 0 -> i <= output).

Lemma least_divisor_yields_largest_proper_divisor :
  forall n i,
    2 <= n ->
    2 <= i ->
    Z.rem n i = 0 ->
    (forall k : Z, 2 <= k < i -> Z.rem n k <> 0) ->
    problem_24_spec_z n (Z.quot n i).
Proof.
  intros n i Hn Hi Hmod Hleast.
  unfold problem_24_spec_z.
  set (q := Z.quot n i).
  assert (Hi0 : i <> 0) by lia.
  assert (Hnq : n = i * q).
  { subst q. apply (proj2 (Z.quot_exact n i Hi0)). exact Hmod. }
  assert (Hqpos : 0 < q).
  {
    assert (0 <= q) by (subst q; apply Z.quot_pos; lia).
    destruct (Z.eq_dec q 0); lia.
  }
  split.
  - rewrite Hnq at 1. apply Z.rem_mul. lia.
  - split.
    { exact Hqpos. }
    split.
    { nia. }
    intros d Hd Hdmod.
    destruct Hd as [Hdpos Hdlt].
    destruct (Z_lt_ge_dec d 2) as [Hdlt2 | Hdge2].
    { lia. }
    destruct (Z_lt_ge_dec d i) as [Hdsmall | Hdlarge].
    { exfalso. apply (Hleast d); [split; lia | exact Hdmod]. }
    set (e := Z.quot n d).
    assert (Hd0 : d <> 0) by lia.
    assert (Hde : n = d * e).
    { subst e. apply (proj2 (Z.quot_exact n d Hd0)). exact Hdmod. }
    assert (Hepos : 0 < e).
    {
      assert (0 <= e) by (subst e; apply Z.quot_pos; lia).
      destruct (Z.eq_dec e 0); lia.
    }
    assert (Hege2 : 2 <= e).
    {
      destruct (Z_lt_ge_dec e 2) as [He2 | He2]; [|lia].
      assert (e = 1) by lia.
      nia.
    }
    assert (Hegel : i <= e).
    {
      destruct (Z_lt_ge_dec e i) as [Helt | Hnlt]; [|lia].
      exfalso.
      apply (Hleast e); [split; lia |].
      rewrite Hde at 1.
      apply Z.rem_mul.
      lia.
    }
    nia.
Qed.

Lemma no_divisor_before_sqrt_gives_one :
  forall n i,
    2 <= n ->
    2 <= i ->
    i * i > n ->
    (forall k : Z, 2 <= k < i -> Z.rem n k <> 0) ->
    problem_24_spec_z n 1.
Proof.
  intros n i Hn Hi Hgt Hleast.
  unfold problem_24_spec_z.
  split.
  - rewrite Z.rem_1_r. lia.
  - split.
    { lia. }
    split.
    { lia. }
    intros d Hd Hdmod.
    destruct Hd as [Hdpos Hdlt].
    destruct (Z_lt_ge_dec d 2) as [Hdlt2 | Hdge2].
    { lia. }
    set (e := Z.quot n d).
    assert (Hd0 : d <> 0) by lia.
    assert (Hde : n = d * e).
    { subst e. apply (proj2 (Z.quot_exact n d Hd0)). exact Hdmod. }
    assert (Hepos : 0 < e).
    {
      assert (0 <= e) by (subst e; apply Z.quot_pos; lia).
      destruct (Z.eq_dec e 0); lia.
    }
    assert (Hege2 : 2 <= e).
    {
      destruct (Z_lt_ge_dec e 2) as [He2 | He2]; [|lia].
      assert (e = 1) by lia.
      nia.
    }
    destruct (Z_lt_ge_dec d i) as [Hdsmall | Hdlarge].
    { exfalso. apply (Hleast d); [split; lia | exact Hdmod]. }
    assert (Helt : e < i) by nia.
    exfalso.
    apply (Hleast e); [split; lia |].
    rewrite Hde at 1.
    apply Z.rem_mul.
    lia.
Qed.
