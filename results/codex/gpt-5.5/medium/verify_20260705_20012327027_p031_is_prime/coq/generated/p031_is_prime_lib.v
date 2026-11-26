Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Require Import p031_is_prime.

Local Open Scope Z_scope.

Definition problem_31_spec_z (n output : Z) : Prop :=
  (output = 0 \/ output = 1) /\
  problem_31_spec (Z.to_nat n) (if Z.eqb output 0 then false else true).

Lemma problem_31_spec_z_small_not_prime:
  forall n, 0 <= n -> n < 2 -> problem_31_spec_z n 0.
Proof.
  intros n Hn Hlt.
  unfold problem_31_spec_z, problem_31_spec, IsPrime.
  split; [left; reflexivity|].
  simpl.
  split.
  - intros [Hgt _].
    lia.
  - intros Hfalse.
    discriminate Hfalse.
Qed.

Lemma problem_31_spec_z_composite:
  forall n i,
    0 <= n ->
    2 <= n ->
    2 <= i ->
    i * i <= n ->
    n mod i = 0 ->
    problem_31_spec_z n 0.
Proof.
  intros n i Hn _ Hi Hsq Hmod.
  unfold problem_31_spec_z, problem_31_spec, IsPrime.
  split; [left; reflexivity|].
  simpl.
  split.
  - intros [_ Hprime].
    specialize (Hprime (Z.to_nat i)).
    assert (Himod : (Z.to_nat n mod Z.to_nat i)%nat = 0%nat).
    {
      apply Nat2Z.inj.
      rewrite Nat2Z.inj_mod by lia.
      rewrite !Z2Nat.id by lia.
      exact Hmod.
    }
    specialize (Hprime Himod).
    assert (Hineq1 : Z.to_nat i <> 1%nat) by lia.
    assert (Hineqn : Z.to_nat i <> Z.to_nat n).
    {
      intro Heq.
      apply (f_equal Z.of_nat) in Heq.
      rewrite !Z2Nat.id in Heq by lia.
      assert (i * i <= i) by lia.
      nia.
    }
    destruct Hprime as [Hone | Hn']; contradiction.
  - intros Hfalse.
    discriminate Hfalse.
Qed.

Lemma problem_31_spec_z_prime:
  forall n i,
    0 <= n ->
    2 <= n ->
    2 <= i ->
    (i - 1) * (i - 1) <= n ->
    i * i > n ->
    (forall k : Z, 2 <= k /\ k < i -> n mod k <> 0) ->
    problem_31_spec_z n 1.
Proof.
  intros n i Hn Hn2 Hi Hprev Hgt Hnodiv.
  unfold problem_31_spec_z, problem_31_spec, IsPrime.
  split; [right; reflexivity|].
  simpl.
  split.
  - intros _.
    reflexivity.
  - intros _.
    split.
    + lia.
    + intros d Hdiv.
      destruct (Nat.eq_dec d 0) as [Hd0 | Hd0].
      {
        subst d.
        simpl in Hdiv.
        assert (Z.to_nat n = 0%nat) by exact Hdiv.
        apply (f_equal Z.of_nat) in H.
        rewrite Z2Nat.id in H by lia.
        nia.
      }
      destruct (Nat.eq_dec d 1) as [Hd1 | Hd1]; [left; exact Hd1|].
      destruct (Nat.eq_dec d (Z.to_nat n)) as [Hdn | Hdn]; [right; exact Hdn|].
      exfalso.
      pose (dz := Z.of_nat d).
      assert (Hdz2 : 2 <= dz) by lia.
      assert (Hdzpos : 0 < dz) by lia.
      assert (Hdzdiv : n mod dz = 0).
      {
        unfold dz.
        rewrite <- (Z2Nat.id n) at 1 by lia.
        rewrite <- Nat2Z.inj_mod by lia.
        rewrite Hdiv.
        reflexivity.
      }
      assert (Hfactor : exists q, n = dz * q).
      {
        exists (n / dz).
        pose proof (Z.div_mod n dz ltac:(lia)) as Hdivmod.
        rewrite Hdzdiv, Z.add_0_r in Hdivmod.
        lia.
      }
      destruct Hfactor as [q Hq].
      assert (Hqpos : 0 < q) by nia.
      assert (Hqge2 : 2 <= q).
      {
        destruct (Z_le_gt_dec 2 q); [lia|].
        assert (q = 1) by lia.
        subst q.
        assert (dz = n) by nia.
        exfalso.
        apply Hdn.
        apply Nat2Z.inj.
        unfold dz in H.
        rewrite Z2Nat.id by lia.
        exact H.
      }
      assert (Hsmall : dz < i \/ q < i).
      {
        destruct (Z_lt_ge_dec dz i) as [Hlt | Hge]; [left; exact Hlt|].
        destruct (Z_lt_ge_dec q i) as [Hlt | Hgeq]; [right; exact Hlt|].
        assert (i * i <= dz * q) by nia.
        nia.
      }
      destruct Hsmall as [Hsmall | Hsmall].
      * apply (Hnodiv dz); [lia| exact Hdzdiv].
      * assert (Hqdiv : n mod q = 0).
        {
          subst n.
          apply Z_mod_mult.
        }
        apply (Hnodiv q); [lia| exact Hqdiv].
Qed.
