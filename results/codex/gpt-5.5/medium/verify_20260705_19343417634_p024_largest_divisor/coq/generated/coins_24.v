Require Import Coq.ZArith.ZArith.
Require Import p024_largest_divisor.

Local Open Scope Z_scope.

Definition problem_24_pre_z (input : Z) : Prop :=
  problem_24_pre (Z.to_nat input).

Definition problem_24_spec_z (input output : Z) : Prop :=
  problem_24_spec (Z.to_nat input) (Z.to_nat output).

Require Import Coq.micromega.Lia.

Lemma z_rem_mod_nonneg_pos :
  forall a b,
    0 <= a ->
    0 < b ->
    Z.rem a b = a mod b.
Proof.
  intros a b Ha Hb.
  destruct (Z.eq_dec a 0) as [-> | Ha0].
  - rewrite Z.rem_0_l by lia.
    rewrite Z.mod_0_l by lia.
    reflexivity.
  - rewrite Z.rem_mod by lia.
    rewrite Z.abs_eq by lia.
    rewrite Z.abs_eq by lia.
    rewrite Z.sgn_pos by lia.
    lia.
Qed.

Lemma problem_24_spec_z_one_after_search :
  forall n i,
    i * i > n ->
    2 <= i ->
    (forall k : Z, 2 <= k < i -> Z.rem n k <> 0) ->
    2 <= n ->
    problem_24_spec_z n 1.
Proof.
  intros n i Hsquare Hi Hno Hn.
  unfold problem_24_spec_z, problem_24_spec.
  change (Z.to_nat 1) with 1%nat.
  rewrite Nat.mod_1_r.
  split; [reflexivity|].
  split.
  - change 1%nat with (Z.to_nat 1).
    apply Z2Nat.inj_lt; lia.
  - intros d [Hd_pos Hd_lt] Hd_mod.
    destruct d as [|d']; [lia|].
    destruct d' as [|d'']; [lia|].
    exfalso.
    set (dz := Z.of_nat (S (S d''))).
    assert (Hdz_ge2 : 2 <= dz) by (subst dz; lia).
    assert (Hdz_lt_n : dz < n).
    { subst dz.
      rewrite <- (Z2Nat.id n) by lia.
      apply Nat2Z.inj_lt; exact Hd_lt.
    }
    assert (Hdz_mod : n mod dz = 0).
    { subst dz.
      assert (Hlift :
                Z.of_nat (Z.to_nat n mod S (S d'')) = Z.of_nat 0%nat).
      { rewrite Hd_mod; reflexivity. }
      rewrite Nat2Z.inj_mod in Hlift by lia.
      rewrite Z2Nat.id in Hlift by lia.
      exact Hlift.
    }
    destruct (Z_lt_ge_dec dz i) as [Hdz_lt_i | Hdz_ge_i].
    + assert (Hdz_rem : Z.rem n dz = 0).
      { rewrite z_rem_mod_nonneg_pos by lia; exact Hdz_mod. }
      apply (Hno dz ltac:(lia)); exact Hdz_rem.
    + set (q := n / dz).
      assert (Hn_eq : n = q * dz).
      { subst q.
        pose proof (Z.div_mod n dz) as Hdm.
        lia.
      }
      assert (Hq_ge2 : 2 <= q).
      { assert (0 < q) by nia.
        destruct (Z.eq_dec q 1) as [-> | Hneq]; [lia|lia].
      }
      assert (Hq_lt_i : q < i).
      { destruct (Z_lt_ge_dec q i) as [Hlt | Hge]; [exact Hlt|].
        assert (i * i <= q * dz).
        { apply Z.mul_le_mono_nonneg; lia. }
        lia.
      }
      assert (Hq_mod : n mod q = 0).
      { rewrite Hn_eq.
        rewrite Z.mul_comm.
        apply Z.mod_mul; lia.
      }
      assert (Hq_rem : Z.rem n q = 0).
      { rewrite z_rem_mod_nonneg_pos by lia; exact Hq_mod. }
      apply (Hno q ltac:(lia)); exact Hq_rem.
Qed.

Lemma problem_24_spec_z_quotient_after_factor :
  forall n i,
    Z.rem n i = 0 ->
    i * i <= n ->
    2 <= i ->
    (forall k : Z, 2 <= k < i -> Z.rem n k <> 0) ->
    2 <= n ->
    problem_24_spec_z n (n ÷ i).
Proof.
  intros n i Hmod_i Hsquare Hi Hno Hn.
  assert (Hi_pos : 0 < i) by lia.
  rewrite z_rem_mod_nonneg_pos in Hmod_i by lia.
  assert (Hn_eq : n = (n / i) * i).
  { pose proof (Z.div_mod n i) as Hdm.
    lia.
  }
  assert (Hq_pos : 0 < n / i) by nia.
  rewrite Z.quot_div_nonneg by lia.
  unfold problem_24_spec_z, problem_24_spec.
  split.
  - apply Nat2Z.inj.
    rewrite Nat2Z.inj_mod by lia.
    rewrite Z2Nat.id by lia.
    rewrite Z2Nat.id by lia.
    rewrite Hn_eq at 1.
    replace ((n / i * i) mod (n / i)) with 0
      by (rewrite Z.mul_comm; symmetry; apply Z.mod_mul; lia).
    reflexivity.
  - split.
    + apply Z2Nat.inj_lt; try lia.
      apply Z.div_lt; lia.
    + intros d [Hd_pos Hd_lt] Hd_mod.
      apply Nat2Z.inj_le.
      rewrite Z2Nat.id by lia.
      set (dz := Z.of_nat d).
      assert (Hdz_pos : 0 < dz) by (subst dz; lia).
      assert (Hdz_lt_n : dz < n).
      { subst dz.
        rewrite <- (Z2Nat.id n) by lia.
        apply Nat2Z.inj_lt; exact Hd_lt.
      }
      assert (Hdz_mod : n mod dz = 0).
      { subst dz.
        assert (Hlift : Z.of_nat (Z.to_nat n mod d) = Z.of_nat 0%nat).
        { rewrite Hd_mod; reflexivity. }
        rewrite Nat2Z.inj_mod in Hlift by lia.
        rewrite Z2Nat.id in Hlift by lia.
        exact Hlift.
      }
      destruct (Z_lt_ge_dec dz i) as [Hdz_lt_i | Hdz_ge_i].
      * destruct (Z_lt_ge_dec dz 2) as [Hsmall | Hbig].
        -- lia.
        -- exfalso.
           assert (Hdz_rem : Z.rem n dz = 0).
           { rewrite z_rem_mod_nonneg_pos by lia; exact Hdz_mod. }
           apply (Hno dz ltac:(lia)); exact Hdz_rem.
      * destruct (Z_le_gt_dec dz (n / i)) as [Hle | Hgt]; [exact Hle|].
        set (q := n / dz).
        assert (Hn_eq_d : n = q * dz).
        { subst q.
          pose proof (Z.div_mod n dz) as Hdm.
          lia.
        }
        assert (Hq_pos_d : 0 < q) by nia.
        assert (Hq_lt_i : q < i).
        { subst q.
          apply Z.div_lt_upper_bound; [lia|].
          rewrite Hn_eq at 1.
          apply Z.mul_lt_mono_pos_r; lia.
        }
        destruct (Z_lt_ge_dec q 2) as [Hq_small | Hq_big].
        -- assert (q = 1) by lia.
           lia.
        -- assert (Hq_mod : n mod q = 0).
           { rewrite Hn_eq_d.
             rewrite Z.mul_comm.
             apply Z.mod_mul; lia.
           }
           assert (Hq_rem : Z.rem n q = 0).
           { rewrite z_rem_mod_nonneg_pos by lia; exact Hq_mod. }
           exfalso.
           apply (Hno q ltac:(lia)); exact Hq_rem.
Qed.
