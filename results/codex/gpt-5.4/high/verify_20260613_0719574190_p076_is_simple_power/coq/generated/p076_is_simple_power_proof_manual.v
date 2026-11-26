Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260613_0719574190_p076_is_simple_power Require Import p076_is_simple_power_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p076_is_simple_power.
Local Open Scope sac.

Lemma proof_of_p076_is_simple_power_safety_wit_5 : p076_is_simple_power_safety_wit_5.
Proof.
  intros n_pre x_pre p count.
  split_pures.
  - Intros_p Hpneq.
    Intros_p Hple.
    Intros_p Hxlo.
    Intros_p Hxhi.
    Intros_p Hnlo.
    Intros_p Hnhi.
    Intros_p Hxmul.
    Intros_p Hcountlo.
    Intros_p Hcounthi.
    Intros_p Hinv.
    dump_pre_spatial.
    destruct Hinv as [Hcount_nonneg [Hp _]].
    assert (Hp_nonneg : 0 <= p).
    { rewrite Hp. apply Z.pow_nonneg. lia. }
    nia.
  - Intros_p Hpneq.
    Intros_p Hple.
    Intros_p Hxlo.
    Intros_p Hxhi.
    Intros_p Hnlo.
    Intros_p Hnhi.
    Intros_p Hxmul.
    Intros_p Hcountlo.
    Intros_p Hcounthi.
    Intros_p Hinv.
    dump_pre_spatial.
    destruct Hinv as [Hcount_nonneg [Hp _]].
    rewrite Hp.
    assert (0 <= n_pre ^ count) by (apply Z.pow_nonneg; lia).
    nia.
Qed.

Lemma proof_of_p076_is_simple_power_entail_wit_1 : p076_is_simple_power_entail_wit_1.
Proof.
  intros n_pre x_pre.
  Intros_p Hxlo.
  Intros_p Hxhi.
  Intros_p Hnlo.
  Intros_p Hnhi.
  Intros_p Hxmul.
  split_pure_spatial.
  1: cancel.
  split_pures.
  1: entailer!.
  1: entailer!.
  1: entailer!.
  1: entailer!.
  1: entailer!.
  1: entailer!.
  1: entailer!.
  unfold sp_inv.
  split; [lia |].
  split.
  + rewrite Z.pow_0_r. lia.
  + intros k Hk.
    lia.
Qed.

Lemma proof_of_p076_is_simple_power_entail_wit_4 : p076_is_simple_power_entail_wit_4.
Proof.
  intros n_pre x_pre p count.
  Intros_p Hpneq.
  Intros_p Hple.
  Intros_p Hxlo.
  Intros_p Hxhi.
  Intros_p Hnlo.
  Intros_p Hnhi.
  Intros_p Hxmul.
  Intros_p Hcountlo.
  Intros_p Hcounthi.
  Intros_p Hinv.
  split_pure_spatial.
  1: cancel.
  split_pures.
  1: entailer!.
  1: entailer!.
  1: entailer!.
  1: entailer!.
  1: entailer!.
  1: entailer!.
  1: entailer!.
  destruct Hinv as [Hcount_nonneg [Hp Hnot]].
  unfold sp_inv.
  split; [lia |].
  split.
  + rewrite Hp.
    rewrite Z.pow_add_r by lia.
    rewrite Z.pow_1_r.
    ring.
  + intros k Hk.
    destruct (Z_lt_ge_dec k count) as [Hlt | Hge].
    * apply Hnot. lia.
    * assert (k = count) by lia.
      subst k.
      rewrite <- Hp.
      exact Hpneq.
Qed.

Lemma proof_of_p076_is_simple_power_return_wit_1 : p076_is_simple_power_return_wit_1.
Proof.
  intros n_pre x_pre count p.
  Intros_p Hxlo.
  Intros_p Hxhi.
  Intros_p Hnlo.
  Intros_p Hnhi.
  Intros_p Hxmul.
  Intros_p Hcountlo.
  Intros_p Hcounthi.
  Intros_p Hinv.
  Intros_p Hcount100.
  split_pure_spatial.
  - cancel.
  - 
    dump_pre_spatial.
    unfold is_simple_power_spec.
    split.
    + intros Hfalse.
      contradiction.
    + intros [k Hk].
      destruct Hinv as [Hcount_nonneg [Hp Hnot]].
      assert (Hcount_eq : count = 100) by lia.
      assert (Hk_nonneg : 0 <= Z.of_nat k) by lia.
      destruct (Z.eq_dec n_pre 1) as [-> | Hnneq1].
      * assert (Hxeq1 : x_pre = 1).
        { rewrite Hk.
          rewrite Z.pow_1_l by lia.
          reflexivity.
        }
        assert (Hnot0 : 1 ^ 0 <> x_pre).
        { apply Hnot. lia. }
        simpl in Hnot0.
        rewrite Hxeq1 in Hnot0.
        contradiction.
      * assert (Hn_gt1 : 1 < n_pre) by lia.
        destruct (Z_lt_ge_dec (Z.of_nat k) count) as [Hlt | Hge].
        -- assert (Hneqk : n_pre ^ Z.of_nat k <> x_pre).
           { apply Hnot. lia. }
           rewrite Hk in Hneqk.
           contradiction.
        -- assert (Hpow_lower : 2 ^ 101 <= n_pre ^ (Z.of_nat k + 1)).
           { apply Z.pow_le_mono; lia. }
           assert (Hxmul_eq : x_pre * n_pre = n_pre ^ (Z.of_nat k + 1)).
           { rewrite Hk.
             rewrite Z.pow_add_r by lia.
             rewrite Z.pow_1_r.
             ring.
           }
           rewrite <- Hxmul_eq in Hpow_lower.
           change (2 ^ 101) with 2535301200456458802993406410752 in Hpow_lower.
           lia.
Qed.

Lemma proof_of_p076_is_simple_power_return_wit_2 : p076_is_simple_power_return_wit_2.
Proof.
  intros n_pre x_pre count p.
  Intros_p Hxlo.
  Intros_p Hxhi.
  Intros_p Hnlo.
  Intros_p Hnhi.
  Intros_p Hxmul.
  Intros_p Hcountlo.
  Intros_p Hcounthi.
  Intros_p Hinv.
  Intros_p Hxltp.
  split_pure_spatial.
  - cancel.
  - 
    dump_pre_spatial.
    unfold is_simple_power_spec.
    split.
    + intros Hfalse.
      contradiction.
    + intros [k Hk].
      destruct Hinv as [Hcount_nonneg [Hp Hnot]].
      destruct (Z_lt_ge_dec (Z.of_nat k) count) as [Hlt | Hge].
      * assert (Hneqk : n_pre ^ Z.of_nat k <> x_pre).
        { apply Hnot. lia. }
        rewrite Hk in Hneqk.
        contradiction.
      * assert (Hpow_mono : n_pre ^ count <= n_pre ^ Z.of_nat k).
        { apply Z.pow_le_mono_r; lia. }
        rewrite <- Hp in Hpow_mono.
        rewrite <- Hk in Hpow_mono.
        lia.
Qed.

Lemma proof_of_p076_is_simple_power_return_wit_3 : p076_is_simple_power_return_wit_3.
Proof.
  intros n_pre x_pre p count.
  Intros_p Hpeq.
  Intros_p Hinv.
  split_pure_spatial.
  - cancel.
  - 
    dump_pre_spatial.
    unfold is_simple_power_spec.
    split.
    + intros _.
      destruct Hinv as [Hcount_nonneg [Hp _]].
      exists (Z.to_nat count).
      rewrite Z2Nat.id by lia.
      rewrite <- Hp.
      symmetry.
      exact Hpeq.
    + intros _.
      lia.
Qed.
