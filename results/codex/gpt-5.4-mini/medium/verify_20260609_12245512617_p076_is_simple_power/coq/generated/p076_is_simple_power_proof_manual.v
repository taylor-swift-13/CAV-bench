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
From SimpleC.EE.CAV.verify_20260609_12245512617_p076_is_simple_power Require Import p076_is_simple_power_goal.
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
  pre_process.
Qed.

Lemma proof_of_p076_is_simple_power_entail_wit_1 : p076_is_simple_power_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + exact H.
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
    + dump_pre_spatial. exact H3.
Qed.

Lemma proof_of_p076_is_simple_power_entail_wit_2 : p076_is_simple_power_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; try lia.
    + destruct H11 as [Hcount [Hp Hmin]].
      dump_pre_spatial.
      unfold sp_inv.
      split.
      * lia.
      * split.
        -- replace (n_pre ^ count * n_pre) with (n_pre ^ count * n_pre ^ 1)
             by (rewrite Z.pow_1_r; reflexivity).
           rewrite <- Z.pow_add_r by lia.
           rewrite Hp.
           reflexivity.
        -- intros k Hk.
           destruct (Z_lt_ge_dec k count) as [Hlt | Hge].
           ++ apply Hmin; lia.
           ++ assert (k = count) by lia.
              subst k.
              intro Hx.
              apply H1.
              rewrite Hp.
              exact Hx.
Qed.

Lemma proof_of_p076_is_simple_power_return_wit_1 : p076_is_simple_power_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - unfold is_simple_power_spec.
    split.
    + intros Hfalse.
      contradiction.
    + intros [k Hx].
      destruct H11 as [Hcount [Hp Hmin]].
      destruct (Z_lt_ge_dec (Z.of_nat k) count) as [Hlt | Hge].
      * exfalso. apply (Hmin (Z.of_nat k)); lia.
      * destruct (Z.eq_dec (Z.of_nat k) count) as [Heq | Hneq].
        -- subst.
           rewrite Hp in Hx.
           lia.
        -- pose proof (Z.pow_le_mono_r n_pre count (Z.of_nat k) ltac:(lia) Hge) as Hpow.
           rewrite Hp in Hpow.
           rewrite Hx in Hpow.
           lia.
Qed.

Lemma proof_of_p076_is_simple_power_return_wit_2 : p076_is_simple_power_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - unfold is_simple_power_spec.
    split.
    + intros Hfalse.
      contradiction.
    + intros [k Hx].
      destruct H11 as [Hcount [Hp Hmin]].
      assert (count = 100)%Z by lia.
      subst count.
      destruct (Z.eq_dec n_pre 1) as [Hn1 | Hn1].
      * rewrite Hn1 in Hp.
        simpl in Hp.
        subst x_pre.
        destruct k.
        -- simpl in Hx. lia.
        -- simpl in Hx. lia.
      * assert (2 <= n_pre)%Z by lia.
        destruct (Z_lt_ge_dec (Z.of_nat k) 100) as [Hlt | Hge].
        -- exfalso. apply (Hmin (Z.of_nat k)); lia.
        -- assert (2 ^ 100 <= n_pre ^ 100)%Z by (apply Z.pow_le_mono_l; lia).
           assert (n_pre ^ 100 <= n_pre ^ Z.of_nat k)%Z by (apply Z.pow_le_mono_r; lia).
           assert (2 ^ 100 <= x_pre)%Z.
           { rewrite Hx. eapply Z.le_trans; eauto. }
           assert (2 ^ 100 > INT_MAX)%Z by (vm_compute; lia).
           lia.
Qed.

Lemma proof_of_p076_is_simple_power_return_wit_3 : p076_is_simple_power_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - unfold is_simple_power_spec.
    split.
    + intros _.
      exists (Z.to_nat count).
      destruct H11 as [Hcount [Hp Hmin]].
      rewrite Z2Nat.id by lia.
      rewrite <- H.
      exact Hp.
    + intros _.
      contradiction.
Qed.
