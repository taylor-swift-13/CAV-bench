Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260615_17004928406_p076_is_simple_power Require Import p076_is_simple_power_goal.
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
  unfold sp_inv.
  entailer!.
Qed.

Lemma proof_of_p076_is_simple_power_entail_wit_2 : p076_is_simple_power_entail_wit_2.
Proof.
  pre_process.
  unfold sp_inv in H11 |- *.
  destruct H11 as [Hcount [Hp Hnone]].
  assert (Hinv' : 0 <= count + 1 /\
                  p * n_pre = n_pre ^ (count + 1) /\
                  (forall k : Z, 0 <= k < count + 1 -> n_pre ^ k <> x_pre)).
  {
    split.
    - lia.
    - split.
      + rewrite Hp.
        rewrite Z.pow_add_r by lia.
        rewrite Z.pow_1_r.
        lia.
      + intros k Hk.
        assert (k < count \/ k = count) by lia.
        destruct H11 as [Hlt | Heq].
        * eapply Hnone; lia.
        * subst k.
          rewrite <- Hp.
          exact H.
  }
  entailer!.
Qed.

Lemma proof_of_p076_is_simple_power_return_wit_1 : p076_is_simple_power_return_wit_1.
Proof.
  pre_process.
  unfold is_simple_power_spec, sp_inv in *.
  entailer!.
  split.
  - intros Hnz.
    exfalso; lia.
  - intros [k Hk].
    destruct H9 as [_ [Hp Hnone]].
    assert (Hsplit : 0 <= Z.of_nat k < count \/ count <= Z.of_nat k) by lia.
    destruct Hsplit as [Hlt | Hge].
    + specialize (Hnone (Z.of_nat k) Hlt).
      rewrite <- Hk in Hnone.
      contradiction.
    + assert (Hncase : n_pre = 1 \/ 2 <= n_pre) by lia.
      destruct Hncase as [Hn1 | Hn2].
      * rewrite Hn1 in Hp.
        rewrite Z.pow_1_l in Hp by lia.
        lia.
      * assert (Hpow_le : p <= n_pre ^ Z.of_nat k).
        { rewrite Hp.
          apply Z.pow_le_mono_r; lia. }
        rewrite <- Hk in Hpow_le.
        lia.
Qed.

Lemma proof_of_p076_is_simple_power_return_wit_2 : p076_is_simple_power_return_wit_2.
Proof.
  pre_process.
  unfold is_simple_power_spec, sp_inv in *.
  entailer!.
  split.
  - intros Hnz.
    exfalso; lia.
  - intros [k Hk].
    assert (Hcount100 : count = 100) by lia.
    subst count.
    destruct H10 as [_ [Hp Hnone]].
    assert (Hncase : n_pre = 1 \/ 2 <= n_pre) by lia.
    destruct Hncase as [Hn1 | Hn2].
    + assert (x_pre <> 1).
      { specialize (Hnone 0 ltac:(lia)).
        rewrite Z.pow_0_r in Hnone by lia.
        lia. }
      rewrite Hn1 in Hk.
      rewrite Z.pow_1_l in Hk by lia.
      lia.
    + assert (Hpow_np : n_pre ^ 100 <= p).
      { rewrite Hp.
        apply Z.pow_le_mono_r; lia. }
      assert (Hpow_2n : 2 ^ 100 <= n_pre ^ 100).
      { apply Z.pow_le_mono_l; lia. }
      assert (Hpow_big : 2 ^ 100 > INT_MAX).
      { vm_compute. lia. }
      lia.
Qed.

Lemma proof_of_p076_is_simple_power_return_wit_3 : p076_is_simple_power_return_wit_3.
Proof.
  pre_process.
  unfold is_simple_power_spec, sp_inv in *.
  entailer!.
  split.
  - intros _.
    exists (Z.to_nat count).
    destruct H11 as [_ [Hp _]].
    rewrite <- H.
    rewrite Z2Nat.id by lia.
    exact Hp.
  - intros _.
    lia.
Qed.
