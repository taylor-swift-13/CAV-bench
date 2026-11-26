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
From SimpleC.EE.CAV.verify_20260708_00111123243_p031_is_prime Require Import p031_is_prime_goal.
From SimpleC.EE.CAV.verify_20260708_00111123243_p031_is_prime Require Import p031_is_prime_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p031_is_prime.
Local Open Scope sac.

Lemma proof_of_is_prime_safety_wit_4 : is_prime_safety_wit_4.
Proof.
  pre_process.
Qed.

Lemma proof_of_is_prime_entail_wit_2 : is_prime_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - split_pures; dump_pre_spatial.
    + lia.
    + assert (i < 46340).
      { destruct (Z.eq_dec i 46340) as [Hi | Hi].
        - subst i.
          assert (n_pre = 2147395600) by nia.
          subst n_pre.
          assert (2147395600 mod 46340 <> 0) as Hmod.
          { apply PreH1. }
          vm_compute in Hmod. contradiction.
        - lia. }
      lia.
    + nia.
    + intros k Hk.
      destruct Hk as [Hklo Hkhi].
      assert (k < i \/ k = i) as [Hlt | Heq] by lia.
      * apply PreH6. lia.
      * subst k. exact PreH1.
    + lia.
    + lia.
    + lia.
Qed.

Lemma proof_of_is_prime_return_wit_1 : is_prime_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold problem_31_spec_z.
    split.
    + intros _.
      unfold IsPrime.
      split.
      * lia.
      * intros d Hmod.
        destruct (Nat.eq_dec d 0) as [Hd0 | Hd0].
        { subst d. simpl in Hmod. lia. }
        destruct (Nat.eq_dec d 1) as [Hd1 | Hd1].
        { left. exact Hd1. }
        destruct (Nat.eq_dec d (Z.to_nat n_pre)) as [Hdn | Hdn].
        { right. exact Hdn. }
        exfalso.
        apply Nat.Div0.mod_divides in Hmod.
        destruct Hmod as [q HN].
        assert (HzN : n_pre = Z.of_nat d * Z.of_nat q).
        { rewrite <- (Z2Nat.id n_pre) by lia.
          rewrite HN.
          rewrite Nat2Z.inj_mul.
          ring. }
        assert (Hd_ge2 : 2 <= Z.of_nat d) by lia.
        assert (Hq_ne0 : q <> 0%nat).
        { intro Hq0. subst q. rewrite Nat.mul_0_r in HN. lia. }
        assert (Hq_ne1 : q <> 1%nat).
        { intro Hq1. subst q. rewrite Nat.mul_1_r in HN. lia. }
        assert (Hq_ge2 : 2 <= Z.of_nat q) by lia.
        destruct (Z_lt_ge_dec (Z.of_nat d) i) as [Hd_lt_i | Hd_ge_i].
        { assert (Hdiv_d : Z.rem n_pre (Z.of_nat d) = 0).
          { rewrite HzN.
            replace (Z.of_nat d * Z.of_nat q) with (Z.of_nat q * Z.of_nat d) by ring.
            apply Z.rem_mul.
            lia. }
          exact (PreH5 (Z.of_nat d) (conj Hd_ge2 Hd_lt_i) Hdiv_d). }
        { assert (Hq_lt_i : Z.of_nat q < i) by nia.
          assert (Hdiv_q : Z.rem n_pre (Z.of_nat q) = 0).
          { rewrite HzN.
            apply Z.rem_mul.
            lia. }
          exact (PreH5 (Z.of_nat q) (conj Hq_ge2 Hq_lt_i) Hdiv_q). }
    + intros _. lia.
Qed.

Lemma proof_of_is_prime_return_wit_2 : is_prime_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold problem_31_spec_z.
    split.
    + contradiction.
    + intros Hprime.
      unfold IsPrime in Hprime.
      destruct Hprime as [_ Hdiv].
      assert (Hmod_nat : (Z.to_nat n_pre mod Z.to_nat i = 0)%nat).
      { apply Nat2Z.inj.
        rewrite Nat2Z.inj_mod.
        rewrite !Z2Nat.id by lia.
        rewrite <- Z.rem_mod_nonneg by lia.
        exact PreH1. }
      specialize (Hdiv (Z.to_nat i) Hmod_nat).
      destruct Hdiv as [Hi_one | Hi_n].
      * assert (Z.of_nat (Z.to_nat i) = 1) by (rewrite Hi_one; reflexivity).
        rewrite Z2Nat.id in H by lia.
        lia.
      * assert (Z.of_nat (Z.to_nat i) = Z.of_nat (Z.to_nat n_pre))
          by (rewrite Hi_n; reflexivity).
        rewrite !Z2Nat.id in H by lia.
        nia.
Qed.

Lemma proof_of_is_prime_return_wit_3 : is_prime_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold problem_31_spec_z.
    split.
    + contradiction.
    + intros Hprime.
      unfold IsPrime in Hprime.
      assert (Z.to_nat n_pre < 2)%nat by lia.
      lia.
Qed.
