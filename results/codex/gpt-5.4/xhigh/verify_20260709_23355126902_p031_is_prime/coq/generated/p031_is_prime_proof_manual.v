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
From SimpleC.EE.CAV.verify_20260709_23355126902_p031_is_prime Require Import p031_is_prime_goal.
From SimpleC.EE.CAV.verify_20260709_23355126902_p031_is_prime Require Import p031_is_prime_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p031_is_prime.
Local Open Scope sac.

Lemma proof_of_is_prime_safety_wit_4_split_goal_1 : is_prime_safety_wit_4_split_goal_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_is_prime_safety_wit_4_split_goal_2 : is_prime_safety_wit_4_split_goal_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_is_prime_safety_wit_4 : is_prime_safety_wit_4.
Proof.
  left.
  pre_process.
Qed.

Lemma proof_of_is_prime_entail_wit_2_split_goal_1 : is_prime_entail_wit_2_split_goal_1.
Proof.
  pre_process.
  apply derivable1s_coq_prop_r.
  split.
  - destruct (Z.eq_dec i 2) as [-> | Hi_ne_2].
    + exact PreH1.
    + assert (2 <= 2 < i) as Htwo by lia.
      exact (PreH6 2 Htwo).
  - replace (i + 1 - 1) with i by lia.
    exact PreH1.
Qed.

Lemma proof_of_is_prime_entail_wit_2_split_goal_2 : is_prime_entail_wit_2_split_goal_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_is_prime_entail_wit_2_split_goal_3 : is_prime_entail_wit_2_split_goal_3.
Proof.
  pre_process.
  apply derivable1s_coq_prop_r.
  destruct (Z.eq_dec i 46340) as [-> | Hi_neq].
  - exfalso.
    assert (n_pre = 2147395600) by nia.
    subst n_pre.
    apply PreH1.
    vm_compute.
    reflexivity.
  - lia.
Qed.

Lemma proof_of_is_prime_entail_wit_2 : is_prime_entail_wit_2.
Proof.
  right.
  pre_process.
  split_pure_spatial.
  - cancel.
  - apply derivable1s_truep_intros.
    + apply derivable1s_truep_intros.
      * apply derivable1s_coq_prop_r.
        split.
        { destruct (Z.eq_dec i 2) as [-> | Hi_ne_2].
          - exact PreH1.
          - assert (2 <= 2 < i) as Htwo by lia.
            exact (PreH6 2 Htwo). }
        { replace (i + 1 - 1) with i by lia.
          exact PreH1. }
      * apply derivable1s_coq_prop_r.
        lia.
    + apply derivable1s_coq_prop_r.
      destruct (Z.eq_dec i 46340) as [-> | Hi_neq].
      * exfalso.
        assert (n_pre = 2147395600) by nia.
        subst n_pre.
        apply PreH1.
        vm_compute.
        reflexivity.
      * lia.
Qed.

Lemma proof_of_is_prime_return_wit_1_split_goal_1 : is_prime_return_wit_1_split_goal_1.
Proof.
  pre_process.
  apply derivable1s_coq_prop_r.
  unfold problem_31_spec_z, IsPrime.
  split.
  - intros Hnz.
    split.
    + assert ((2 <= Z.to_nat n_pre)%nat) as Hn_ge2.
      { change (Z.to_nat 2 <= Z.to_nat n_pre)%nat.
        apply (proj1 (Z2Nat.inj_le 2 n_pre ltac:(lia) ltac:(lia))).
        lia. }
      lia.
    + intros d Hdmod.
      apply Nat.Div0.mod_divides in Hdmod.
      destruct Hdmod as [c Hfact].
      destruct d as [| d'].
      { simpl in Hfact. lia. }
      destruct d' as [| d''].
      { left. reflexivity. }
      destruct c as [| c'].
      { lia. }
      destruct c' as [| c''].
      { right. simpl in Hfact. lia. }
      assert (HfactZ : n_pre = Z.of_nat (S (S d'')) * Z.of_nat (S (S c''))).
      { apply f_equal with (f := Z.of_nat) in Hfact.
        rewrite Nat2Z.inj_mul in Hfact.
        rewrite Z2Nat.id in Hfact by lia.
        exact Hfact. }
      assert (Z.of_nat (S (S d'')) < i \/ Z.of_nat (S (S c'')) < i) as Hsmall.
      { nia. }
      destruct Hsmall as [Hd_lt_i | Hc_lt_i].
      * assert (2 <= Z.of_nat (S (S d''))) as Hd_ge2 by lia.
        pose proof (PreH5 (Z.of_nat (S (S d''))) (conj Hd_ge2 Hd_lt_i)) as Hnodiv_d.
        assert (Z.rem n_pre (Z.of_nat (S (S d''))) = 0) as Hremd.
        { apply (proj2 (Z.rem_divide n_pre (Z.of_nat (S (S d''))) ltac:(lia))).
          exists (Z.of_nat (S (S c''))).
          rewrite Z.mul_comm.
          exact HfactZ. }
        exfalso.
        apply Hnodiv_d.
        exact Hremd.
      * assert (2 <= Z.of_nat (S (S c''))) as Hc_ge2 by lia.
        pose proof (PreH5 (Z.of_nat (S (S c''))) (conj Hc_ge2 Hc_lt_i)) as Hnodiv_c.
        assert (Z.rem n_pre (Z.of_nat (S (S c''))) = 0) as Hremc.
        { apply (proj2 (Z.rem_divide n_pre (Z.of_nat (S (S c''))) ltac:(lia))).
          exists (Z.of_nat (S (S d''))).
          exact HfactZ. }
        exfalso.
        apply Hnodiv_c.
        exact Hremc.
  - intros _. discriminate.
Qed.

Lemma proof_of_is_prime_return_wit_1 : is_prime_return_wit_1.
Proof.
  left.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold problem_31_spec_z, IsPrime.
    split.
    + intros Hnz.
      split.
      * assert ((2 <= Z.to_nat n_pre)%nat) as Hn_ge2.
        { change (Z.to_nat 2 <= Z.to_nat n_pre)%nat.
          apply (proj1 (Z2Nat.inj_le 2 n_pre ltac:(lia) ltac:(lia))).
          lia. }
        lia.
      * intros d Hdmod.
        apply Nat.Div0.mod_divides in Hdmod.
        destruct Hdmod as [c Hfact].
        destruct d as [| d'].
        { simpl in Hfact. lia. }
        destruct d' as [| d''].
        { left. reflexivity. }
        destruct c as [| c'].
        { lia. }
        destruct c' as [| c''].
        { right. simpl in Hfact. lia. }
        assert (HfactZ : n_pre = Z.of_nat (S (S d'')) * Z.of_nat (S (S c''))).
        { apply f_equal with (f := Z.of_nat) in Hfact.
          rewrite Nat2Z.inj_mul in Hfact.
          rewrite Z2Nat.id in Hfact by lia.
          exact Hfact. }
        assert (Z.of_nat (S (S d'')) < i \/ Z.of_nat (S (S c'')) < i) as Hsmall.
        { nia. }
        destruct Hsmall as [Hd_lt_i | Hc_lt_i].
        { assert (2 <= Z.of_nat (S (S d''))) as Hd_ge2 by lia.
          pose proof (PreH5 (Z.of_nat (S (S d''))) (conj Hd_ge2 Hd_lt_i)) as Hnodiv_d.
          assert (Z.rem n_pre (Z.of_nat (S (S d''))) = 0) as Hremd.
          { apply (proj2 (Z.rem_divide n_pre (Z.of_nat (S (S d''))) ltac:(lia))).
            exists (Z.of_nat (S (S c''))).
            rewrite Z.mul_comm.
            exact HfactZ. }
          exfalso.
          apply Hnodiv_d.
          exact Hremd. }
        { assert (2 <= Z.of_nat (S (S c''))) as Hc_ge2 by lia.
          pose proof (PreH5 (Z.of_nat (S (S c''))) (conj Hc_ge2 Hc_lt_i)) as Hnodiv_c.
          assert (Z.rem n_pre (Z.of_nat (S (S c''))) = 0) as Hremc.
          { apply (proj2 (Z.rem_divide n_pre (Z.of_nat (S (S c''))) ltac:(lia))).
            exists (Z.of_nat (S (S d''))).
            exact HfactZ. }
          exfalso.
          apply Hnodiv_c.
          exact Hremc. }
    + intros _. discriminate.
Qed.

Lemma proof_of_is_prime_return_wit_2_split_goal_1 : is_prime_return_wit_2_split_goal_1.
Proof.
  pre_process.
  apply derivable1s_coq_prop_r.
  unfold problem_31_spec_z, IsPrime.
  split; intro H.
  - contradiction.
  - exfalso.
    destruct H as [_ Hprime].
    assert (Hmod_nat : (Z.to_nat n_pre mod Z.to_nat i = 0)%nat).
    { rewrite <- Z2Nat.inj_0.
      rewrite <- Z2Nat.inj_mod by lia.
      rewrite <- (Z.rem_mod_nonneg n_pre i) by lia.
      rewrite PreH1.
      reflexivity. }
    assert (Hi_ge2 : (2 <= Z.to_nat i)%nat).
    { change (Z.to_nat 2 <= Z.to_nat i)%nat.
      apply (proj1 (Z2Nat.inj_le 2 i ltac:(lia) ltac:(lia))).
      lia. }
    assert (Hi_lt_n : (Z.to_nat i < Z.to_nat n_pre)%nat).
    { change (Z.to_nat i < Z.to_nat n_pre)%nat.
      apply (proj1 (Z2Nat.inj_lt i n_pre ltac:(lia) ltac:(lia))).
      nia. }
    specialize (Hprime (Z.to_nat i) Hmod_nat).
    destruct Hprime as [Hone | Heq]; lia.
Qed.

Lemma proof_of_is_prime_return_wit_2 : is_prime_return_wit_2.
Proof.
  left.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold problem_31_spec_z, IsPrime.
    split; intro H.
    + contradiction.
    + exfalso.
      destruct H as [_ Hprime].
      assert (Hmod_nat : (Z.to_nat n_pre mod Z.to_nat i = 0)%nat).
      { rewrite <- Z2Nat.inj_0.
        rewrite <- Z2Nat.inj_mod by lia.
        rewrite <- (Z.rem_mod_nonneg n_pre i) by lia.
        rewrite PreH1.
        reflexivity. }
      assert (Hi_ge2 : (2 <= Z.to_nat i)%nat).
      { change (Z.to_nat 2 <= Z.to_nat i)%nat.
        apply (proj1 (Z2Nat.inj_le 2 i ltac:(lia) ltac:(lia))).
        lia. }
      assert (Hi_lt_n : (Z.to_nat i < Z.to_nat n_pre)%nat).
      { change (Z.to_nat i < Z.to_nat n_pre)%nat.
        apply (proj1 (Z2Nat.inj_lt i n_pre ltac:(lia) ltac:(lia))).
        nia. }
      specialize (Hprime (Z.to_nat i) Hmod_nat).
      destruct Hprime as [Hone | Heq]; lia.
Qed.

Lemma proof_of_is_prime_return_wit_3_split_goal_1 : is_prime_return_wit_3_split_goal_1.
Proof.
  pre_process.
  apply derivable1s_coq_prop_r.
  unfold problem_31_spec_z, IsPrime.
  split; intro H.
  - contradiction.
  - exfalso.
    destruct H as [Hgt _].
    assert (Hlt2 : (Z.to_nat n_pre < 2)%nat).
    { change (Z.to_nat n_pre < Z.to_nat 2)%nat.
      apply (proj1 (Z2Nat.inj_lt n_pre 2 ltac:(lia) ltac:(lia))).
      lia. }
    lia.
Qed.

Lemma proof_of_is_prime_return_wit_3 : is_prime_return_wit_3.
Proof.
  left.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold problem_31_spec_z, IsPrime.
    split; intro H.
    + contradiction.
    + exfalso.
      destruct H as [Hgt _].
      assert (Hlt2 : (Z.to_nat n_pre < 2)%nat).
      { change (Z.to_nat n_pre < Z.to_nat 2)%nat.
        apply (proj1 (Z2Nat.inj_lt n_pre 2 ltac:(lia) ltac:(lia))).
        lia. }
      lia.
Qed.
