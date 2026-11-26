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
From SimpleC.EE.CAV.verify_20260705_1854498209_p031_is_prime Require Import p031_is_prime_goal.
From SimpleC.EE.CAV.verify_20260705_1854498209_p031_is_prime Require Import p031_is_prime_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.CAV.verify_20260705_1854498209_p031_is_prime.coins_31.
Local Open Scope sac.

Lemma proof_of_is_prime_safety_wit_4_split_goal_1 : is_prime_safety_wit_4_split_goal_1.
Proof. pre_process. Qed.

Lemma proof_of_is_prime_safety_wit_4_split_goal_2 : is_prime_safety_wit_4_split_goal_2.
Proof. pre_process. Qed.

Lemma proof_of_is_prime_safety_wit_4 : is_prime_safety_wit_4.
Proof. left. pre_process. Qed.

Lemma proof_of_is_prime_entail_wit_2_split_goal_1 : is_prime_entail_wit_2_split_goal_1.
Proof.
  pre_process. entailer!.
  - assert (i = 2 \/ 3 <= i) by lia.
    destruct H as [-> | Hi3].
    + exact PreH1.
    + apply PreH6. lia.
  - replace (i + 1 - 1) with i by lia.
    exact PreH1.
Qed.

Lemma proof_of_is_prime_entail_wit_2_split_goal_2 : is_prime_entail_wit_2_split_goal_2.
Proof. pre_process. Qed.

Lemma proof_of_is_prime_entail_wit_2_split_goal_3 : is_prime_entail_wit_2_split_goal_3.
Proof.
  pre_process. entailer!.
  assert (Hi_lt : i < 46340).
  { destruct (Z.eq_dec i 46340) as [-> | Hneq].
    - assert (n_pre = 2147395600) by nia.
      subst n_pre.
      exfalso. apply PreH1. vm_compute. reflexivity.
    - lia. }
  lia.
Qed.

Lemma proof_of_is_prime_entail_wit_2 : is_prime_entail_wit_2.
Proof.
  left.
  pre_process. entailer!.
  - intros k Hk.
    destruct Hk as [Hklo Hkhi].
    assert (k < i \/ k = i) by lia.
    destruct H as [Hlt | Heq].
    + apply PreH6. lia.
    + subst k.
      exact PreH1.
  - assert (Hi_lt : i < 46340).
    { destruct (Z.eq_dec i 46340) as [-> | Hneq].
      - assert (n_pre = 2147395600) by nia.
        subst n_pre.
        exfalso. apply PreH1. vm_compute. reflexivity.
      - lia. }
    lia.
Qed.

Lemma proof_of_is_prime_return_wit_1_split_goal_1 : is_prime_return_wit_1_split_goal_1.
Proof.
  pre_process. entailer!.
  unfold problem_31_spec_z.
  split.
  - lia.
  - split.
    + right; reflexivity.
    + split.
      * intros _. reflexivity.
      * intros _.
        eapply prime_by_trial_division; eauto.
        lia.
Qed.

Lemma proof_of_is_prime_return_wit_1 : is_prime_return_wit_1.
Proof.
  left.
  pre_process. entailer!.
  unfold problem_31_spec_z.
  split.
  - lia.
  - split.
    + right; reflexivity.
    + split.
      * intros _. reflexivity.
      * intros _.
        eapply prime_by_trial_division; eauto.
        lia.
Qed.

Lemma proof_of_is_prime_return_wit_2_split_goal_1 : is_prime_return_wit_2_split_goal_1.
Proof.
  pre_process. entailer!.
  unfold problem_31_spec_z.
  split.
  - lia.
  - split.
    + left; reflexivity.
    + split.
      * intros Hprime.
        assert (i < n_pre) by nia.
        eapply composite_by_divisor in Hprime; eauto.
        lia.
      * intros Hfalse. discriminate Hfalse.
Qed.

Lemma proof_of_is_prime_return_wit_2 : is_prime_return_wit_2.
Proof.
  left.
  pre_process. entailer!.
  unfold problem_31_spec_z.
  split.
  - lia.
  - split.
    + left; reflexivity.
    + split.
      * intros Hprime.
        assert (i < n_pre) by nia.
        eapply composite_by_divisor in Hprime; eauto.
        lia.
      * intros Hfalse. discriminate Hfalse.
Qed.

Lemma proof_of_is_prime_return_wit_3_split_goal_1 : is_prime_return_wit_3_split_goal_1.
Proof.
  pre_process. entailer!.
  unfold problem_31_spec_z.
  split.
  - lia.
  - split.
    + left; reflexivity.
    + split.
      * intros Hprime.
        eapply not_prime_lt_2 in Hprime; eauto.
        lia.
      * intros Hfalse. discriminate Hfalse.
Qed.

Lemma proof_of_is_prime_return_wit_3 : is_prime_return_wit_3.
Proof.
  left.
  pre_process. entailer!.
  unfold problem_31_spec_z.
  split.
  - lia.
  - split.
    + left; reflexivity.
    + split.
      * intros Hprime.
        eapply not_prime_lt_2 in Hprime; eauto.
        lia.
      * intros Hfalse. discriminate Hfalse.
Qed.
