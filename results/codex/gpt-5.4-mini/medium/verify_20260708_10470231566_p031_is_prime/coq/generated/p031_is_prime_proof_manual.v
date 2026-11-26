Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
Require Import Lia.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260708_10470231566_p031_is_prime Require Import p031_is_prime_goal.
From SimpleC.EE.CAV.verify_20260708_10470231566_p031_is_prime Require Import p031_is_prime_proof_auto.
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
  pre_process.
Qed.

Lemma proof_of_is_prime_entail_wit_2_split_goal_1 : is_prime_entail_wit_2_split_goal_1.
Proof.
  pre_process.
  split.
  - destruct (Z.eq_dec i 2) as [-> | Hi].
    + exact PreH1.
    + apply PreH6. split; lia.
  - replace ((i + 1) - 1) with i by lia.
    exact PreH1.
Qed.

Lemma proof_of_is_prime_entail_wit_2_split_goal_2 : is_prime_entail_wit_2_split_goal_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_is_prime_entail_wit_2_split_goal_3 : is_prime_entail_wit_2_split_goal_3.
Proof.
  pre_process.
  dump_pre_spatial.
  assert (Hi : i <> 46340).
  {
    intro Hc.
    subst i.
    assert (n_pre = 2147395600) by lia.
    subst n_pre.
    vm_compute in PreH1.
    exact (PreH1 eq_refl).
  }
  lia.
Qed.

Lemma proof_of_is_prime_entail_wit_2 : is_prime_entail_wit_2.
Proof.
  pre_process.
  assert (Hi : i <> 46340).
  {
    intro Hc.
    subst i.
    assert (n_pre = 2147395600) by lia.
    subst n_pre.
    vm_compute in PreH1.
    exact (PreH1 eq_refl).
  }
  assert (HiLt : i < 46340).
  {
    destruct (Z.eq_dec i 46340) as [HiEq | HiEq].
    - subst i.
      exfalso.
      assert (n_pre = 2147395600) by lia.
      subst n_pre.
      vm_compute in PreH1.
      exact (PreH1 eq_refl).
    - lia.
  }
  split_pure_spatial.
  - exact (fun _ h => h).
  - split_pures.
    + lia.
    + lia.
    + nia.
    + intros k [Hk1 Hk2].
      destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
      * apply PreH6. split; lia.
      * assert (k = i) by lia. subst k. exact PreH1.
    + lia.
    + lia.
    + lia.
Qed.

Lemma proof_of_is_prime_return_wit_1_split_goal_1 : is_prime_return_wit_1_split_goal_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_is_prime_return_wit_1 : is_prime_return_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_is_prime_return_wit_2_split_goal_1 : is_prime_return_wit_2_split_goal_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_is_prime_return_wit_2 : is_prime_return_wit_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_is_prime_return_wit_3_split_goal_1 : is_prime_return_wit_3_split_goal_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_is_prime_return_wit_3 : is_prime_return_wit_3.
Proof.
  pre_process.
Qed.
