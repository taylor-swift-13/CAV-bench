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
From SimpleC.EE.CAV.verify_20260706_0320463372_p024_largest_divisor Require Import p024_largest_divisor_goal.
From SimpleC.EE.CAV.verify_20260706_0320463372_p024_largest_divisor Require Import p024_largest_divisor_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.CAV.verify_20260706_0320463372_p024_largest_divisor.coins_24.
Local Open Scope sac.

Lemma proof_of_largest_divisor_safety_wit_2_split_goal_1 : largest_divisor_safety_wit_2_split_goal_1.
Proof.
  pre_process_default; entailer!; nia.
Qed.

Lemma proof_of_largest_divisor_safety_wit_2_split_goal_2 : largest_divisor_safety_wit_2_split_goal_2.
Proof.
  pre_process_default; entailer!; nia.
Qed.

Lemma proof_of_largest_divisor_safety_wit_2 : largest_divisor_safety_wit_2.
Proof.
  left.
  pre_process_default; entailer!.
Qed.

Lemma proof_of_largest_divisor_entail_wit_2_split_goal_1 : largest_divisor_entail_wit_2_split_goal_1.
Proof.
  pre_process_default; entailer!.
  - destruct (Z.eq_dec i 2) as [-> | Hneq].
    + exact PreH1.
    + apply (PreH5 2). lia.
  - replace ((i + 1) - 1) with i by lia.
    exact PreH1.
Qed.

Lemma proof_of_largest_divisor_entail_wit_2_split_goal_2 : largest_divisor_entail_wit_2_split_goal_2.
Proof.
  pre_process_default; entailer!.
  assert (i < 46340).
  {
    destruct (Z.eq_dec i 46340) as [-> | Hneq]; [|lia].
    assert (n_pre = 2147395600) by nia.
    subst n_pre.
    exfalso.
    apply PreH1.
    vm_compute.
    reflexivity.
  }
  nia.
Qed.

Lemma proof_of_largest_divisor_entail_wit_2 : largest_divisor_entail_wit_2.
Proof.
  left.
  pre_process_default; entailer!.
  - intros k Hk.
    assert (k < i \/ k = i) by lia.
    destruct H as [Hlt | Heq].
    + apply (PreH5 k). lia.
    + subst k. exact PreH1.
  - assert (i < 46340).
    {
      destruct (Z.eq_dec i 46340) as [-> | Hneq]; [|lia].
      assert (n_pre = 2147395600) by nia.
      subst n_pre.
      exfalso.
      apply PreH1.
      vm_compute.
      reflexivity.
    }
    nia.
Qed.

Lemma proof_of_largest_divisor_return_wit_1_split_goal_1 : largest_divisor_return_wit_1_split_goal_1.
Proof.
  pre_process_default; entailer!.
  apply (no_divisor_before_sqrt_gives_one n_pre i).
  - exact PreH6.
  - exact PreH2.
  - exact PreH1.
  - intros k Hk.
    exact (PreH4 k Hk).
Qed.

Lemma proof_of_largest_divisor_return_wit_1 : largest_divisor_return_wit_1.
Proof.
  left.
  pre_process_default; entailer!.
  apply (no_divisor_before_sqrt_gives_one n_pre i).
  - exact PreH6.
  - exact PreH2.
  - exact PreH1.
  - intros k Hk.
    exact (PreH4 k Hk).
Qed.

Lemma proof_of_largest_divisor_return_wit_2_split_goal_1 : largest_divisor_return_wit_2_split_goal_1.
Proof.
  pre_process_default; entailer!.
  apply (least_divisor_yields_largest_proper_divisor n_pre i).
  - exact PreH7.
  - exact PreH3.
  - exact PreH1.
  - intros k Hk.
    exact (PreH5 k Hk).
Qed.

Lemma proof_of_largest_divisor_return_wit_2 : largest_divisor_return_wit_2.
Proof.
  left.
  pre_process_default; entailer!.
  apply (least_divisor_yields_largest_proper_divisor n_pre i).
  - exact PreH7.
  - exact PreH3.
  - exact PreH1.
  - intros k Hk.
    exact (PreH5 k Hk).
Qed.
