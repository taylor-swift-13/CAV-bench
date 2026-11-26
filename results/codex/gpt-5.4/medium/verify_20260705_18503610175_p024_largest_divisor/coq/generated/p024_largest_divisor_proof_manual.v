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
From SimpleC.EE.CAV.verify_20260705_18503610175_p024_largest_divisor Require Import p024_largest_divisor_goal.
From SimpleC.EE.CAV.verify_20260705_18503610175_p024_largest_divisor Require Import p024_largest_divisor_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.CAV.verify_20260705_18503610175_p024_largest_divisor.p024_largest_divisor_lib.
Local Open Scope sac.

Lemma proof_of_largest_divisor_safety_wit_2_split_goal_1 : largest_divisor_safety_wit_2_split_goal_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_largest_divisor_safety_wit_2_split_goal_2 : largest_divisor_safety_wit_2_split_goal_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_largest_divisor_safety_wit_2 : largest_divisor_safety_wit_2.
Proof.
  left.
  pre_process.
Qed.

Lemma proof_of_largest_divisor_entail_wit_2_split_goal_1 : largest_divisor_entail_wit_2_split_goal_1.
Proof.
  pre_process.
  split.
  - destruct (Z.eq_dec i 2) as [-> | Hneq].
    + exact PreH1.
    + apply (PreH5 2). lia.
  - replace (i + 1 - 1) with i by lia.
    exact PreH1.
Qed.

Lemma proof_of_largest_divisor_entail_wit_2_split_goal_2 : largest_divisor_entail_wit_2_split_goal_2.
Proof.
  pre_process.
  entailer!.
  destruct (Z.eq_dec i 46340) as [-> | Hneq].
  - assert (n_pre = 2147395600) by lia.
    subst n_pre.
    exfalso.
    pose proof (PreH5 2) as Hodd.
    assert ((2 <= 2 /\ 2 < 46340)%Z) by lia.
    specialize (Hodd H).
    vm_compute in Hodd.
    exact (Hodd eq_refl).
  - assert (i < 46340) by nia.
    lia.
Qed.

Lemma proof_of_largest_divisor_entail_wit_2 : largest_divisor_entail_wit_2.
Proof.
  left.
  pre_process.
  entailer!.
  - intros k [Hk2 Hklt].
    destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
    + apply (PreH5 k). lia.
    + assert (k = i) by lia.
      subst k.
      exact PreH1.
  - assert (Hi_lt : i < 46340).
    { destruct (Z.eq_dec i 46340) as [-> | Hneq].
      - assert (n_pre = 2147395600) by nia.
        subst n_pre.
        exfalso.
        pose proof (PreH5 2) as Hodd.
        assert ((2 <= 2 /\ 2 < 46340)%Z) by lia.
        specialize (Hodd H).
        vm_compute in Hodd.
        exact (Hodd eq_refl).
      - lia. }
    lia.
Qed.

Lemma proof_of_largest_divisor_return_wit_1_split_goal_1 : largest_divisor_return_wit_1_split_goal_1.
Proof.
  pre_process.
  entailer!.
  eapply no_small_divisor_implies_spec_1.
  - exact PreH1.
  - exact PreH2.
  - exact PreH4.
  - exact PreH6.
Qed.

Lemma proof_of_largest_divisor_return_wit_1 : largest_divisor_return_wit_1.
Proof.
  left.
  pre_process.
  entailer!.
  eapply no_small_divisor_implies_spec_1.
  - exact PreH1.
  - exact PreH2.
  - exact PreH4.
  - exact PreH6.
Qed.

Lemma proof_of_largest_divisor_return_wit_2_split_goal_1 : largest_divisor_return_wit_2_split_goal_1.
Proof.
  pre_process.
  entailer!.
  eapply smallest_factor_implies_largest_divisor_spec.
  - exact PreH1.
  - exact PreH2.
  - exact PreH3.
  - exact PreH5.
  - exact PreH7.
Qed.

Lemma proof_of_largest_divisor_return_wit_2 : largest_divisor_return_wit_2.
Proof.
  left.
  pre_process.
  entailer!.
  eapply smallest_factor_implies_largest_divisor_spec.
  - exact PreH1.
  - exact PreH2.
  - exact PreH3.
  - exact PreH5.
  - exact PreH7.
Qed.
