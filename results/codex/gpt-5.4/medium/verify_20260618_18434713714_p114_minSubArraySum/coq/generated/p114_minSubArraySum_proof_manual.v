Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260618_18434713714_p114_minSubArraySum Require Import p114_minSubArraySum_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p114_minSubArraySum.
Import ListNotations.
Local Open Scope sac.

Lemma proof_of_p114_minSubArraySum_entail_wit_1 : p114_minSubArraySum_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p114_minSubArraySum_entail_wit_3 : p114_minSubArraySum_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    all: dump_pre_spatial; unfold kadane_int64_range, list_int64_range in *; firstorder lia.
Qed.

Lemma proof_of_p114_minSubArraySum_entail_wit_4_1 : p114_minSubArraySum_entail_wit_4_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    subst current.
    unfold min_suffix_prefix.
    assert (Hi_nat : exists k, Z.to_nat i = S k).
    { destruct (Z.to_nat i) eqn:Hi; [apply Z2Nat.inj_0 in Hi; lia|eauto]. }
    destruct Hi_nat as [k Hk].
    rewrite Hk.
    replace (Z.to_nat (i + 1)) with (S (S k)) by lia.
    simpl.
    rewrite Z.ltb_lt by lia.
    reflexivity.
Qed.

Lemma proof_of_p114_minSubArraySum_entail_wit_4_2 : p114_minSubArraySum_entail_wit_4_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    subst current.
    unfold min_suffix_prefix.
    assert (Hi_nat : exists k, Z.to_nat i = S k).
    { destruct (Z.to_nat i) eqn:Hi; [apply Z2Nat.inj_0 in Hi; lia|eauto]. }
    destruct Hi_nat as [k Hk].
    rewrite Hk.
    replace (Z.to_nat (i + 1)) with (S (S k)) by lia.
    simpl.
    rewrite Z.ltb_ge by lia.
    reflexivity.
Qed.

Lemma proof_of_p114_minSubArraySum_entail_wit_5_1 : p114_minSubArraySum_entail_wit_5_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    subst current min.
    unfold min_subarray_prefix.
    assert (Hi_nat : exists k, Z.to_nat i = S k).
    { destruct (Z.to_nat i) eqn:Hi; [apply Z2Nat.inj_0 in Hi; lia|eauto]. }
    destruct Hi_nat as [k Hk].
    rewrite Hk.
    replace (Z.to_nat (i + 1)) with (S (S k)) by lia.
    simpl.
    rewrite Z.ltb_lt by lia.
    reflexivity.
Qed.

Lemma proof_of_p114_minSubArraySum_entail_wit_5_2 : p114_minSubArraySum_entail_wit_5_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    subst current min.
    unfold min_subarray_prefix.
    assert (Hi_nat : exists k, Z.to_nat i = S k).
    { destruct (Z.to_nat i) eqn:Hi; [apply Z2Nat.inj_0 in Hi; lia|eauto]. }
    destruct Hi_nat as [k Hk].
    rewrite Hk.
    replace (Z.to_nat (i + 1)) with (S (S k)) by lia.
    simpl.
    rewrite Z.ltb_ge by lia.
    reflexivity.
Qed.

Lemma proof_of_p114_minSubArraySum_entail_wit_7 : p114_minSubArraySum_entail_wit_7.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    assert (i = nums_size_pre) by lia.
    subst i.
    auto.
Qed.

Lemma proof_of_p114_minSubArraySum_return_wit_1 : p114_minSubArraySum_return_wit_1.
Proof.
  admit.
Admitted.
