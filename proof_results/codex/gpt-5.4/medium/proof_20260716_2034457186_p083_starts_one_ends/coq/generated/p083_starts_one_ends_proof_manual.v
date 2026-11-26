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
From SimpleC.EE.CAV.proof_20260716_2034457186_p083_starts_one_ends Require Import p083_starts_one_ends_goal.
From SimpleC.EE.CAV.proof_20260716_2034457186_p083_starts_one_ends Require Import p083_starts_one_ends_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p083_starts_one_ends.
Local Open Scope sac.

Lemma proof_of_starts_one_ends_safety_wit_8_split_goal_1 : starts_one_ends_safety_wit_8_split_goal_1.
Proof.
  unfold starts_one_ends_safety_wit_8_split_goal_1.
  intros.
  entailer!.
  rewrite PreH4.
  assert (Hi : 0 <= i - 2 <= 7) by lia.
  assert (Hpow_le : 10 ^ (i - 2) <= 10 ^ 7).
  { apply Z.pow_le_mono_r; lia. }
  replace (10 ^ 7) with 10000000 in Hpow_le by reflexivity.
  nia.
Qed.

Lemma proof_of_starts_one_ends_safety_wit_8_split_goal_2 : starts_one_ends_safety_wit_8_split_goal_2.
Proof.
  unfold starts_one_ends_safety_wit_8_split_goal_2.
  intros.
  entailer!.
Qed.

Lemma proof_of_starts_one_ends_safety_wit_8 : starts_one_ends_safety_wit_8.
Proof.
  unfold starts_one_ends_safety_wit_8.
  left.
  intros.
  entailer!.
  - rewrite PreH4.
    assert (Hi : 0 <= i - 2 <= 7) by lia.
    assert (Hpow_le : 10 ^ (i - 2) <= 10 ^ 7).
    { apply Z.pow_le_mono_r; lia. }
    replace (10 ^ 7) with 10000000 in Hpow_le by reflexivity.
    nia.
Qed.

Lemma proof_of_starts_one_ends_entail_wit_2_split_goal_1 : starts_one_ends_entail_wit_2_split_goal_1.
Proof.
  unfold starts_one_ends_entail_wit_2_split_goal_1.
  intros.
  rewrite PreH4.
  replace ((i + 1) - 2) with ((i - 2) + 1) by lia.
  rewrite Z.pow_add_r by lia.
  replace (10 ^ 1) with 10 by reflexivity.
  ring.
Qed.

Lemma proof_of_starts_one_ends_entail_wit_2 : starts_one_ends_entail_wit_2.
Proof.
  unfold starts_one_ends_entail_wit_2.
  right.
  intros.
  entailer!.
  rewrite PreH4.
  replace ((i + 1) - 2) with ((i - 2) + 1) by lia.
  rewrite Z.pow_add_r by lia.
  replace (10 ^ 1) with 10 by reflexivity.
  ring.
Qed.

Lemma proof_of_starts_one_ends_return_wit_1_split_goal_1 : starts_one_ends_return_wit_1_split_goal_1.
Proof.
  unfold starts_one_ends_return_wit_1_split_goal_1.
  intros.
  unfold problem_83_spec_z, problem_83_spec.
  intros _.
  right.
  split.
  - assert (Hcases :
        n_pre = 2 \/ n_pre = 3 \/ n_pre = 4 \/ n_pre = 5 \/
        n_pre = 6 \/ n_pre = 7 \/ n_pre = 8 \/ n_pre = 9) by lia.
    destruct Hcases as [-> | Hcases]; [simpl; lia |].
    destruct Hcases as [-> | Hcases]; [simpl; lia |].
    destruct Hcases as [-> | Hcases]; [simpl; lia |].
    destruct Hcases as [-> | Hcases]; [simpl; lia |].
    destruct Hcases as [-> | Hcases]; [simpl; lia |].
    destruct Hcases as [-> | Hcases]; [simpl; lia |].
    destruct Hcases as [-> | ->]; simpl; lia.
  - assert (Hi_eq : i = n_pre) by lia.
    subst i.
    rewrite PreH4.
    rewrite Z2Nat.inj_mul by (lia || (apply Z.pow_nonneg; lia)).
    rewrite Z2Nat.inj_pow by lia.
    simpl.
    rewrite Z2Nat.inj_sub by lia.
    reflexivity.
Qed.

Lemma proof_of_starts_one_ends_return_wit_1 : starts_one_ends_return_wit_1.
Proof.
  unfold starts_one_ends_return_wit_1.
  left.
  intros.
  entailer!.
  unfold problem_83_spec_z, problem_83_spec.
  intros _.
  right.
  split.
  - assert (Hcases :
        n_pre = 2 \/ n_pre = 3 \/ n_pre = 4 \/ n_pre = 5 \/
        n_pre = 6 \/ n_pre = 7 \/ n_pre = 8 \/ n_pre = 9) by lia.
    destruct Hcases as [-> | Hcases]; [simpl; lia |].
    destruct Hcases as [-> | Hcases]; [simpl; lia |].
    destruct Hcases as [-> | Hcases]; [simpl; lia |].
    destruct Hcases as [-> | Hcases]; [simpl; lia |].
    destruct Hcases as [-> | Hcases]; [simpl; lia |].
    destruct Hcases as [-> | Hcases]; [simpl; lia |].
    destruct Hcases as [-> | ->]; simpl; lia.
  - assert (Hi_eq : i = n_pre) by lia.
    subst i.
    rewrite PreH4.
    rewrite Z2Nat.inj_mul by (lia || (apply Z.pow_nonneg; lia)).
    rewrite Z2Nat.inj_pow by lia.
    simpl.
    rewrite Z2Nat.inj_sub by lia.
    reflexivity.
Qed.

Lemma proof_of_starts_one_ends_return_wit_2_split_goal_1 : starts_one_ends_return_wit_2_split_goal_1.
Proof.
  unfold starts_one_ends_return_wit_2_split_goal_1.
  intros.
  unfold problem_83_spec_z, problem_83_spec.
  intros _.
  left.
  split.
  - rewrite PreH1. reflexivity.
  - reflexivity.
Qed.

Lemma proof_of_starts_one_ends_return_wit_2 : starts_one_ends_return_wit_2.
Proof.
  unfold starts_one_ends_return_wit_2.
  left.
  intros.
  entailer!.
  apply proof_of_starts_one_ends_return_wit_2_split_goal_1; auto.
Qed.
