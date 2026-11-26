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
From SimpleC.EE.CAV.verify_20260717_21391731967_p083_starts_one_ends Require Import p083_starts_one_ends_goal.
From SimpleC.EE.CAV.verify_20260717_21391731967_p083_starts_one_ends Require Import p083_starts_one_ends_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p083_starts_one_ends.
Require Import SimpleC.EE.CAV.verify_20260717_21391731967_p083_starts_one_ends.case_lib.
Local Open Scope sac.

Lemma proof_of_starts_one_ends_safety_wit_8_split_goal_1 : starts_one_ends_safety_wit_8_split_goal_1.
Proof.
  unfold starts_one_ends_safety_wit_8_split_goal_1.
  intros.
  unfold_sgoal.
  intros.
  assert (i <= 9) by lia.
  assert (i - 2 <= 7) by lia.
  assert (10 ^ (i - 2) <= 10 ^ 7).
  { apply Z.pow_le_mono_r; lia. }
  assert (18 * 10 ^ (i - 2) <= 18 * 10 ^ 7).
  { apply Z.mul_le_mono_nonneg; try lia. }
  rewrite PreH4.
  assert (18 * 10 ^ 7 * 10 = 1800000000) by reflexivity.
  assert (INT_MAX = 2147483647) by reflexivity.
  nia.
Qed.

Lemma proof_of_starts_one_ends_safety_wit_8_split_goal_2 : starts_one_ends_safety_wit_8_split_goal_2.
Proof.
  unfold starts_one_ends_safety_wit_8_split_goal_2.
  intros.
  unfold_sgoal.
  intros.
  assert (0 <= out * 10).
  { rewrite PreH4. nia. }
  assert (INT_MIN <= 0) by (unfold INT_MIN; lia).
  lia.
Qed.

Lemma proof_of_starts_one_ends_safety_wit_8 : starts_one_ends_safety_wit_8.
Proof.
  unfold starts_one_ends_safety_wit_8.
  left.
  unfold_sgoal.
  split; intros.
  - apply proof_of_starts_one_ends_safety_wit_8_split_goal_1 with (n_pre := n_pre) (out := out) (i := i); auto.
  - apply proof_of_starts_one_ends_safety_wit_8_split_goal_2 with (n_pre := n_pre) (out := out) (i := i); auto.
Qed.

Lemma proof_of_starts_one_ends_entail_wit_2_split_goal_1 : starts_one_ends_entail_wit_2_split_goal_1.
Proof.
  unfold starts_one_ends_entail_wit_2_split_goal_1.
  intros.
  rewrite PreH4.
  replace (18 * (10 ^ (i - 2)) * 10) with (18 * (10 ^ (i - 2) * 10)) by ring.
  replace (10 ^ (i - 2) * 10) with (10 ^ (i - 1)).
  2: { rewrite Z.pow_succ_r; try lia. }
  replace (i - 1) with ((i + 1) - 2) by lia.
  reflexivity.
Qed.

Lemma proof_of_starts_one_ends_entail_wit_2 : starts_one_ends_entail_wit_2.
Proof.
  unfold starts_one_ends_entail_wit_2.
  right.
  unfold_sgoal.
  intros.
  split.
  - apply proof_of_starts_one_ends_entail_wit_2_split_goal_1 with (n_pre := n_pre) (out := out) (i := i); auto.
  - reflexivity.
Qed.

Lemma proof_of_starts_one_ends_return_wit_1_split_goal_1 : starts_one_ends_return_wit_1_split_goal_1.
Proof.
  unfold starts_one_ends_return_wit_1_split_goal_1.
  intros.
  unfold problem_83_spec_z, problem_83_spec, problem_83_pre_z, problem_83_pre.
  assert (i = n_pre) by lia.
  subst i.
  rewrite PreH4.
  assert (Z.to_nat n_pre > 0)%nat.
  { apply Z2Nat.inj_lt; lia. }
  split; auto.
  right.
  split.
  { apply Z2Nat.inj_lt; lia. }
  (* Need to prove: Z.to_nat (18 * 10 ^ (n_pre - 2)) = 18 * Nat.pow 10 (Z.to_nat n_pre - 2) *)
  assert (0 <= n_pre - 2) by lia.
  rewrite Z2Nat.inj_mul; try nia.
  rewrite Z2Nat.inj_pow; try nia.
  rewrite Nat2Z.id.
  replace (Z.to_nat 18) with 18%nat by reflexivity.
  replace (Z.to_nat 10) with 10%nat by reflexivity.
  replace (Z.to_nat (n_pre - 2)) with (Z.to_nat n_pre - 2)%nat.
  2: { rewrite Z2Nat.inj_sub; lia. }
  reflexivity.
Qed.

Lemma proof_of_starts_one_ends_return_wit_1 : starts_one_ends_return_wit_1.
Proof.
  unfold starts_one_ends_return_wit_1.
  left.
  unfold_sgoal.
  intros.
  apply proof_of_starts_one_ends_return_wit_1_split_goal_1 with (n_pre := n_pre) (out := out) (i := i); auto.
Qed.

Lemma proof_of_starts_one_ends_return_wit_2_split_goal_1 : starts_one_ends_return_wit_2_split_goal_1.
Proof.
  unfold starts_one_ends_return_wit_2_split_goal_1.
  intros.
  unfold problem_83_spec_z, problem_83_spec, problem_83_pre_z, problem_83_pre.
  assert (Z.to_nat n_pre > 0)%nat.
  { apply Z2Nat.inj_lt; lia. }
  split; auto.
  left.
  split.
  - apply Nat2Z.inj. rewrite Nat2Z.id. rewrite Z2Nat.id; lia.
  - reflexivity.
Qed.

Lemma proof_of_starts_one_ends_return_wit_2 : starts_one_ends_return_wit_2.
Proof.
  unfold starts_one_ends_return_wit_2.
  left.
  unfold_sgoal.
  intros.
  apply proof_of_starts_one_ends_return_wit_2_split_goal_1 with (n_pre := n_pre); auto.
Qed.