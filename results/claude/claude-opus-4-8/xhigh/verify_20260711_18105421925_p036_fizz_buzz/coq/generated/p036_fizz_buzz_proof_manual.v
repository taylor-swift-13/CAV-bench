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
From SimpleC.EE.CAV.verify_20260711_18105421925_p036_fizz_buzz Require Import p036_fizz_buzz_goal.
From SimpleC.EE.CAV.verify_20260711_18105421925_p036_fizz_buzz Require Import p036_fizz_buzz_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p036_fizz_buzz.
Local Open Scope sac.

Lemma proof_of_fizz_buzz_safety_wit_10_split_goal_1 : fizz_buzz_safety_wit_10_split_goal_1.
Proof. Abort.

Lemma proof_of_fizz_buzz_safety_wit_10_split_goal_2 : fizz_buzz_safety_wit_10_split_goal_2.
Proof. Abort.

Lemma proof_of_fizz_buzz_safety_wit_10 : fizz_buzz_safety_wit_10.
Proof.
  unfold fizz_buzz_safety_wit_10.
  left. intros.
  assert (Hnn : 0 <= count_digit7 q) by (apply count_digit7_nonneg).
  assert (Hb : i_2 * (i_2 + 1) <= 46340 * 46341) by nia.
  entailer!; lia.
Qed.

Lemma proof_of_fizz_buzz_safety_wit_23_split_goal_1 : fizz_buzz_safety_wit_23_split_goal_1.
Proof. Abort.

Lemma proof_of_fizz_buzz_safety_wit_23_split_goal_2 : fizz_buzz_safety_wit_23_split_goal_2.
Proof. Abort.

Lemma proof_of_fizz_buzz_safety_wit_23 : fizz_buzz_safety_wit_23.
Proof.
  unfold fizz_buzz_safety_wit_23.
  left. intros.
  assert (Hnn : 0 <= count_digit7 q) by (apply count_digit7_nonneg).
  assert (Hb : i_2 * (i_2 + 1) <= 46340 * 46341) by nia.
  entailer!; lia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_1_split_goal_1 : fizz_buzz_entail_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_fizz_buzz_entail_wit_1 : fizz_buzz_entail_wit_1.
Proof.
  unfold fizz_buzz_entail_wit_1.
  right. intros.
  entailer!.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_2_split_goal_1 : fizz_buzz_entail_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_fizz_buzz_entail_wit_2 : fizz_buzz_entail_wit_2.
Proof.
  unfold fizz_buzz_entail_wit_2.
  right. intros.
  assert (Hle : count_digit7 i <= i) by (apply count_digit7_le_self; lia).
  entailer!; nia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_3_1_split_goal_1 : fizz_buzz_entail_wit_3_1_split_goal_1.
Proof. Abort.

Lemma proof_of_fizz_buzz_entail_wit_3_1_split_goal_2 : fizz_buzz_entail_wit_3_1_split_goal_2.
Proof. Abort.

Lemma proof_of_fizz_buzz_entail_wit_3_1_split_goal_3 : fizz_buzz_entail_wit_3_1_split_goal_3.
Proof. Abort.

Lemma proof_of_fizz_buzz_entail_wit_3_1 : fizz_buzz_entail_wit_3_1.
Proof.
  unfold fizz_buzz_entail_wit_3_1.
  right. intros.
  assert (Hquot : q ÷ 10 = q / 10) by (apply Z.quot_div_nonneg; lia).
  assert (Hrem : q mod 10 = 7) by (rewrite <- Z.rem_mod_nonneg by lia; assumption).
  assert (Hstep : count_digit7 q = 1 + count_digit7 (q / 10))
    by (apply count_digit7_step_hit; [lia | exact Hrem]).
  assert (Hqdn : 0 <= q / 10) by (apply Z.div_pos; lia).
  rewrite Hquot.
  entailer!; lia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_3_2_split_goal_1 : fizz_buzz_entail_wit_3_2_split_goal_1.
Proof. Abort.

Lemma proof_of_fizz_buzz_entail_wit_3_2_split_goal_2 : fizz_buzz_entail_wit_3_2_split_goal_2.
Proof. Abort.

Lemma proof_of_fizz_buzz_entail_wit_3_2_split_goal_3 : fizz_buzz_entail_wit_3_2_split_goal_3.
Proof. Abort.

Lemma proof_of_fizz_buzz_entail_wit_3_2 : fizz_buzz_entail_wit_3_2.
Proof.
  unfold fizz_buzz_entail_wit_3_2.
  right. intros.
  assert (Hquot : q ÷ 10 = q / 10) by (apply Z.quot_div_nonneg; lia).
  assert (Hrem : q mod 10 <> 7) by (rewrite <- Z.rem_mod_nonneg by lia; assumption).
  assert (Hstep : count_digit7 q = count_digit7 (q / 10))
    by (apply count_digit7_step_miss; [lia | exact Hrem]).
  assert (Hqdn : 0 <= q / 10) by (apply Z.div_pos; lia).
  rewrite Hquot.
  entailer!; lia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_4_split_goal_1 : fizz_buzz_entail_wit_4_split_goal_1.
Proof. Abort.

Lemma proof_of_fizz_buzz_entail_wit_4 : fizz_buzz_entail_wit_4.
Proof.
  unfold fizz_buzz_entail_wit_4.
  right. intros.
  assert (Hle : count_digit7 i <= i) by (apply count_digit7_le_self; lia).
  entailer!; nia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_5_1_split_goal_1 : fizz_buzz_entail_wit_5_1_split_goal_1.
Proof. Abort.

Lemma proof_of_fizz_buzz_entail_wit_5_1_split_goal_2 : fizz_buzz_entail_wit_5_1_split_goal_2.
Proof. Abort.

Lemma proof_of_fizz_buzz_entail_wit_5_1_split_goal_3 : fizz_buzz_entail_wit_5_1_split_goal_3.
Proof. Abort.

Lemma proof_of_fizz_buzz_entail_wit_5_1 : fizz_buzz_entail_wit_5_1.
Proof.
  unfold fizz_buzz_entail_wit_5_1.
  right. intros.
  assert (Hquot : q ÷ 10 = q / 10) by (apply Z.quot_div_nonneg; lia).
  assert (Hrem : q mod 10 = 7) by (rewrite <- Z.rem_mod_nonneg by lia; assumption).
  assert (Hstep : count_digit7 q = 1 + count_digit7 (q / 10))
    by (apply count_digit7_step_hit; [lia | exact Hrem]).
  assert (Hqdn : 0 <= q / 10) by (apply Z.div_pos; lia).
  rewrite Hquot.
  entailer!; lia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_5_2_split_goal_1 : fizz_buzz_entail_wit_5_2_split_goal_1.
Proof. Abort.

Lemma proof_of_fizz_buzz_entail_wit_5_2_split_goal_2 : fizz_buzz_entail_wit_5_2_split_goal_2.
Proof. Abort.

Lemma proof_of_fizz_buzz_entail_wit_5_2_split_goal_3 : fizz_buzz_entail_wit_5_2_split_goal_3.
Proof. Abort.

Lemma proof_of_fizz_buzz_entail_wit_5_2 : fizz_buzz_entail_wit_5_2.
Proof.
  unfold fizz_buzz_entail_wit_5_2.
  right. intros.
  assert (Hquot : q ÷ 10 = q / 10) by (apply Z.quot_div_nonneg; lia).
  assert (Hrem : q mod 10 <> 7) by (rewrite <- Z.rem_mod_nonneg by lia; assumption).
  assert (Hstep : count_digit7 q = count_digit7 (q / 10))
    by (apply count_digit7_step_miss; [lia | exact Hrem]).
  assert (Hqdn : 0 <= q / 10) by (apply Z.div_pos; lia).
  rewrite Hquot.
  entailer!; lia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_6_1 : fizz_buzz_entail_wit_6_1.
Proof.
  unfold fizz_buzz_entail_wit_6_1.
  right. intros.
  assert (Hq0 : q = 0) by lia. subst q.
  assert (Hc0 : count_digit7 0 = 0) by (vm_compute; reflexivity).
  assert (Hmod : i mod 11 = 0) by (rewrite <- Z.rem_mod_nonneg by lia; assumption).
  assert (Hstep : fizzbuzz_upto (i + 1) = fizzbuzz_upto i + count_digit7 i)
    by (apply fizzbuzz_upto_step_div11; [lia | exact Hmod]).
  assert (Hsq : fizzbuzz_upto (i + 1) <= (i + 1) * (i + 1))
    by (apply fizzbuzz_upto_le_square; lia).
  entailer!; try lia; try nia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_6_2 : fizz_buzz_entail_wit_6_2.
Proof.
  unfold fizz_buzz_entail_wit_6_2.
  right. intros.
  assert (Hq0 : q = 0) by lia. subst q.
  assert (Hc0 : count_digit7 0 = 0) by (vm_compute; reflexivity).
  assert (Hmod : i mod 13 = 0) by (rewrite <- Z.rem_mod_nonneg by lia; assumption).
  assert (Hstep : fizzbuzz_upto (i + 1) = fizzbuzz_upto i + count_digit7 i)
    by (apply fizzbuzz_upto_step_div13; [lia | exact Hmod]).
  assert (Hsq : fizzbuzz_upto (i + 1) <= (i + 1) * (i + 1))
    by (apply fizzbuzz_upto_le_square; lia).
  entailer!; try lia; try nia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_6_3_split_goal_1 : fizz_buzz_entail_wit_6_3_split_goal_1.
Proof. Abort.

Lemma proof_of_fizz_buzz_entail_wit_6_3_split_goal_2 : fizz_buzz_entail_wit_6_3_split_goal_2.
Proof. Abort.

Lemma proof_of_fizz_buzz_entail_wit_6_3 : fizz_buzz_entail_wit_6_3.
Proof.
  unfold fizz_buzz_entail_wit_6_3.
  right. intros.
  assert (Hm11 : i mod 11 <> 0) by (rewrite <- Z.rem_mod_nonneg by lia; assumption).
  assert (Hm13 : i mod 13 <> 0) by (rewrite <- Z.rem_mod_nonneg by lia; assumption).
  assert (Hstep : fizzbuzz_upto (i + 1) = fizzbuzz_upto i)
    by (apply fizzbuzz_upto_step_nondiv; [lia | exact Hm11 | exact Hm13]).
  entailer!; nia.
Qed.

Lemma proof_of_fizz_buzz_return_wit_1_split_goal_1 : fizz_buzz_return_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_fizz_buzz_return_wit_1 : fizz_buzz_return_wit_1.
Proof.
  unfold fizz_buzz_return_wit_1.
  left. intros.
  assert (Hi : i = n_pre) by lia. subst i.
  entailer!.
  rewrite PreH4.
  unfold problem_36_spec_z, problem_36_spec, fizzbuzz_upto.
  rewrite Nat2Z.id. reflexivity.
Qed.
