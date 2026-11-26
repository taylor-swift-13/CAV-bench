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
Require Import SimpleC.EE.CAV.verify_20260705_19241530951_p036_fizz_buzz.p036_fizz_buzz_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.EE.CAV.verify_20260705_19241530951_p036_fizz_buzz.coins_36.
Local Open Scope sac.

Lemma proof_of_fizz_buzz_safety_wit_10_split_goal_1 : fizz_buzz_safety_wit_10_split_goal_1.
Proof.
  unfold fizz_buzz_safety_wit_10_split_goal_1.
  pre_process.
  rewrite count_digit7_step in PreH9 by lia.
  pose proof (count_digit7_nonneg (q / 10)).
  assert (0 <= q / 10) by (apply Z.div_pos; lia).
  specialize (H H0).
  lia.
Qed.

Lemma proof_of_fizz_buzz_safety_wit_10_split_goal_2 : fizz_buzz_safety_wit_10_split_goal_2.
Proof.
  unfold fizz_buzz_safety_wit_10_split_goal_2.
  pre_process.
  lia.
Qed.

Lemma proof_of_fizz_buzz_safety_wit_10 : fizz_buzz_safety_wit_10.
Proof.
  left.
  unfold fizz_buzz_safety_wit_10.
  pre_process.
  split.
  - rewrite count_digit7_step in PreH9 by lia.
    pose proof (count_digit7_nonneg (q / 10)).
    assert (0 <= q / 10) by (apply Z.div_pos; lia).
    specialize (H H0).
    lia.
  - lia.
Qed.

Lemma proof_of_fizz_buzz_safety_wit_23_split_goal_1 : fizz_buzz_safety_wit_23_split_goal_1.
Proof.
  unfold fizz_buzz_safety_wit_23_split_goal_1.
  pre_process.
  rewrite count_digit7_step in PreH10 by lia.
  pose proof (count_digit7_nonneg (q / 10)).
  assert (0 <= q / 10) by (apply Z.div_pos; lia).
  specialize (H H0).
  lia.
Qed.

Lemma proof_of_fizz_buzz_safety_wit_23_split_goal_2 : fizz_buzz_safety_wit_23_split_goal_2.
Proof.
  unfold fizz_buzz_safety_wit_23_split_goal_2.
  pre_process.
  lia.
Qed.

Lemma proof_of_fizz_buzz_safety_wit_23 : fizz_buzz_safety_wit_23.
Proof.
  left.
  unfold fizz_buzz_safety_wit_23.
  pre_process.
  split.
  - rewrite count_digit7_step in PreH10 by lia.
    pose proof (count_digit7_nonneg (q / 10)).
    assert (0 <= q / 10) by (apply Z.div_pos; lia).
    specialize (H H0).
    lia.
  - lia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_1_split_goal_1 : fizz_buzz_entail_wit_1_split_goal_1.
Proof.
  unfold fizz_buzz_entail_wit_1_split_goal_1.
  pre_process.
  rewrite fizzbuzz_upto_zero.
  auto.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_1 : fizz_buzz_entail_wit_1.
Proof.
  right.
  unfold fizz_buzz_entail_wit_1.
  pre_process.
  rewrite fizzbuzz_upto_zero.
  auto.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_2_split_goal_1 : fizz_buzz_entail_wit_2_split_goal_1.
Proof.
  unfold fizz_buzz_entail_wit_2_split_goal_1.
  pre_process.
  pose proof (count_digit7_nonneg i PreH3).
  lia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_2 : fizz_buzz_entail_wit_2.
Proof.
  right.
  unfold fizz_buzz_entail_wit_2.
  pre_process.
  split.
  - pose proof (count_digit7_nonneg i PreH3).
    lia.
  - auto.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_3_1_split_goal_1 : fizz_buzz_entail_wit_3_1_split_goal_1.
Proof.
  unfold fizz_buzz_entail_wit_3_1_split_goal_1.
  pre_process.
  rewrite count_digit7_step in PreH9 by lia.
  pose proof (count_digit7_nonneg (q / 10)).
  assert (0 <= q / 10) by (apply Z.div_pos; lia).
  specialize (H H0).
  lia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_3_1_split_goal_2 : fizz_buzz_entail_wit_3_1_split_goal_2.
Proof.
  unfold fizz_buzz_entail_wit_3_1_split_goal_2.
  pre_process.
  rewrite count_digit7_step in PreH9 by lia.
  lia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_3_1_split_goal_3 : fizz_buzz_entail_wit_3_1_split_goal_3.
Proof.
  unfold fizz_buzz_entail_wit_3_1_split_goal_3.
  pre_process.
  lia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_3_1 : fizz_buzz_entail_wit_3_1.
Proof.
  right.
  unfold fizz_buzz_entail_wit_3_1.
  pre_process.
  repeat split.
  - rewrite count_digit7_step in PreH9 by lia.
    pose proof (count_digit7_nonneg (q / 10)).
    assert (0 <= q / 10) by (apply Z.div_pos; lia).
    specialize (H H0).
    lia.
  - rewrite count_digit7_step in PreH9 by lia.
    lia.
  - lia.
  - auto.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_3_2_split_goal_1 : fizz_buzz_entail_wit_3_2_split_goal_1.
Proof.
  unfold fizz_buzz_entail_wit_3_2_split_goal_1.
  pre_process.
  rewrite count_digit7_step in PreH9 by lia.
  pose proof (count_digit7_nonneg (q / 10)).
  assert (0 <= q / 10) by (apply Z.div_pos; lia).
  specialize (H H0).
  lia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_3_2_split_goal_2 : fizz_buzz_entail_wit_3_2_split_goal_2.
Proof.
  unfold fizz_buzz_entail_wit_3_2_split_goal_2.
  pre_process.
  rewrite count_digit7_step in PreH9 by lia.
  lia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_3_2_split_goal_3 : fizz_buzz_entail_wit_3_2_split_goal_3.
Proof.
  unfold fizz_buzz_entail_wit_3_2_split_goal_3.
  pre_process.
  lia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_3_2 : fizz_buzz_entail_wit_3_2.
Proof.
  right.
  unfold fizz_buzz_entail_wit_3_2.
  pre_process.
  repeat split.
  - rewrite count_digit7_step in PreH9 by lia.
    pose proof (count_digit7_nonneg (q / 10)).
    assert (0 <= q / 10) by (apply Z.div_pos; lia).
    specialize (H H0).
    lia.
  - rewrite count_digit7_step in PreH9 by lia.
    lia.
  - lia.
  - auto.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_4_split_goal_1 : fizz_buzz_entail_wit_4_split_goal_1.
Proof.
  unfold fizz_buzz_entail_wit_4_split_goal_1.
  pre_process.
  pose proof (count_digit7_nonneg i PreH4).
  lia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_4 : fizz_buzz_entail_wit_4.
Proof.
  right.
  unfold fizz_buzz_entail_wit_4.
  pre_process.
  split.
  - pose proof (count_digit7_nonneg i PreH4).
    lia.
  - auto.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_5_1_split_goal_1 : fizz_buzz_entail_wit_5_1_split_goal_1.
Proof.
  unfold fizz_buzz_entail_wit_5_1_split_goal_1.
  pre_process.
  rewrite count_digit7_step in PreH10 by lia.
  pose proof (count_digit7_nonneg (q / 10)).
  assert (0 <= q / 10) by (apply Z.div_pos; lia).
  specialize (H H0).
  lia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_5_1_split_goal_2 : fizz_buzz_entail_wit_5_1_split_goal_2.
Proof.
  unfold fizz_buzz_entail_wit_5_1_split_goal_2.
  pre_process.
  rewrite count_digit7_step in PreH10 by lia.
  lia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_5_1_split_goal_3 : fizz_buzz_entail_wit_5_1_split_goal_3.
Proof.
  unfold fizz_buzz_entail_wit_5_1_split_goal_3.
  pre_process.
  lia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_5_1 : fizz_buzz_entail_wit_5_1.
Proof.
  right.
  unfold fizz_buzz_entail_wit_5_1.
  pre_process.
  repeat split.
  - rewrite count_digit7_step in PreH10 by lia.
    pose proof (count_digit7_nonneg (q / 10)).
    assert (0 <= q / 10) by (apply Z.div_pos; lia).
    specialize (H H0).
    lia.
  - rewrite count_digit7_step in PreH10 by lia.
    lia.
  - lia.
  - auto.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_5_2_split_goal_1 : fizz_buzz_entail_wit_5_2_split_goal_1.
Proof.
  unfold fizz_buzz_entail_wit_5_2_split_goal_1.
  pre_process.
  rewrite count_digit7_step in PreH10 by lia.
  pose proof (count_digit7_nonneg (q / 10)).
  assert (0 <= q / 10) by (apply Z.div_pos; lia).
  specialize (H H0).
  lia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_5_2_split_goal_2 : fizz_buzz_entail_wit_5_2_split_goal_2.
Proof.
  unfold fizz_buzz_entail_wit_5_2_split_goal_2.
  pre_process.
  rewrite count_digit7_step in PreH10 by lia.
  lia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_5_2_split_goal_3 : fizz_buzz_entail_wit_5_2_split_goal_3.
Proof.
  unfold fizz_buzz_entail_wit_5_2_split_goal_3.
  pre_process.
  lia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_5_2 : fizz_buzz_entail_wit_5_2.
Proof.
  right.
  unfold fizz_buzz_entail_wit_5_2.
  pre_process.
  repeat split.
  - rewrite count_digit7_step in PreH10 by lia.
    pose proof (count_digit7_nonneg (q / 10)).
    assert (0 <= q / 10) by (apply Z.div_pos; lia).
    specialize (H H0).
    lia.
  - rewrite count_digit7_step in PreH10 by lia.
    lia.
  - lia.
  - auto.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_6_1 : fizz_buzz_entail_wit_6_1.
Proof.
  right.
  unfold fizz_buzz_entail_wit_6_1.
  pre_process.
  repeat split; try lia.
  assert (q = 0) by lia.
  subst q.
  rewrite count_digit7_zero in PreH8.
  rewrite fizzbuzz_upto_step by lia.
  unfold div_by_11_or_13.
  rewrite PreH6.
  simpl.
  lia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_6_2 : fizz_buzz_entail_wit_6_2.
Proof.
  right.
  unfold fizz_buzz_entail_wit_6_2.
  pre_process.
  repeat split; try lia.
  assert (q = 0) by lia.
  subst q.
  rewrite count_digit7_zero in PreH9.
  rewrite fizzbuzz_upto_step by lia.
  unfold div_by_11_or_13.
  rewrite PreH6, PreH7.
  simpl.
  lia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_6_3_split_goal_1 : fizz_buzz_entail_wit_6_3_split_goal_1.
Proof.
  unfold fizz_buzz_entail_wit_6_3_split_goal_1.
  pre_process.
  lia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_6_3_split_goal_2 : fizz_buzz_entail_wit_6_3_split_goal_2.
Proof.
  unfold fizz_buzz_entail_wit_6_3_split_goal_2.
  pre_process.
  rewrite fizzbuzz_upto_step by lia.
  unfold div_by_11_or_13.
  rewrite PreH1, PreH2.
  simpl.
  lia.
Qed.

Lemma proof_of_fizz_buzz_entail_wit_6_3 : fizz_buzz_entail_wit_6_3.
Proof.
  right.
  unfold fizz_buzz_entail_wit_6_3.
  pre_process.
  split.
  - lia.
  - rewrite fizzbuzz_upto_step by lia.
    unfold div_by_11_or_13.
    rewrite PreH1, PreH2.
    simpl.
    lia.
  - auto.
Qed.

Lemma proof_of_fizz_buzz_return_wit_1_split_goal_1 : fizz_buzz_return_wit_1_split_goal_1.
Proof.
  unfold fizz_buzz_return_wit_1_split_goal_1.
  pre_process.
  assert (i = n_pre) by lia.
  subst i.
  unfold problem_36_spec_z.
  lia.
Qed.

Lemma proof_of_fizz_buzz_return_wit_1 : fizz_buzz_return_wit_1.
Proof.
  right.
  unfold fizz_buzz_return_wit_1.
  pre_process.
  split.
  - assert (i = n_pre) by lia.
    subst i.
    unfold problem_36_spec_z.
    lia.
  - auto.
Qed.
