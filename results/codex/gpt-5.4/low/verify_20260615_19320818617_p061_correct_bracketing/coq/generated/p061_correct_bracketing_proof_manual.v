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
From SimpleC.EE.CAV.verify_20260615_19320818617_p061_correct_bracketing Require Import p061_correct_bracketing_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p061_correct_bracketing.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.
Local Open Scope sac.

Lemma proof_of_p061_correct_bracketing_safety_wit_4 : p061_correct_bracketing_safety_wit_4.
Proof.
  pre_process.
  assert (Hbound_nat: - Z.of_nat (Z.to_nat i) <= paren_level_upto_nat (Z.to_nat i) l <= Z.of_nat (Z.to_nat i)).
  {
    induction (Z.to_nat i).
    - simpl. lia.
    - simpl.
      destruct IHn as [IHlo IHhi].
      assert (Hdelta: -1 <= paren_delta (Znth (Z.of_nat n) l 0) <= 1).
      {
        unfold paren_delta.
        destruct (Z.eqb (Znth (Z.of_nat n) l 0) 40) eqn:E40;
        destruct (Z.eqb (Znth (Z.of_nat n) l 0) 41) eqn:E41;
        simpl; lia.
      }
      lia.
  }
  replace (Z.of_nat (Z.to_nat i)) with i in Hbound_nat by (rewrite Z2Nat.id; lia).
  unfold paren_level_upto in H3.
  rewrite <- H3 in Hbound_nat.
  destruct Hbound_nat as [Hlo Hhi].
  split_pures; lia.
Qed.

Lemma proof_of_p061_correct_bracketing_safety_wit_7 : p061_correct_bracketing_safety_wit_7.
Proof.
  pre_process.
  assert (Hbound_nat: - Z.of_nat (Z.to_nat i) <= paren_level_upto_nat (Z.to_nat i) l <= Z.of_nat (Z.to_nat i)).
  {
    induction (Z.to_nat i).
    - simpl. lia.
    - simpl.
      destruct IHn as [IHlo IHhi].
      assert (Hdelta: -1 <= paren_delta (Znth (Z.of_nat n) l 0) <= 1).
      {
        unfold paren_delta.
        destruct (Z.eqb (Znth (Z.of_nat n) l 0) 40) eqn:E40;
        destruct (Z.eqb (Znth (Z.of_nat n) l 0) 41) eqn:E41;
        simpl; lia.
      }
      lia.
  }
  replace (Z.of_nat (Z.to_nat i)) with i in Hbound_nat by (rewrite Z2Nat.id; lia).
  unfold paren_level_upto in H3.
  rewrite <- H3 in Hbound_nat.
  destruct Hbound_nat as [Hlo Hhi].
  split_pures; lia.
Qed.

Lemma proof_of_p061_correct_bracketing_entail_wit_1 : p061_correct_bracketing_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - lia.
  - lia.
  - rewrite Z.eqb_refl.
    reflexivity.
  - unfold paren_nonnegative_prefix.
    lia.
  - lia.
  - lia.
  - reflexivity.
  - exact H1.
  - exact H2.
  - exact H3.
  - cancel.
Qed.

Lemma proof_of_p061_correct_bracketing_entail_wit_2_1 : p061_correct_bracketing_entail_wit_2_1.
Proof.
  pre_process.
  split_pures; lia.
Qed.

Lemma proof_of_p061_correct_bracketing_entail_wit_2_2 : p061_correct_bracketing_entail_wit_2_2.
Proof.
  pre_process.
  split_pures; lia.
Qed.

Lemma proof_of_p061_correct_bracketing_entail_wit_2_3 : p061_correct_bracketing_entail_wit_2_3.
Proof.
  pre_process.
  split_pures; lia.
Qed.

Lemma proof_of_p061_correct_bracketing_return_wit_1 : p061_correct_bracketing_return_wit_1.
Proof.
  pre_process.
  unfold problem_61_spec, bool_of, paren_balanced.
  split_pures.
  - exact H5.
  - split.
    + replace (Zlength l) with i by lia.
      rewrite <- H.
      lia.
    + replace (Zlength l) with i by lia.
      exact H1.
Qed.

Lemma proof_of_p061_correct_bracketing_return_wit_2 : p061_correct_bracketing_return_wit_2.
Proof.
  pre_process.
  unfold problem_61_spec, bool_of, paren_balanced.
  split_pures.
  - exact H5.
  - split.
    + discriminate.
    + intros [Hbal _].
      replace (Zlength l) with i in Hbal by lia.
      lia.
Qed.

Lemma proof_of_p061_correct_bracketing_return_wit_3 : p061_correct_bracketing_return_wit_3.
Proof.
  pre_process.
  exfalso.
  assert (0 <= paren_level_upto i l).
  { destruct (Z.eq_dec i 0).
    - subst i. rewrite <- H. lia.
    - assert (0 < i) by lia.
      assert (0 <= i - 1 < i) by lia.
      specialize (H1 (i - 1) H6).
      replace (i - 1 + 1) with i in H1 by lia.
      exact H1. }
  lia.
Qed.

Lemma proof_of_p061_correct_bracketing_return_wit_4 : p061_correct_bracketing_return_wit_4.
Proof.
  pre_process.
  unfold problem_61_spec, bool_of, paren_balanced.
  split_pures.
  - exact H6.
  - split.
    + discriminate.
    + intros [_ Hbal].
      unfold paren_nonnegative_prefix in Hbal.
      assert (0 <= paren_level_upto (i + 1) l) by (apply Hbal; lia).
      lia.
Qed.

Lemma proof_of_p061_correct_bracketing_return_wit_5 : p061_correct_bracketing_return_wit_5.
Proof.
  pre_process.
  exfalso.
  assert (0 <= paren_level_upto i l).
  { destruct (Z.eq_dec i 0).
    - subst i. rewrite <- H. lia.
    - assert (0 < i) by lia.
      assert (0 <= i - 1 < i) by lia.
      specialize (H1 (i - 1) H6).
      replace (i - 1 + 1) with i in H1 by lia.
      exact H1. }
  lia.
Qed.

Lemma proof_of_p061_correct_bracketing_partial_solve_wit_1_pure : p061_correct_bracketing_partial_solve_wit_1_pure.
Proof.
  pre_process.
  lia.
Qed.

Lemma proof_of_p061_correct_bracketing_partial_solve_wit_1 : p061_correct_bracketing_partial_solve_wit_1.
Proof.
  intros Hpure.
  pre_process.
  split_pure_spatial.
  - apply Hpure; entailer!.
  - entailer!.
Qed.

Lemma proof_of_p061_correct_bracketing_partial_solve_wit_2 : p061_correct_bracketing_partial_solve_wit_2.
Proof.
  apply char_array_strategy1_correctness.
Qed.

Lemma proof_of_p061_correct_bracketing_partial_solve_wit_3 : p061_correct_bracketing_partial_solve_wit_3.
Proof.
  apply char_array_strategy1_correctness.
Qed.
