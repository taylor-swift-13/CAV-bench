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
From SimpleC.EE.CAV.verify_20260616_10542411312_p144_simplify Require Import p144_simplify_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p144_simplify string_bridge.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.
Local Open Scope sac.

Lemma proof_of_p144_simplify_safety_wit_7 : p144_simplify_safety_wit_7.
Proof.
  pre_process.
  split_pures; dump_pre_spatial; simpl in *.
  unfold fraction_values_safe in *.
  nia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_8 : p144_simplify_safety_wit_8.
Proof.
  pre_process.
  split_pures; dump_pre_spatial; simpl in *.
  nia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_9 : p144_simplify_safety_wit_9.
Proof.
  pre_process.
  split_pures; dump_pre_spatial; simpl in *.
  unfold fraction_values_safe in *.
  nia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_15 : p144_simplify_safety_wit_15.
Proof.
  pre_process.
  split_pures; dump_pre_spatial; simpl in *.
  unfold fraction_values_safe in *.
  nia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_16 : p144_simplify_safety_wit_16.
Proof.
  pre_process.
  split_pures; dump_pre_spatial; simpl in *.
  nia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_17 : p144_simplify_safety_wit_17.
Proof.
  pre_process.
  split_pures; dump_pre_spatial; simpl in *.
  unfold fraction_values_safe in *.
  nia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_23 : p144_simplify_safety_wit_23.
Proof.
  pre_process.
  split_pures; dump_pre_spatial; simpl in *.
  unfold fraction_values_safe in *.
  nia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_24 : p144_simplify_safety_wit_24.
Proof.
  pre_process.
  split_pures; dump_pre_spatial; simpl in *.
  nia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_25 : p144_simplify_safety_wit_25.
Proof.
  pre_process.
  split_pures; dump_pre_spatial; simpl in *.
  unfold fraction_values_safe in *.
  nia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_31 : p144_simplify_safety_wit_31.
Proof.
  pre_process.
  split_pures; dump_pre_spatial; simpl in *.
  unfold fraction_values_safe in *.
  nia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_32 : p144_simplify_safety_wit_32.
Proof.
  pre_process.
  split_pures; dump_pre_spatial; simpl in *.
  nia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_33 : p144_simplify_safety_wit_33.
Proof.
  pre_process.
  split_pures; dump_pre_spatial; simpl in *.
  unfold fraction_values_safe in *.
  nia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_37 : p144_simplify_safety_wit_37.
Proof.
  pre_process.
  split_pures; dump_pre_spatial; simpl in *.
  unfold fraction_values_safe in *.
  nia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_38 : p144_simplify_safety_wit_38.
Proof.
  pre_process.
  split_pures; dump_pre_spatial; simpl in *.
  unfold fraction_values_safe in *.
  nia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_39 : p144_simplify_safety_wit_39.
Proof.
  pre_process.
  split_pures; dump_pre_spatial; simpl in *.
  unfold fraction_values_safe in *.
  nia.
Qed.

Lemma proof_of_p144_simplify_return_wit_1 : p144_simplify_return_wit_1.
Proof.
  pre_process.
  Exists sx sn ax bx cn dn.
  split_pure_spatial.
  - cancel (CharArray.full x_pre (lenx + 1) (app lx (cons 0 nil))).
    cancel (CharArray.full n_pre (lenn + 1) (app ln (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H11.
    + dump_pre_spatial. exact H12.
    + dump_pre_spatial.
      unfold problem_144_spec, bool_of.
      repeat eexists.
      repeat split; try exact H7; try exact H8.
      rewrite Z.eqb_neq.
      exact H.
Qed.

Lemma proof_of_p144_simplify_return_wit_2 : p144_simplify_return_wit_2.
Proof.
  pre_process.
  Exists sx sn ax bx cn dn.
  split_pure_spatial.
  - cancel (CharArray.full x_pre (lenx + 1) (app lx (cons 0 nil))).
    cancel (CharArray.full n_pre (lenn + 1) (app ln (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H11.
    + dump_pre_spatial. exact H12.
    + dump_pre_spatial.
      unfold problem_144_spec, bool_of.
      repeat eexists.
      repeat split; try exact H7; try exact H8.
      rewrite Z.eqb_eq.
      exact H.
Qed.

Lemma proof_of_p144_simplify_partial_solve_wit_1_aux : p144_simplify_partial_solve_wit_1_aux.
Proof.
  pre_process.
Qed.

Lemma proof_of_p144_simplify_partial_solve_wit_5_pure : p144_simplify_partial_solve_wit_5_pure.
Proof.
  pre_process.
  split_pures; dump_pre_spatial; simpl in *.
  unfold fraction_parts in H2.
  destruct H2 as [_ [_ [_ [_ [_ [_ [_ [_ [Hcn Hdn]]]]]]]]].
  split; try lia.
Qed.

Lemma proof_of_p144_simplify_partial_solve_wit_5_aux : p144_simplify_partial_solve_wit_5_aux.
Proof.
  pre_process.
Qed.
