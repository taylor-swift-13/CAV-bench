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
From SimpleC.EE.CAV.verify_20260717_02151915312_p030_get_positive Require Import p030_get_positive_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p030_get_positive.
Local Open Scope sac.

(* ----- Safety wits: trivial bound checks ----- *)

Lemma proof_of_get_positive_safety_wit_1 : get_positive_safety_wit_1.
Proof. pre_process. Qed.

Lemma proof_of_get_positive_safety_wit_2 : get_positive_safety_wit_2.
Proof. pre_process. Qed.

Lemma proof_of_get_positive_safety_wit_3 : get_positive_safety_wit_3.
Proof. pre_process. Qed.

Lemma proof_of_get_positive_safety_wit_4 : get_positive_safety_wit_4.
Proof. pre_process. Qed.

Lemma proof_of_get_positive_safety_wit_5 : get_positive_safety_wit_5.
Proof. pre_process. Qed.

Lemma proof_of_get_positive_safety_wit_6 : get_positive_safety_wit_6.
Proof. pre_process. Qed.

Lemma proof_of_get_positive_safety_wit_7 : get_positive_safety_wit_7.
Proof.
  pre_process.
  entailer!.
  Show.
  (* Now handle the remaining subgoals *)
  all: try (apply dump_spatial_left; red; lia).
Qed.

Lemma proof_of_get_positive_safety_wit_8 : get_positive_safety_wit_8.
Proof.
  pre_process.
  entailer!.
  all: try (apply dump_spatial_left; red; lia).
Qed.

Lemma proof_of_get_positive_safety_wit_9 : get_positive_safety_wit_9.
Proof.
  pre_process.
  entailer!.
  all: try (apply dump_spatial_left; red; lia).
Qed.

Lemma proof_of_get_positive_safety_wit_10 : get_positive_safety_wit_10.
Proof.
  pre_process.
  entailer!.
  all: try (apply dump_spatial_left; red; lia).
Qed.

(* ----- Entail wits: loop invariant establishment and maintenance ----- *)

Lemma proof_of_get_positive_entail_wit_1_split_goal_1 : get_positive_entail_wit_1_split_goal_1.
Proof.
  unfold get_positive_entail_wit_1_split_goal_1, problem_30_prefix_z, filter_positive_30.
  intros. simpl. reflexivity.
Qed.

Lemma proof_of_get_positive_entail_wit_1_split_goal_2 : get_positive_entail_wit_1_split_goal_2.
Proof.
  unfold get_positive_entail_wit_1_split_goal_2.
  intros. simpl. reflexivity.
Qed.

Lemma proof_of_get_positive_entail_wit_1 : get_positive_entail_wit_1.
Proof.
  pre_process.
  Right.
  entailer!.
  - apply proof_of_get_positive_entail_wit_1_split_goal_1.
  - apply proof_of_get_positive_entail_wit_1_split_goal_2.
  - entailer!.
Qed.

Lemma proof_of_get_positive_entail_wit_2_1_split_goal_1 : get_positive_entail_wit_2_1_split_goal_1.
Proof.
  unfold get_positive_entail_wit_2_1_split_goal_1, problem_30_prefix_z, filter_positive_30.
  intros.
  pose proof PreH8 as Heq.
  unfold problem_30_prefix_z in Heq.
  subst output_list_2.
  simpl.
  assert (Z.to_nat i <= Z.to_nat (i + 1))%nat by Lia.lia.
  rewrite firstn_app; try Lia.lia.
  simpl.
  destruct (Z.ltb 0 (Znth i input 0)) eqn:Hltb.
  - reflexivity.
  - exfalso. apply Z.ltb_ge in Hltb. Lia.lia.
Qed.

Lemma proof_of_get_positive_entail_wit_2_1_split_goal_2 : get_positive_entail_wit_2_1_split_goal_2.
Proof.
  unfold get_positive_entail_wit_2_1_split_goal_2.
  intros. rewrite Zlength_app. simpl. rewrite Zlength_correct. Lia.lia.
Qed.

Lemma proof_of_get_positive_entail_wit_2_1 : get_positive_entail_wit_2_1.
Proof.
  pre_process.
  Right.
  entailer!.
  - apply proof_of_get_positive_entail_wit_2_1_split_goal_1.
  - apply proof_of_get_positive_entail_wit_2_1_split_goal_2.
  - entailer!.
Qed.

Lemma proof_of_get_positive_entail_wit_2_2_split_goal_1 : get_positive_entail_wit_2_2_split_goal_1.
Proof.
  unfold get_positive_entail_wit_2_2_split_goal_1, problem_30_prefix_z, filter_positive_30.
  intros.
  pose proof PreH8 as Heq.
  unfold problem_30_prefix_z in Heq.
  subst output_list_2.
  simpl.
  assert (Z.to_nat i <= Z.to_nat (i + 1))%nat by Lia.lia.
  rewrite firstn_app; try Lia.lia.
  simpl.
  destruct (Z.ltb 0 (Znth i input 0)) eqn:Hltb.
  - exfalso. apply Z.ltb_lt in Hltb. Lia.lia.
  - reflexivity.
Qed.

Lemma proof_of_get_positive_entail_wit_2_2 : get_positive_entail_wit_2_2.
Proof.
  pre_process.
  Right.
  entailer!.
  - apply proof_of_get_positive_entail_wit_2_2_split_goal_1.
  - entailer!.
Qed.

(* ----- Return wit: postcondition after loop ----- *)

Lemma proof_of_get_positive_return_wit_1 : get_positive_return_wit_1.
Proof.
  pre_process.
  Intros_p Hi_ge.
  assert (i = l_size_pre) by Lia.lia.
  subst i.
  assert (Hspec : problem_30_spec_z input output_list).
  {
    unfold problem_30_spec_z, problem_30_prefix_z in *.
    apply PreH7.
  }
  Right.
  Exists output_list output_size data_2.
  entailer!.
  - split; [apply Hspec | lia].
  - entailer!.
Qed.

(* ----- Partial solve wits: resource management ----- *)

Lemma proof_of_get_positive_partial_solve_wit_1 : get_positive_partial_solve_wit_1.
Proof. pre_process. Qed.

Lemma proof_of_get_positive_partial_solve_wit_2_pure : get_positive_partial_solve_wit_2_pure.
Proof. pre_process. Qed.

Lemma proof_of_get_positive_partial_solve_wit_2 : get_positive_partial_solve_wit_2.
Proof. pre_process. apply H. Qed.

Lemma proof_of_get_positive_partial_solve_wit_3 : get_positive_partial_solve_wit_3.
Proof. pre_process. Qed.

Lemma proof_of_get_positive_partial_solve_wit_4 : get_positive_partial_solve_wit_4.
Proof. pre_process. Qed.

Lemma proof_of_get_positive_partial_solve_wit_5 : get_positive_partial_solve_wit_5.
Proof. pre_process. Qed.