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
From SimpleC.EE.CAV.verify_20260617_18525726301_p152_compare Require Import p152_compare_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p152_compare.
Local Open Scope sac.

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof.
	intros x_pre.
	repeat (split_pure_spatial || split_pures).
	- Intros_p Hge.
		Intros_p Hmin.
		Intros_p Hmax.
		cancel.
	-
		Intros_p Hge.
		Intros_p Hmin.
		Intros_p Hmax.
		dump_pre_spatial.
		change (x_pre = Z.abs x_pre).
		symmetry.
		apply Z.abs_eq.
		lia.
Qed.

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof.
	intros x_pre.
	repeat (split_pure_spatial || split_pures).
	- Intros_p Hlt.
		Intros_p Hmin.
		Intros_p Hmax.
		cancel.
	-
		Intros_p Hlt.
		Intros_p Hmin.
		Intros_p Hmax.
		dump_pre_spatial.
		change (- x_pre = Z.abs x_pre).
		symmetry.
		apply Z.abs_neq.
		lia.
Qed.

Lemma proof_of_p152_compare_safety_wit_5 : p152_compare_safety_wit_5.
Proof.
	pre_process.
	split_pures.
	- dump_pre_spatial.
	  match goal with
	  | H: compare_int_range _ _ |- _ =>
	      apply H; lia
	  end.
	- dump_pre_spatial.
	  match goal with
	  | H: compare_int_range _ _ |- _ =>
	      specialize (H i); lia
	  end.
Qed.

Axiom proof_of_p152_compare_entail_wit_1 : p152_compare_entail_wit_1.
Axiom proof_of_p152_compare_entail_wit_2 : p152_compare_entail_wit_2.
Axiom proof_of_p152_compare_entail_wit_5 : p152_compare_entail_wit_5.
Axiom proof_of_p152_compare_return_wit_1 : p152_compare_return_wit_1.

Lemma proof_of_p152_compare_partial_solve_wit_5_pure : p152_compare_partial_solve_wit_5_pure.
Proof.
	pre_process.
	split_pures.
	- dump_pre_spatial.
	  match goal with
	  | H: compare_int_range _ _ |- _ =>
	      apply H; lia
	  end.
	- dump_pre_spatial.
	  match goal with
	  | H: compare_int_range _ _ |- _ =>
	      specialize (H i); lia
	  end.
Qed.
