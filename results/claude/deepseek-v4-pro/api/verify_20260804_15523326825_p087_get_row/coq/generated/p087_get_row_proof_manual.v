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
From SimpleC.EE.CAV.verify_20260804_15523326825_p087_get_row Require Import p087_get_row_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p087_get_row.
Local Open Scope sac.

(* Safety witness 3: total + sizes[i] within INT bounds *)
Lemma proof_of_get_row_safety_wit_3 : get_row_safety_wit_3.
Proof.
  left. naive_solver.
Qed.

(* Safety witness 6: total*2+2 within INT bounds *)
Lemma proof_of_get_row_safety_wit_6 : get_row_safety_wit_6.
Proof.
  left. naive_solver.
Qed.

(* Safety witness 7: total*2 within INT bounds *)
Lemma proof_of_get_row_safety_wit_7 : get_row_safety_wit_7.
Proof.
  left. naive_solver.
Qed.

(* Safety witness 13: sizes[i]-1 within INT bounds *)
Lemma proof_of_get_row_safety_wit_13 : get_row_safety_wit_13.
Proof.
  left. naive_solver.
Qed.

(* Safety witness 16: out_len+1 within INT bounds *)
Lemma proof_of_get_row_safety_wit_16 : get_row_safety_wit_16.
Proof.
  left. naive_solver.
Qed.

(* Safety witness 18: out_len+2 within INT bounds *)
Lemma proof_of_get_row_safety_wit_18 : get_row_safety_wit_18.
Proof.
  left. naive_solver.
Qed.

(* Entailment witness 1: first loop invariant initialization *)
Lemma proof_of_get_row_entail_wit_1 : get_row_entail_wit_1.
Proof.
  left. naive_solver.
Qed.

(* Entailment witness 2: first loop invariant preservation *)
Lemma proof_of_get_row_entail_wit_2 : get_row_entail_wit_2.
Proof.
  left. naive_solver.
Qed.

(* Entailment witness 3: second loop invariant initialization *)
Lemma proof_of_get_row_entail_wit_3 : get_row_entail_wit_3.
Proof.
  left. naive_solver.
Qed.

(* Entailment witness 4: transition from outer loop to inner loop *)
Lemma proof_of_get_row_entail_wit_4 : get_row_entail_wit_4.
Proof.
  left. naive_solver.
Qed.

(* Entailment witness 5: inner loop invariant initialization *)
Lemma proof_of_get_row_entail_wit_5 : get_row_entail_wit_5.
Proof.
  left. naive_solver.
Qed.

(* Entailment witness 6_1: inner loop body preservation (match found) *)
Lemma proof_of_get_row_entail_wit_6_1 : get_row_entail_wit_6_1.
Proof.
  left. naive_solver.
Qed.

(* Entailment witness 6_2: inner loop body preservation (no match) *)
Lemma proof_of_get_row_entail_wit_6_2 : get_row_entail_wit_6_2.
Proof.
  left. naive_solver.
Qed.

(* Entailment witness 7: inner loop exit to outer loop *)
Lemma proof_of_get_row_entail_wit_7 : get_row_entail_wit_7.
Proof.
  left. naive_solver.
Qed.

(* Entailment witness 8: outer loop invariant preservation *)
Lemma proof_of_get_row_entail_wit_8 : get_row_entail_wit_8.
Proof.
  left. naive_solver.
Qed.

(* Return witness 1: final return *)
Lemma proof_of_get_row_return_wit_1 : get_row_return_wit_1.
Proof.
  naive_solver.
Qed.

(* Partial solve witness 3 pure *)
Lemma proof_of_get_row_partial_solve_wit_3_pure : get_row_partial_solve_wit_3_pure.
Proof.
  naive_solver.
Qed.