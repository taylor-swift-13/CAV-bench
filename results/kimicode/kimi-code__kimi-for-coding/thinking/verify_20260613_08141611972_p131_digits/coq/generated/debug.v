Require Import Coq.ZArith.ZArith.
Require Import Coq.ZArith.Zwf.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
Require Import Coq.Init.Wf.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260613_08141611972_p131_digits Require Import p131_digits_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p131_digits.
Local Open Scope sac.

Ltac mysolve :=
  intros;
  repeat match goal with |- _ |-- “ _ ” => apply derivable1s_coq_prop_r end;
  try lia; try reflexivity; try tauto.

Lemma test : p131_digits_entail_wit_1.
Proof.
  pre_process.
  Left.
  Exists n_pre.
  split_pure_spatial.
  - cancel emp.
  - split_pures; mysolve.
Qed.
