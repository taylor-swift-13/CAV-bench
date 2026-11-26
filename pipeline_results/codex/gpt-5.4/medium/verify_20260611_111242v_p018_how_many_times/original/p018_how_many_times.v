Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.

Import ListNotations.
Open Scope Z_scope.

Fixpoint starts_with (text pattern : list Z) : bool :=
  match pattern, text with
  | [], _ => true
  | _, [] => false
  | p :: ps, x :: xs => Z.eqb x p && starts_with xs ps
  end.

Fixpoint count_matches_on_suffixes (text pattern : list Z) : Z :=
  match text with
  | [] => 0
  | _ :: xs =>
      (if starts_with text pattern then 1 else 0) +
      count_matches_on_suffixes xs pattern
  end.

Definition overlapping_occurrence_count (text pattern : list Z) : Z :=
  match pattern with
  | [] => 0
  | _ => count_matches_on_suffixes text pattern
  end.

Definition problem_18_spec (text pattern : list Z) (output : Z) : Prop :=
  output = overlapping_occurrence_count text pattern.
