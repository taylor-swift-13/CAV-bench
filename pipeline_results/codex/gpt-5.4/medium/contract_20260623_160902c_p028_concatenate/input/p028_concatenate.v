Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import SimpleC.SL.SeparationLogic.

Import CRules.
Import ListNotations.

Local Open Scope Z_scope.
Local Open Scope sac.

Fixpoint all_nonzero (s : list Z) : Prop :=
  match s with
  | nil => True
  | x :: s' => x <> 0 /\ all_nonzero s'
  end.

Fixpoint concat_strings (strs : list (list Z)) : list Z :=
  match strs with
  | nil => nil
  | s :: strs' => app s (concat_strings strs')
  end.

Fixpoint StringPool (ptrs : list Z) (strs : list (list Z)) : Assertion :=
  match ptrs, strs with
  | nil, nil =>
      emp
  | p :: ptrs', s :: strs' =>
      “ all_nonzero s ” &&
      CharArray.full p (Zlength s + 1) (app s (cons 0 nil)) **
      StringPool ptrs' strs'
  | _, _ =>
      “ False ” && emp
  end.
