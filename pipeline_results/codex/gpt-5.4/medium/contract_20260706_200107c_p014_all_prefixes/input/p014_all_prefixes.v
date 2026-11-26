Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
From AUXLib Require Import ListLib.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic ArrayLib.

Local Open Scope Z_scope.
Local Open Scope sets.
Import ListNotations.
Import naive_C_Rules.
Local Open Scope sac.

Fixpoint all_prefixes (s : list Z) : list (list Z) :=
  match s with
  | nil => nil
  | cons x xs => cons (cons x nil) (map (cons x) (all_prefixes xs))
  end.

Definition NoZeroes (s : list Z) : Prop :=
  forall k : Z, 0 <= k < Zlength s -> Znth k s 0 <> 0.

Definition CStringAt (p : Z) (s : list Z) : Assertion :=
  “ NoZeroes s ” && CharArray.full p (Zlength s + 1) (app s (cons 0 nil)).

Fixpoint CStringRowsAt (ptrs : list Z) (rows : list (list Z)) : Assertion :=
  match ptrs, rows with
  | nil, nil => emp
  | cons p ptrs', cons row rows' => CStringAt p row ** CStringRowsAt ptrs' rows'
  | _, _ => “ False ” && emp
  end.

Definition PrefixRows (data total : Z) (rows : list (list Z)) : Assertion :=
  EX ptrs,
    “ 0 <= total /\ Zlength rows = total /\ Zlength ptrs = total ” &&
    PtrArray.full data total ptrs **
    CStringRowsAt ptrs rows.
