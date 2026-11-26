Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
From AUXLib Require Import int_auto Axioms.
From SimpleC.SL Require Import Mem SeparationLogic.

Import ListNotations.
Import naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope sac.

Definition null_ptr_list (n : Z) : list Z :=
  repeat 0 (Z.to_nat n).

Fixpoint str_ptr_array (p : addr) (l : list Z) : Assertion :=
  match l with
  | nil => emp
  | x :: xs => p # Ptr |-> x ** str_ptr_array (p + sizeof ( PTR )) xs
  end.
