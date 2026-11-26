Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.

Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope sac.

Export naive_C_Rules.

Fixpoint filter_integers_result (tys ints : list Z) : list Z :=
  match tys, ints with
  | ty :: tys', iv :: ints' =>
      if Z.eqb ty 0 then iv :: filter_integers_result tys' ints'
      else filter_integers_result tys' ints'
  | _, _ => []
  end.

Fixpoint store_pyvalue_array (p : addr) (tys ints : list Z) : Assertion :=
  match tys, ints with
  | ty :: tys', iv :: ints' =>
      (&((p) # "PyValue" ->ₛ "type") # Int |-> ty) **
      (&((p) # "PyValue" ->ₛ "i") # Int |-> iv) **
      store_pyvalue_array (p + sizeof("struct PyValue")) tys' ints'
  | [], [] => emp
  | _, _ => TT && emp
  end.
