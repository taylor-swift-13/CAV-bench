Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.

Local Open Scope Z_scope.
Import ListNotations.

Definition Assertion := Prop.

Definition emp : Assertion := True.

Definition sepcon (P Q : Assertion) : Assertion := P /\ Q.
Infix "**" := sepcon (at level 40, left associativity).

Definition andp (P Q : Assertion) : Assertion := P /\ Q.
Infix "&&" := andp (at level 40, left associativity).

Notation "[| P |]" := P (at level 0).

Definition C_INT_MAX : Z := 2147483647.

Fixpoint Zlength {A : Type} (l : list A) : Z :=
  match l with
  | [] => 0
  | _ :: xs => 1 + Zlength xs
  end.

Definition Znth {A : Type} (i : Z) (l : list A) (d : A) : A :=
  nth (Z.to_nat i) l d.

Module PtrArray.
  Definition full (_p n : Z) (ptrs : list Z) : Assertion :=
    0 <= n /\ Zlength ptrs = n.
End PtrArray.

Module CharArray.
  Definition full (_p n : Z) (bytes : list Z) : Assertion :=
    0 <= n /\ Zlength bytes = n.
End CharArray.

Definition StringAt (strs : list (list Z)) (i : Z) : list Z :=
  Znth i strs nil.

Definition CStringBytes (s : list Z) : Prop :=
  forall k, 0 <= k < Zlength s -> Znth k s 0 <> 0.

Definition WellFormedStringList (strs : list (list Z)) : Prop :=
  forall i,
    0 <= i < Zlength strs ->
    0 <= Zlength (StringAt strs i) /\
    Zlength (StringAt strs i) < C_INT_MAX /\
    CStringBytes (StringAt strs i).

Fixpoint StringBuffers (ptrs : list Z) (strs : list (list Z)) : Assertion :=
  match ptrs, strs with
  | [], [] => emp
  | p :: ptrs', s :: strs' =>
      CharArray.full p (Zlength s + 1) (app s (cons 0 nil)) **
      StringBuffers ptrs' strs'
  | _, _ => [| False |] && emp
  end.

Definition IsLongestIndex (strs : list (list Z)) (i : Z) : Prop :=
  0 <= i /\
  i < Zlength strs /\
  (forall j,
      0 <= j < Zlength strs ->
      Zlength (StringAt strs j) <= Zlength (StringAt strs i)).

Definition IsFirstLongestIndex (strs : list (list Z)) (i : Z) : Prop :=
  IsLongestIndex strs i /\
  (forall j,
      0 <= j < i ->
      Zlength (StringAt strs j) < Zlength (StringAt strs i)).
