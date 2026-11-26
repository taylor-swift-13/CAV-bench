Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
From AUXLib Require Import ListLib.
Require Import SimpleC.SL.SeparationLogic.

Import CRules.
Import ListNotations.

Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope list.

Module WordsString.

Definition is_separator (ch : Z) : Prop :=
  ch = 32 \/ ch = 44.

Definition valid_word_bytes (w : list Z) : Prop :=
  0 < Zlength w /\
  Forall (fun ch => valid_char ch /\ ~ is_separator ch) w.

Definition prefix (used : Z) (rows full_rows : list (list Z)) : Prop :=
  rows = sublist 0 used full_rows.

Inductive full : list Z -> list (list Z) -> Prop :=
| full_nil :
    full nil nil
| full_skip : forall ch rest rows,
    is_separator ch ->
    full rest rows ->
    full (ch :: rest) rows
| full_take : forall w rest rows,
    valid_word_bytes w ->
    (rest = nil \/ is_separator (hd 0 rest)) ->
    full rest rows ->
    full (w ++ rest) (c_string w :: rows).

End WordsString.

Module WordVec.

Fixpoint undef_ptr_slots_nat (p : addr) (n : nat) : Assertion :=
  match n with
  | O => emp
  | S n' => (p # Ptr |->_) ** undef_ptr_slots_nat (p + sizeof(PTR)) n'
  end.

Definition undef_ptr_slots (p : addr) (n : Z) : Assertion :=
  andp (coq_prop (0 <= n))
       (undef_ptr_slots_nat p (Z.to_nat n)).

Definition store (p : addr) (used cap : Z) (rows : list (list Z)) : Assertion :=
  andp (coq_prop (0 <= used /\ used <= cap /\ Zlength rows = used))
       (CharPtrArray2.full p used rows **
        undef_ptr_slots (p + used * sizeof(PTR)) (cap - used)).

End WordVec.
