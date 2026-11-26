Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import SimpleC.SL.SeparationLogic.

Import CRules.
Import ListNotations.

Local Open Scope Z_scope.
Local Open Scope sac.

Definition IsDigit (ch : Z) : Prop :=
  48 <= ch /\ ch <= 57.

Fixpoint decimal_value_acc (digits : list Z) (acc : Z) : Z :=
  match digits with
  | nil => acc
  | d :: digits' => decimal_value_acc digits' (10 * acc + (d - 48))
  end.

Definition decimal_value (digits : list Z) : Z :=
  decimal_value_acc digits 0.

Definition FractionString (chars : list Z) (num den : Z) : Prop :=
  exists num_digits den_digits,
    chars = app num_digits (cons 47 den_digits) /\
    num_digits <> nil /\
    den_digits <> nil /\
    Forall IsDigit num_digits /\
    Forall IsDigit den_digits /\
    num = decimal_value num_digits /\
    den = decimal_value den_digits /\
    0 < num /\
    0 < den.
