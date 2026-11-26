Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import SimpleC.SL.SeparationLogic.

Import ListNotations.
Import CRules.

Local Open Scope Z_scope.
Local Open Scope sac.

Definition IsDigit (c : Z) : Prop :=
  48 <= c /\ c <= 57.

Definition NoDigits (chars : list Z) : Prop :=
  Forall (fun c => ~ IsDigit c) chars.

Definition digit_value (c : Z) : Z :=
  c - 48.

Fixpoint decimal_value_acc (digits : list Z) (acc : Z) : Z :=
  match digits with
  | nil => acc
  | d :: ds => decimal_value_acc ds (10 * acc + digit_value d)
  end.

Definition decimal_value (digits : list Z) : Z :=
  decimal_value_acc digits 0.

Definition FruitDistributionInput
           (chars : list Z) (apples oranges : Z) : Prop :=
  exists prefix apple_digits middle orange_digits suffix,
    chars = prefix ++ apple_digits ++ middle ++ orange_digits ++ suffix /\
    NoDigits prefix /\
    NoDigits middle /\
    NoDigits suffix /\
    apple_digits <> nil /\
    orange_digits <> nil /\
    Forall IsDigit apple_digits /\
    Forall IsDigit orange_digits /\
    apples = decimal_value apple_digits /\
    oranges = decimal_value orange_digits.
