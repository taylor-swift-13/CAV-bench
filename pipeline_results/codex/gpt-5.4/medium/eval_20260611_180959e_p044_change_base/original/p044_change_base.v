Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.

Import ListNotations.
Open Scope Z_scope.

Fixpoint base_chars_value (base : Z) (digits : list Z) : Z :=
  match digits with
  | [] => 0
  | d :: tl => (d - 48) * Z.pow base (Z.of_nat (length tl)) + base_chars_value base tl
  end.

Definition base_digit_chars (base : Z) (digits : list Z) : Prop :=
  Forall (fun d => 48 <= d < 48 + base) digits.

Definition no_leading_zero (digits : list Z) : Prop :=
  match digits with
  | [] => False
  | d :: _ => d <> 48
  end.

Definition p044_change_base_spec (x base : Z) (digits : list Z) : Prop :=
  base_digit_chars base digits /\
  base_chars_value base digits = x /\
  (x = 0 -> digits = [48]) /\
  (x > 0 -> no_leading_zero digits).
