Require Import Coq.Lists.List.
Require Import Coq.ZArith.ZArith.

Import ListNotations.
Open Scope Z_scope.

Definition zlength {A} (l : list A) : Z := Z.of_nat (length l).

Definition ascii_digit (c : Z) : Prop := 48 <= c < 58.

Fixpoint decimal_chars_value (s : list Z) : Z :=
  match s with
  | [] => 0
  | c :: t => (c - 48) * 10 ^ zlength t + decimal_chars_value t
  end.

Definition DecimalCharsOfNonneg (x : Z) (s : list Z) : Prop :=
  0 <= x /\
  Forall ascii_digit s /\
  1 <= zlength s /\
  decimal_chars_value s = x /\
  (s = [48] \/ hd 0 s <> 48).

Definition takeZ {A} (n : Z) (l : list A) : list A :=
  firstn (Z.to_nat n) l.

Definition dropZ {A} (n : Z) (l : list A) : list A :=
  skipn (Z.to_nat n) l.

Definition rotate_right_chars (s : list Z) (shift : Z) : list Z :=
  let n := zlength s in
  let cut := n - shift in
  dropZ cut s ++ takeZ cut s.

Definition CircularShiftString (x shift : Z) (out : list Z) : Prop :=
  0 <= shift /\
  exists digits,
    DecimalCharsOfNonneg x digits /\
    out =
      if Z_lt_dec (zlength digits) shift
      then rev digits
      else rotate_right_chars digits shift.
