Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Numbers.DecimalString.

Import ListNotations.
Open Scope Z_scope.

Fixpoint string_to_Z_list (s : string) : list Z :=
  match s with
  | EmptyString => []
  | String ch tl => Z.of_nat (nat_of_ascii ch) :: string_to_Z_list tl
  end.

Definition render_nonneg_decimal (z : Z) : list Z :=
  string_to_Z_list (NilZero.string_of_int (Z.to_int z)).

Fixpoint string_sequence_chars_nat (k : nat) : list Z :=
  match k with
  | O => render_nonneg_decimal 0
  | S k' =>
      string_sequence_chars_nat k' ++ 32 :: render_nonneg_decimal (Z.of_nat (S k'))
  end.

Definition string_sequence_chars (n : Z) : list Z :=
  string_sequence_chars_nat (Z.to_nat n).
