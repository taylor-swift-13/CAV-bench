Require Import Coq.Lists.List.
Require Import Coq.ZArith.ZArith.

Import ListNotations.
Local Open Scope Z_scope.

Definition Zlength_local {A} (xs : list A) : Z :=
  Z.of_nat (length xs).

Definition Znth_local {A} (i : Z) (xs : list A) (d : A) : A :=
  nth (Z.to_nat i) xs d.

Definition py_tag_at (raw : list Z) (idx : Z) : Z :=
  Znth_local (2 * idx) raw 0.

Definition py_int_at (raw : list Z) (idx : Z) : Z :=
  Znth_local (2 * idx + 1) raw 0.

Fixpoint filter_integer_words_nat (raw : list Z) (n : nat) : list Z :=
  match n with
  | O => []
  | S n' =>
      let out := filter_integer_words_nat raw n' in
      if Z.eqb (py_tag_at raw (Z.of_nat n')) 0
      then out ++ [py_int_at raw (Z.of_nat n')]
      else out
  end.

Definition FilteredIntegers (raw : list Z) (count : Z) (out : list Z) : Prop :=
  0 <= count /\
  Zlength_local raw = 2 * count /\
  out = filter_integer_words_nat raw (Z.to_nat count).
