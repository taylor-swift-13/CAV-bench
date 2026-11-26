Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.Bool.Bool.

Import ListNotations.
Open Scope Z_scope.

Definition is_basic_vowel (c : Z) : bool :=
  Z.eqb c 97 ||
  Z.eqb c 101 ||
  Z.eqb c 105 ||
  Z.eqb c 111 ||
  Z.eqb c 117 ||
  Z.eqb c 65 ||
  Z.eqb c 69 ||
  Z.eqb c 73 ||
  Z.eqb c 79 ||
  Z.eqb c 85.

Definition is_terminal_y (c : Z) : bool :=
  Z.eqb c 121 || Z.eqb c 89.

Fixpoint count_basic_vowels (l : list Z) : Z :=
  match l with
  | [] => 0
  | x :: xs => (if is_basic_vowel x then 1 else 0) + count_basic_vowels xs
  end.

Definition ends_with_terminal_y (l : list Z) : Z :=
  match rev l with
  | [] => 0
  | x :: _ => if is_terminal_y x then 1 else 0
  end.

Definition vowels_count_spec (l : list Z) : Z :=
  count_basic_vowels l + ends_with_terminal_y l.
