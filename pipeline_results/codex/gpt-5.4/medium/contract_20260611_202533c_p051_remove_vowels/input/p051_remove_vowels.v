Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.Bool.Bool.

Import ListNotations.
Open Scope Z_scope.

Definition is_vowelb (c : Z) : bool :=
  (Z.eqb c 65) ||
  (Z.eqb c 69) ||
  (Z.eqb c 73) ||
  (Z.eqb c 79) ||
  (Z.eqb c 85) ||
  (Z.eqb c 97) ||
  (Z.eqb c 101) ||
  (Z.eqb c 105) ||
  (Z.eqb c 111) ||
  (Z.eqb c 117).

Fixpoint remove_vowels_chars (l : list Z) : list Z :=
  match l with
  | [] => []
  | x :: xs =>
      if is_vowelb x then remove_vowels_chars xs else x :: remove_vowels_chars xs
  end.

Definition problem_51_spec (input output : list Z) : Prop :=
  output = remove_vowels_chars input.
