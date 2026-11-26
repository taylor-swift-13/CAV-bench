Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.Arith.PeanoNat.
Require Import SimpleC.StdLib.string_lib.

Import ListNotations.

Local Open Scope Z_scope.

Definition mercury_148 : list Z := [77; 101; 114; 99; 117; 114; 121].
Definition venus_148 : list Z := [86; 101; 110; 117; 115].
Definition earth_148 : list Z := [69; 97; 114; 116; 104].
Definition mars_148 : list Z := [77; 97; 114; 115].
Definition jupiter_148 : list Z := [74; 117; 112; 105; 116; 101; 114].
Definition saturn_148 : list Z := [83; 97; 116; 117; 114; 110].
Definition uranus_148 : list Z := [85; 114; 97; 110; 117; 115].
Definition neptune_148 : list Z := [78; 101; 112; 116; 117; 110; 101].

Definition planet_names_148 : list (list Z) :=
  [ mercury_148;
    venus_148;
    earth_148;
    mars_148;
    jupiter_148;
    saturn_148;
    uranus_148;
    neptune_148 ].

Fixpoint find_planet_index_from_148
  (i : nat) (target : list Z) (xs : list (list Z)) : option nat :=
  match xs with
  | [] => None
  | x :: xs' =>
      if list_eq_dec Z.eq_dec target x then
        Some i
      else
        find_planet_index_from_148 (S i) target xs'
  end.

Definition find_planet_index_148 (target : list Z) : option nat :=
  find_planet_index_from_148 0 target planet_names_148.

Definition between_planet_names_148 (p1 p2 : list Z) : list (list Z) :=
  match find_planet_index_148 p1, find_planet_index_148 p2 with
  | Some i, Some j =>
      let lo := Nat.min i j in
      let hi := Nat.max i j in
      firstn (hi - S lo) (skipn (S lo) planet_names_148)
  | _, _ => []
  end.

Definition planet_between_rows_148 (p1 p2 : list Z) : list (list Z) :=
  map c_string (between_planet_names_148 p1 p2).
