Require Import Coq.Lists.List.
Require Import Coq.Sorting.Permutation.
Require Import Coq.ZArith.ZArith.

Import ListNotations.
Open Scope Z_scope.

Definition zlength {A} (l : list A) : Z :=
  Z.of_nat (length l).

Definition znth (i : Z) (l : list Z) : Z :=
  nth (Z.to_nat i) l 0.

Fixpoint increasing (l : list Z) : Prop :=
  match l with
  | [] => True
  | x :: xs =>
      match xs with
      | [] => True
      | y :: _ => x <= y /\ increasing xs
      end
  end.

Fixpoint decreasing (l : list Z) : Prop :=
  match l with
  | [] => True
  | x :: xs =>
      match xs with
      | [] => True
      | y :: _ => y <= x /\ decreasing xs
      end
  end.

Definition sorted_dir (ascending : Z) (l : list Z) : Prop :=
  (ascending = 0 -> decreasing l) /\
  (ascending <> 0 -> increasing l).

Fixpoint take_z (n : Z) (l : list Z) : list Z :=
  match l with
  | [] => []
  | x :: xs =>
      if Z.leb n 0 then []
      else x :: take_z (n - 1) xs
  end.

Fixpoint drop_z (n : Z) (l : list Z) : list Z :=
  match l with
  | [] => []
  | x :: xs =>
      if Z.leb n 0 then x :: xs
      else drop_z (n - 1) xs
  end.

Definition sort_int_array_spec
    (l : list Z) (size : Z) (ascending : Z) (out_l : list Z) : Prop :=
  zlength out_l = zlength l /\
  exists prefix suffix prefix_out,
    l = prefix ++ suffix /\
    zlength prefix = size /\
    out_l = prefix_out ++ suffix /\
    Permutation prefix prefix_out /\
    sorted_dir ascending prefix_out.

Fixpoint third_values_from (idx : Z) (l : list Z) : list Z :=
  match l with
  | [] => []
  | x :: xs =>
      if Z.eqb (Z.rem idx 3) 0
      then x :: third_values_from (idx + 1) xs
      else third_values_from (idx + 1) xs
  end.

Definition third_values (l : list Z) : list Z :=
  third_values_from 0 l.

Definition same_non_third_positions (inp out : list Z) : Prop :=
  forall i,
    0 <= i < zlength inp ->
    Z.rem i 3 <> 0 ->
    znth i out = znth i inp.

Definition p033_sort_third_spec (inp out : list Z) : Prop :=
  zlength out = zlength inp /\
  same_non_third_positions inp out /\
  Permutation (third_values inp) (third_values out) /\
  increasing (third_values out).
