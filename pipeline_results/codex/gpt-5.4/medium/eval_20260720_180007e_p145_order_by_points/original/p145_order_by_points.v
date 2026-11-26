From Coq Require Import ZArith Lists.List Sorting.Permutation.

Import ListNotations.
Open Scope Z_scope.

Definition he_abs_spec (x r : Z) : Prop :=
  r = Z.abs x.

Definition p145_zlength {A} (xs : list A) : Z :=
  Z.of_nat (length xs).

Definition p145_znth {A} (i : Z) (xs : list A) (d : A) : A :=
  nth (Z.to_nat i) xs d.

Fixpoint p145_tag_with_index_from (i : Z) (xs : list Z) : list (Z * Z) :=
  match xs with
  | [] => []
  | x :: xs' => (x, i) :: p145_tag_with_index_from (i + 1) xs'
  end.

Fixpoint p145_values (xs : list (Z * Z)) : list Z :=
  match xs with
  | [] => []
  | (x, _) :: xs' => x :: p145_values xs'
  end.

Fixpoint p145_digit_sum_fuel (fuel : nat) (n : Z) : Z :=
  match fuel with
  | O => 0
  | S fuel' =>
      if n <? 10 then n else Z.rem n 10 + p145_digit_sum_fuel fuel' (Z.div n 10)
  end.

Definition p145_digit_sum_nonneg (n : Z) : Z :=
  let m := Z.max 0 n in
  p145_digit_sum_fuel (S (Z.to_nat m)) m.

Fixpoint p145_msd_fuel (fuel : nat) (n : Z) : Z :=
  match fuel with
  | O => 0
  | S fuel' =>
      if n <? 10 then n else p145_msd_fuel fuel' (Z.div n 10)
  end.

Definition p145_msd_nonneg (n : Z) : Z :=
  let m := Z.max 0 n in
  p145_msd_fuel (S (Z.to_nat m)) m.

Definition p145_signed_digit_score (x : Z) : Z :=
  let a := Z.abs x in
  if x <? 0
  then p145_digit_sum_nonneg a - 2 * p145_msd_nonneg a
  else p145_digit_sum_nonneg a.

Definition p145_tag_le (a b : Z * Z) : Prop :=
  let '(x, i) := a in
  let '(y, j) := b in
  p145_signed_digit_score x < p145_signed_digit_score y \/
  (p145_signed_digit_score x = p145_signed_digit_score y /\ i <= j).

Definition p145_sorted_tagged (xs : list (Z * Z)) : Prop :=
  forall i j,
    0 <= i /\ i <= j /\ j < p145_zlength xs ->
    p145_tag_le (p145_znth i xs (0, 0)) (p145_znth j xs (0, 0)).

Definition p145_order_by_points_output_spec (inp out : list Z) : Prop :=
  exists tagged_out,
    p145_zlength tagged_out = p145_zlength inp /\
    Permutation tagged_out (p145_tag_with_index_from 0 inp) /\
    p145_sorted_tagged tagged_out /\
    out = p145_values tagged_out.
