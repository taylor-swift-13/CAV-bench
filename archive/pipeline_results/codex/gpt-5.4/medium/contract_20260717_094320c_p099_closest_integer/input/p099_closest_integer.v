Require Import ZArith Uint63 Floats.PrimFloat.
Require Import List.

Import ListNotations.
Open Scope Z_scope.
Open Scope float_scope.

Definition float_of_Z (z : Z) : float :=
  if (z <? 0)%Z then - (of_uint63 (of_Z (- z))) else of_uint63 (of_Z z).

Definition ascii_zero : Z := 48.
Definition ascii_nine : Z := 57.
Definition ascii_minus : Z := 45.
Definition ascii_dot : Z := 46.

Definition digit_code (c : Z) : Prop :=
  ascii_zero <= c /\ c <= ascii_nine.

Fixpoint digits_value_acc (acc : Z) (ds : list Z) : Z :=
  match ds with
  | [] => acc
  | d :: tl => digits_value_acc (10 * acc + (d - ascii_zero)) tl
  end.

Definition digits_value (ds : list Z) : Z :=
  digits_value_acc 0 ds.

Fixpoint pow10_nat (n : nat) : Z :=
  match n with
  | O => 1
  | S n' => 10 * pow10_nat n'
  end.

Definition valid_digit_list (ds : list Z) : Prop :=
  ds <> [] /\ Forall digit_code ds.

Inductive p099_decimal_parts : list Z -> bool -> list Z -> list Z -> Prop :=
| p099_parts_pos_int :
    forall whole,
      valid_digit_list whole ->
      p099_decimal_parts whole false whole []
| p099_parts_pos_frac :
    forall whole frac,
      valid_digit_list whole ->
      Forall digit_code frac ->
      p099_decimal_parts (whole ++ [ascii_dot] ++ frac) false whole frac
| p099_parts_neg_int :
    forall whole,
      valid_digit_list whole ->
      p099_decimal_parts (ascii_minus :: whole) true whole []
| p099_parts_neg_frac :
    forall whole frac,
      valid_digit_list whole ->
      Forall digit_code frac ->
      p099_decimal_parts ((ascii_minus :: whole) ++ [ascii_dot] ++ frac) true whole frac.

Definition decimal_float_of_parts (neg : bool) (whole frac : list Z) : float :=
  let whole_fp := float_of_Z (digits_value whole) in
  let frac_fp := float_of_Z (digits_value frac) in
  let scale_fp := float_of_Z (pow10_nat (length frac)) in
  let mag := whole_fp + (frac_fp / scale_fp) in
  if neg then - mag else mag.

Definition he_strtod_spec (l : list Z) (x : float) : Prop :=
  exists neg whole frac,
    p099_decimal_parts l neg whole frac /\
    x = decimal_float_of_parts neg whole frac.

Definition float_distance (x y : float) : float :=
  abs (x - y).

Definition rounded_closest_tie_away (x : float) (r z : Z) : Prop :=
  let dr := float_distance x (float_of_Z r) in
  let dz := float_distance x (float_of_Z z) in
  (dr <? dz)%float = true \/
  ((dr =? dz)%float = true /\ Z.abs r >= Z.abs z).

Definition he_round_spec (x : float) (r : Z) : Prop :=
  is_finite x = true /\
  forall z : Z, rounded_closest_tie_away x r z.

Definition p099_closest_integer_spec (l : list Z) (r : Z) : Prop :=
  exists neg whole frac,
    p099_decimal_parts l neg whole frac /\
    he_round_spec (decimal_float_of_parts neg whole frac) r.
