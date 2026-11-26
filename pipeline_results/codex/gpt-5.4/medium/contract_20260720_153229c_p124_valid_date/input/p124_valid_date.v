Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.

Import ListNotations.
Open Scope Z_scope.

Definition ascii_is_digit (c : Z) : Prop :=
  48 <= c <= 57.

Definition digit_value (c : Z) : Z :=
  c - 48.

Definition valid_month_day (month day : Z) : Prop :=
  1 <= month <= 12 /\
  1 <= day <= 31 /\
  (day = 31 -> month <> 2 /\ month <> 4 /\ month <> 6 /\ month <> 9 /\ month <> 11) /\
  (day = 30 -> month <> 2).

Definition valid_date_string (l : list Z) : Prop :=
  match l with
  | [m0; m1; dash0; d0; d1; dash1; y0; y1; y2; y3] =>
      ascii_is_digit m0 /\
      ascii_is_digit m1 /\
      dash0 = 45 /\
      ascii_is_digit d0 /\
      ascii_is_digit d1 /\
      dash1 = 45 /\
      ascii_is_digit y0 /\
      ascii_is_digit y1 /\
      ascii_is_digit y2 /\
      ascii_is_digit y3 /\
      valid_month_day
        (10 * digit_value m0 + digit_value m1)
        (10 * digit_value d0 + digit_value d1)
  | _ => False
  end.

Definition valid_date_result (l : list Z) (ret : Z) : Prop :=
  (valid_date_string l /\ ret = 1) \/
  (~ valid_date_string l /\ ret = 0).
