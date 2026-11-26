From Coq Require Import Floats ZArith Lists.List.

Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope float_scope.

Definition fp32 := float.

Fixpoint fp32_list_sum (l : list fp32) : fp32 :=
  match l with
  | [] => zero
  | x :: xs => (x + fp32_list_sum xs)%float
  end.

Definition fp32_of_Z (z : Z) : fp32 :=
  of_uint63 (Uint63.of_Z z).

Fixpoint fp32_abs_dev_sum (avg : fp32) (l : list fp32) : fp32 :=
  match l with
  | [] => zero
  | x :: xs => (abs (x - avg) + fp32_abs_dev_sum avg xs)%float
  end.

Definition mean_absolute_deviation_value (l : list fp32) : fp32 :=
  match l with
  | [] => zero
  | _ =>
      let n := fp32_of_Z (Z.of_nat (length l)) in
      let avg := (fp32_list_sum l / n)%float in
      (fp32_abs_dev_sum avg l / n)%float
  end.

Definition mean_absolute_deviation_spec (ret : fp32) (l : list fp32) : Prop :=
  0 < Z.of_nat (length l) /\
  ret = mean_absolute_deviation_value l.
