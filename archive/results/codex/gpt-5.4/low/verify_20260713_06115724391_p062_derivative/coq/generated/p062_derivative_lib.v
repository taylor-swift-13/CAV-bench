Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import FloatLib.

Import ListNotations.
Local Open Scope Z_scope.

Fixpoint derivative_tail_from (i : Z) (xs : list fp32) : list fp32 :=
  match xs with
  | [] => []
  | x :: xs' => fp32_mul (Z_to_fp32 i) x :: derivative_tail_from (i + 1) xs'
  end.

Definition derivative_result (xs : list fp32) : list fp32 :=
  match xs with
  | [] => []
  | _ :: xs' => derivative_tail_from 1 xs'
  end.
