Require Import Coq.Lists.List.
Require Import Coq.ZArith.ZArith.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass.
From SimpleC.SL Require Import Mem SeparationLogic.

Import ListNotations.
Open Scope Z_scope.

Fixpoint zlength_fp32_list (l : list fp32) : Z :=
  match l with
  | [] => 0
  | _ :: tl => 1 + zlength_fp32_list tl
  end.

Definition fp32_zero : fp32 := Z_to_fp32 0.

Fixpoint fp32_sum_fold (acc : fp32) (l : list fp32) : fp32 :=
  match l with
  | [] => acc
  | x :: tl => fp32_sum_fold (fp32_add acc x) tl
  end.

Definition fp32_sum (l : list fp32) : fp32 := fp32_sum_fold fp32_zero l.

Fixpoint fp32_sum_fold_finite (acc : fp32) (l : list fp32) : Prop :=
  match l with
  | [] => fp32_isFinite acc
  | x :: tl =>
      fp32_isFinite acc /\
      fp32_isFinite x /\
      fp32_isFinite (fp32_add acc x) /\
      fp32_sum_fold_finite (fp32_add acc x) tl
  end.

Definition fp32_abs_diff_rel (x avg d : fp32) : Prop :=
  (fp32_lt x avg /\ d = fp32_sub avg x /\ fp32_isFinite d) \/
  (fp32_ge x avg /\ d = fp32_sub x avg /\ fp32_isFinite d).

Inductive fp32_abs_diff_list : list fp32 -> fp32 -> list fp32 -> Prop :=
| fp32_abs_diff_list_nil :
    forall avg,
      fp32_abs_diff_list [] avg []
| fp32_abs_diff_list_cons :
    forall x xs avg d ds,
      fp32_abs_diff_rel x avg d ->
      fp32_abs_diff_list xs avg ds ->
      fp32_abs_diff_list (x :: xs) avg (d :: ds).

Definition mean_of_list (l : list fp32) : fp32 :=
  fp32_div (fp32_sum l) (Z_to_fp32 (zlength_fp32_list l)).

Definition mad_safe_input (l : list fp32) (n : Z) : Prop :=
  0 < n /\
  zlength_fp32_list l = n /\
  n <= 16777216 /\
  Forall fp32_isFinite l /\
  fp32_sum_fold_finite fp32_zero l /\
  fp32_ne (Z_to_fp32 n) fp32_zero /\
  fp32_isFinite (mean_of_list l) /\
  exists devs,
    fp32_abs_diff_list l (mean_of_list l) devs /\
    fp32_sum_fold_finite fp32_zero devs /\
    fp32_isFinite (fp32_div (fp32_sum devs) (Z_to_fp32 n)).

Definition mean_absolute_deviation_spec (l : list fp32) (ret : fp32) : Prop :=
  exists devs,
    fp32_abs_diff_list l (mean_of_list l) devs /\
    ret = fp32_div (fp32_sum devs) (Z_to_fp32 (zlength_fp32_list l)).
