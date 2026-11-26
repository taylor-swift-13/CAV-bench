Require Import List ZArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.

Import ListNotations.
Open Scope Z_scope.

Definition he_abs_spec (x r : Z) : Prop :=
  r = Z.abs x.

Definition he_sign (x : Z) : Z :=
  if x <? 0 then -1 else if x =? 0 then 0 else 1.

Fixpoint he_sum_abs (l : list Z) : Z :=
  match l with
  | [] => 0
  | x :: xs => Z.abs x + he_sum_abs xs
  end.

Fixpoint he_sign_product (l : list Z) : Z :=
  match l with
  | [] => 1
  | x :: xs => he_sign x * he_sign_product xs
  end.

Fixpoint prefix_prod_signs_safe_aux (acc : Z) (l : list Z) : Prop :=
  match l with
  | [] => 0 <= acc <= INT_MAX
  | x :: xs =>
      INT_MIN < x <= INT_MAX /\
      0 <= acc <= INT_MAX /\
      0 <= acc + Z.abs x <= INT_MAX /\
      prefix_prod_signs_safe_aux (acc + Z.abs x) xs
  end.

Definition problem_128_pre (l : list Z) : Prop :=
  prefix_prod_signs_safe_aux 0 l.

Definition problem_128_spec (l : list Z) (r : Z) : Prop :=
  (l = nil /\ r = -32768) \/
  (l <> nil /\ r = he_sum_abs l * he_sign_product l).
