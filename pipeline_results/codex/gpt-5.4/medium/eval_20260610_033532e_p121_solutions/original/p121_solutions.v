Require Import List ZArith.
Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
From SimpleC.SL Require Import Mem SeparationLogic.

Import ListNotations.
Open Scope Z_scope.

Definition odd_at_even_index (l : list Z) (i : Z) : Z :=
  if Z.eqb (Z.rem (Znth i l 0) 2) 1 then Znth i l 0 else 0.

Definition even_index_prefix (n : Z) : list Z :=
  map (fun k => 2 * Z.of_nat k) (seq 0 (Z.to_nat n)).

Definition even_position_odd_sum (l : list Z) : Z :=
  fold_left Z.add (map (odd_at_even_index l) (even_index_prefix ((Zlength l + 1) / 2))) 0.

Definition problem_121_spec (l : list Z) (ret : Z) : Prop :=
  ret = even_position_odd_sum l.

Definition list_int_range (l : list Z) : Prop :=
  forall i, 0 <= i < Zlength l -> INT_MIN <= Znth i l 0 <= INT_MAX.

Definition prefix_even_position_odd_sum (l : list Z) (n : Z) : Z :=
  fold_left Z.add (map (odd_at_even_index l) (even_index_prefix n)) 0.

Definition even_position_odd_sum_int_range (l : list Z) (n : Z) : Prop :=
  forall i,
    0 <= i <= n ->
    INT_MIN <= prefix_even_position_odd_sum l i <= INT_MAX.
