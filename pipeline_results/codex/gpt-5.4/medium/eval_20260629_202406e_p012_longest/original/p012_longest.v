Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.

Import ListNotations.

Local Open Scope Z_scope.
Local Open Scope list_scope.

Definition row_well_formed_12 (row : list Z) : Prop :=
  0 < Zlength row /\
  Zlength row <= INT_MAX /\
  Znth (Zlength row - 1) row 0 = 0 /\
  (forall i, 0 <= i < Zlength row - 1 -> Znth i row 0 <> 0).

Definition rows_well_formed_12 (rows : list (list Z)) (n : Z) : Prop :=
  Zlength rows = n /\
  forall k,
    0 <= k < n ->
    row_well_formed_12 (Znth k rows nil).

Definition first_longest_index_12 (rows : list (list Z)) (i : Z) : Prop :=
  0 <= i < Zlength rows /\
  (forall j,
      0 <= j < Zlength rows ->
      Zlength (Znth j rows nil) <= Zlength (Znth i rows nil)) /\
  (forall j,
      0 <= j < i ->
      Zlength (Znth j rows nil) < Zlength (Znth i rows nil)).
