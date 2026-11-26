Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import SimpleC.StdLib.string_lib.

Import ListNotations.

Local Open Scope Z_scope.
Local Open Scope list_scope.

Definition row_payload_z_12 (row : list Z) : list Z :=
  firstn (Z.to_nat (Zlength row - 1)) row.

Definition row_len_z_12 (row : list Z) : Z :=
  string_length (row_payload_z_12 row).

Definition rows_well_formed_12 (rows : list (list Z)) (n : Z) : Prop :=
  Zlength rows = n /\
  forall k,
    0 <= k < n ->
    let row := Znth k rows nil in
    let payload := row_payload_z_12 row in
    row = c_string payload /\
    valid_string payload /\
    string_length payload < INT_MAX.

Definition problem_12_spec_none_z (rows : list (list Z)) : Prop :=
  Zlength rows = 0.

Definition problem_12_spec_some_z (rows : list (list Z)) (best_idx : Z) : Prop :=
  0 <= best_idx < Zlength rows /\
  (forall j,
    0 <= j < Zlength rows ->
    row_len_z_12 (Znth j rows nil) <= row_len_z_12 (Znth best_idx rows nil)) /\
  (forall j,
    0 <= j < best_idx ->
    row_len_z_12 (Znth j rows nil) < row_len_z_12 (Znth best_idx rows nil)).
