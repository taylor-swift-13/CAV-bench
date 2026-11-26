Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import SimpleC.StdLib.string_lib.

Import ListNotations.

Local Open Scope Z_scope.
Local Open Scope list_scope.

Definition row_payload_z_95 (row : list Z) : list Z :=
  firstn (Z.to_nat (Zlength row - 1)) row.

Definition row_all_lower_z_95 (row : list Z) : Prop :=
  forall i,
    0 <= i < Zlength (row_payload_z_95 row) ->
    97 <= Znth i (row_payload_z_95 row) 0 <= 122.

Definition row_all_upper_z_95 (row : list Z) : Prop :=
  forall i,
    0 <= i < Zlength (row_payload_z_95 row) ->
    65 <= Znth i (row_payload_z_95 row) 0 <= 90.

Definition rows_all_lower_z_95 (rows : list (list Z)) : Prop :=
  forall k,
    0 <= k < Zlength rows ->
    row_all_lower_z_95 (Znth k rows nil).

Definition rows_all_upper_z_95 (rows : list (list Z)) : Prop :=
  forall k,
    0 <= k < Zlength rows ->
    row_all_upper_z_95 (Znth k rows nil).

Definition rows_have_uniform_case_z_95 (rows : list (list Z)) : Prop :=
  0 < Zlength rows /\ (rows_all_lower_z_95 rows \/ rows_all_upper_z_95 rows).

Definition rows_well_formed_95 (rows : list (list Z)) (n : Z) : Prop :=
  Zlength rows = n /\
  forall k,
    0 <= k < n ->
    let row := Znth k rows nil in
    let payload := row_payload_z_95 row in
    row = c_string payload /\
    valid_string payload /\
    string_length payload < INT_MAX.

Definition problem_95_spec_z (rows : list (list Z)) (ret : Z) : Prop :=
  (ret = 1 /\ rows_have_uniform_case_z_95 rows) \/
  (ret = 0 /\ ~ rows_have_uniform_case_z_95 rows).
