Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import p029_filter_by_prefix.

Import ListNotations.
Local Open Scope Z_scope.

Definition filter_prefix_output_heap_29
    (data : Z) (output_size : Z) (strings_size : Z) (output_ptrs : list Z) : Assertion :=
  PtrArray::seg(data, 0, output_size, output_ptrs) **
  PtrArray::undef_seg(data, output_size, strings_size).

Definition filter_prefix_current_row_heap_29
    (strings : Z) (strings_size : Z) (rows : list (list Z)) (k : Z) : Assertion :=
  exists row_ptr,
    CharPtrArray2::missing_i(strings, strings_size, k, row_ptr, rows) **
    data_at(strings + (k * sizeof(char *)), char *, row_ptr) **
    store_string(row_ptr, row_payload_z_29(Znth k rows nil)).
