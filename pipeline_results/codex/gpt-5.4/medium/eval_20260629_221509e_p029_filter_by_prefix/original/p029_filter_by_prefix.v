Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
From SimpleC.SL Require Import SeparationLogic.

Import ListNotations.
Import naive_C_Rules.

Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope list.

Fixpoint string_rows_wf (rows : list (list Z)) : Prop :=
  match rows with
  | [] => True
  | row :: rows' =>
      valid_string row /\
      string_length row < Int.max_signed /\
      string_rows_wf rows'
  end.

Definition starts_with (prefix row : list Z) : Prop :=
  exists suffix, row = prefix ++ suffix.

Fixpoint pointed_strings (ptrs : list Z) (rows : list (list Z)) : Assertion :=
  match ptrs, rows with
  | [], [] => emp
  | ptr :: ptrs', row :: rows' =>
      store_string ptr row ** pointed_strings ptrs' rows'
  | _, _ => “ False ”
  end.

Definition string_ptr_array
    (base : Z) (ptrs : list Z) (rows : list (list Z)) : Assertion :=
  “ Zlength ptrs = Zlength rows ” &&
  (PtrArray.full base (Zlength ptrs) ptrs ** pointed_strings ptrs rows).

Definition prefix_equal_upto (str1 str2 : list Z) (n : Z) : Prop :=
  forall k,
    0 <= k < n ->
    Znth k (c_string str1) 0 = Znth k (c_string str2) 0.

Definition first_difference_at (str1 str2 : list Z) (k : Z) : Prop :=
  0 <= k /\
  (forall j,
      0 <= j < k ->
      Znth j (c_string str1) 0 = Znth j (c_string str2) 0) /\
  Znth k (c_string str1) 0 <> Znth k (c_string str2) 0.

Definition strncmp_result
    (str1 str2 : list Z) (n ret : Z) : Prop :=
  (n = 0 /\ ret = 0) \/
  (exists k,
      0 <= k < n /\
      first_difference_at str1 str2 k /\
      ret = Znth k (c_string str1) 0 - Znth k (c_string str2) 0) \/
  (0 < n /\ prefix_equal_upto str1 str2 n /\ ret = 0).

Inductive filter_by_prefix_result :
    list Z -> list (list Z) -> list Z -> list Z -> list (list Z) -> Prop :=
| filter_by_prefix_nil :
    forall prefix,
      filter_by_prefix_result [] [] prefix [] []
| filter_by_prefix_keep :
    forall ptr ptrs row rows prefix out_ptrs out_rows,
      starts_with prefix row ->
      filter_by_prefix_result ptrs rows prefix out_ptrs out_rows ->
      filter_by_prefix_result
        (ptr :: ptrs)
        (row :: rows)
        prefix
        (ptr :: out_ptrs)
        (row :: out_rows)
| filter_by_prefix_drop :
    forall ptr ptrs row rows prefix out_ptrs out_rows,
      ~ starts_with prefix row ->
      filter_by_prefix_result ptrs rows prefix out_ptrs out_rows ->
      filter_by_prefix_result
        (ptr :: ptrs)
        (row :: rows)
        prefix
        out_ptrs
        out_rows.

Inductive filter_by_prefix_rows_result :
    list (list Z) -> list Z -> list (list Z) -> Prop :=
| filter_by_prefix_rows_nil :
    forall prefix,
      filter_by_prefix_rows_result [] prefix []
| filter_by_prefix_rows_keep :
    forall row rows prefix out_rows,
      starts_with prefix row ->
      filter_by_prefix_rows_result rows prefix out_rows ->
      filter_by_prefix_rows_result
        (row :: rows)
        prefix
        (row :: out_rows)
| filter_by_prefix_rows_drop :
    forall row rows prefix out_rows,
      ~ starts_with prefix row ->
      filter_by_prefix_rows_result rows prefix out_rows ->
      filter_by_prefix_rows_result
        (row :: rows)
        prefix
        out_rows.

Definition filter_by_prefix_wrapper_result {A}
    (_ret : A) (ptrs : list Z) (rows : list (list Z)) (prefix : list Z) : Prop :=
  exists out_ptrs out_rows,
    filter_by_prefix_result ptrs rows prefix out_ptrs out_rows.
