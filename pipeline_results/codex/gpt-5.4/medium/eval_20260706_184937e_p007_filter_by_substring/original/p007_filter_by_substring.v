Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Import ListNotations.

Open Scope Z_scope.

Require Import SimpleC.SL.SeparationLogic.
Require Import SimpleC.SL.ArrayLib.
Require Import SimpleC.SL.StringLib.

Fixpoint all_string_lengths_lt (strs : list (list Z)) : Prop :=
  match strs with
  | [] => True
  | s :: strs' => Zlength s < 2147483647 /\ all_string_lengths_lt strs'
  end.

Fixpoint store_string_cells (ptrs : list Z) (strs : list (list Z)) :=
  match ptrs, strs with
  | [], [] => CRules.emp
  | p :: ptrs', s :: strs' =>
      CRules.sepcon (CRules.store_string p s) (store_string_cells ptrs' strs')
  | _, _ => CRules.andp (CRules.coq_prop False) CRules.emp
  end.

Definition store_string_ptr_array
    (base : Z) (ptrs : list Z) (strs : list (list Z)) :=
  CRules.andp
      (CRules.coq_prop (Zlength ptrs = Zlength strs))
      (CRules.andp
          (CRules.coq_prop (all_string_lengths_lt strs))
          (CRules.sepcon
              (CRules.PtrArray.full base (Zlength ptrs) ptrs)
              (store_string_cells ptrs strs))).

Definition prefix_of (needle hay : list Z) : Prop :=
  exists suffix, hay = needle ++ suffix.

Definition substring_at (str sub : list Z) (k : Z) : Prop :=
  exists prefix suffix,
    0 <= k /\
    Zlength prefix = k /\
    str = prefix ++ suffix /\
    prefix_of sub suffix.

Definition contains_substring (str sub : list Z) : Prop :=
  exists k, 0 <= k /\ k <= Zlength str /\ substring_at str sub k.

Definition no_substring_before (str sub : list Z) (k : Z) : Prop :=
  forall k0, 0 <= k0 /\ k0 < k -> ~ substring_at str sub k0.

Definition strstr_result (str1 str2 : list Z) (ret s1 : Z) : Prop :=
  (ret = 0 /\
   forall k, 0 <= k /\ k <= Zlength str1 -> ~ substring_at str1 str2 k) \/
  exists k,
    0 <= k /\
    k <= Zlength str1 /\
    ret = s1 + k /\
    substring_at str1 str2 k /\
    no_substring_before str1 str2 k.

Fixpoint filter_by_substring_result
    (ptrs : list Z) (strs : list (list Z)) (sub : list Z)
    (out_ptrs : list Z) (out_strs : list (list Z)) : Prop :=
  match ptrs, strs with
  | [], [] => out_ptrs = [] /\ out_strs = []
  | p :: ptrs', s :: strs' =>
      (contains_substring s sub /\
       exists out_ptrs' out_strs',
         out_ptrs = p :: out_ptrs' /\
         out_strs = s :: out_strs' /\
         filter_by_substring_result ptrs' strs' sub out_ptrs' out_strs')
      \/
      (~ contains_substring s sub /\
       filter_by_substring_result ptrs' strs' sub out_ptrs out_strs)
  | _, _ => False
  end.
