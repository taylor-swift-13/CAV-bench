Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
From SimpleC.SL Require Import SeparationLogic.

Import CRules.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope sac.

Fixpoint all_prefixes_aux (acc s : list Z) : list (list Z) :=
  match s with
  | [] => []
  | x :: xs =>
      let acc' := acc ++ [x] in
      acc' :: all_prefixes_aux acc' xs
  end.

Definition all_prefixes_model (s : list Z) : list (list Z) :=
  all_prefixes_aux [] s.

Fixpoint store_prefix_strings (ptrs : list Z) (strs : list (list Z)) : Assertion :=
  match ptrs, strs with
  | [], [] => emp
  | p :: ptrs', s :: strs' =>
      store_string p s ** store_prefix_strings ptrs' strs'
  | _, _ => “ False ”
  end.

Definition store_all_prefixes (data : addr) (src : list Z) : Assertion :=
  exp (fun ptrs : list Z =>
    “ Zlength ptrs = Zlength src ” &&
    (PtrArray.full data (Zlength src) ptrs **
     store_prefix_strings ptrs (all_prefixes_model src))).
