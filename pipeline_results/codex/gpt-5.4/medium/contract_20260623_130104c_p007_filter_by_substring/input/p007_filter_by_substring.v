Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import SimpleC.SL.SeparationLogic.

Import CRules.
Import ListNotations.

Local Open Scope Z_scope.
Local Open Scope sac.

Definition ContainsSubstring (haystack needle : list Z) : Prop :=
  exists start,
    0 <= start /\
    start + Zlength needle <= Zlength haystack /\
    sublist start (start + Zlength needle) haystack = needle.

Definition NotContainsSubstring (haystack needle : list Z) : Prop :=
  ~ ContainsSubstring haystack needle.

Fixpoint StringPool (ptrs : list Z) (strs : list (list Z)) : Assertion :=
  match ptrs with
  | [] => emp
  | p :: ptrs' =>
      match strs with
      | [] => emp
      | s :: strs' => store_string p s ** StringPool ptrs' strs'
      end
  end.

Inductive FilteredPtrsBySubstring :
  list Z -> list (list Z) -> list Z -> list Z -> Prop :=
| FilteredPtrs_nil :
    forall needle,
      FilteredPtrsBySubstring [] [] needle []
| FilteredPtrs_hit :
    forall p ptrs s strs needle out_ptrs,
      ContainsSubstring s needle ->
      FilteredPtrsBySubstring ptrs strs needle out_ptrs ->
      FilteredPtrsBySubstring (p :: ptrs) (s :: strs) needle (p :: out_ptrs)
| FilteredPtrs_miss :
    forall p ptrs s strs needle out_ptrs,
      NotContainsSubstring s needle ->
      FilteredPtrsBySubstring ptrs strs needle out_ptrs ->
      FilteredPtrsBySubstring (p :: ptrs) (s :: strs) needle out_ptrs.
