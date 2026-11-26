Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import SimpleC.SL.SeparationLogic.

Import ListNotations.
Import CRules.

Local Open Scope Z_scope.
Local Open Scope sac.

Definition StartsWith (s prefix : list Z) : Prop :=
  Zlength prefix <= Zlength s /\
  sublist 0 (Zlength prefix) s = prefix.

Definition NotStartsWith (s prefix : list Z) : Prop :=
  ~ StartsWith s prefix.

Fixpoint StringPool (ptrs : list Z) (strs : list (list Z)) : Assertion :=
  match ptrs with
  | nil =>
      emp
  | p :: ptrs' =>
      match strs with
      | nil =>
          emp
      | s :: strs' =>
          store_string p s ** StringPool ptrs' strs'
      end
  end.

Inductive FilteredPtrsByPrefix :
  list Z -> list (list Z) -> list Z -> list Z -> Prop :=
| FilteredPtrsByPrefix_nil :
    forall prefix,
      FilteredPtrsByPrefix nil nil prefix nil
| FilteredPtrsByPrefix_hit :
    forall p ptrs s strs prefix out_ptrs,
      StartsWith s prefix ->
      FilteredPtrsByPrefix ptrs strs prefix out_ptrs ->
      FilteredPtrsByPrefix (p :: ptrs) (s :: strs) prefix (p :: out_ptrs)
| FilteredPtrsByPrefix_miss :
    forall p ptrs s strs prefix out_ptrs,
      NotStartsWith s prefix ->
      FilteredPtrsByPrefix ptrs strs prefix out_ptrs ->
      FilteredPtrsByPrefix (p :: ptrs) (s :: strs) prefix out_ptrs.
