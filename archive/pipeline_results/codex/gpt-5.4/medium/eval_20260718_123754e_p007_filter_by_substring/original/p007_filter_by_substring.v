Require Import Coq.Lists.List.
Require Import Coq.ZArith.ZArith.

Import ListNotations.
Open Scope Z_scope.

Definition CStringBody (row : list Z) : list Z :=
  firstn (Z.to_nat (Z.max 0 (Zlength row - 1))) row.

Definition ContainsSubstring (row needle : list Z) : Prop :=
  exists prefix suffix,
    CStringBody row = prefix ++ needle ++ suffix.

Inductive FilterBySubstringRows : list (list Z) -> list Z -> list (list Z) -> Prop :=
| filter_by_substring_nil :
    forall needle,
      FilterBySubstringRows [] needle []
| filter_by_substring_keep :
    forall row rows needle filtered,
      ContainsSubstring row needle ->
      FilterBySubstringRows rows needle filtered ->
      FilterBySubstringRows (row :: rows) needle (row :: filtered)
| filter_by_substring_skip :
    forall row rows needle filtered,
      ~ ContainsSubstring row needle ->
      FilterBySubstringRows rows needle filtered ->
      FilterBySubstringRows (row :: rows) needle filtered.
