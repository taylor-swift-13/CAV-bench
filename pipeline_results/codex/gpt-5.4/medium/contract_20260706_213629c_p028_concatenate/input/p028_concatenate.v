Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.

Import ListNotations.
Open Scope Z_scope.

Fixpoint all_ascii (bytes : list Z) : Prop :=
  match bytes with
  | [] => True
  | x :: xs => 0 <= x < 128 /\ all_ascii xs
  end.

Fixpoint no_zero (bytes : list Z) : Prop :=
  match bytes with
  | [] => True
  | x :: xs => x <> 0 /\ no_zero xs
  end.

Fixpoint cstring_payload (row : list Z) : list Z :=
  match row with
  | [] => []
  | [_] => []
  | x :: xs => x :: cstring_payload xs
  end.

Definition valid_cstring_bytes (row : list Z) : Prop :=
  row = cstring_payload row ++ [0] /\
  all_ascii (cstring_payload row) /\
  no_zero (cstring_payload row).

Fixpoint concat_cstring_rows (rows : list (list Z)) : list Z :=
  match rows with
  | [] => []
  | row :: rest => cstring_payload row ++ concat_cstring_rows rest
  end.
