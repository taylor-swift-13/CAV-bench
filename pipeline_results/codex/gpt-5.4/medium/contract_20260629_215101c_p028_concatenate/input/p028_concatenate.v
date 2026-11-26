Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.

Import ListNotations.

Local Open Scope Z_scope.
Local Open Scope list_scope.

Fixpoint row_payload_28 (row : list Z) : list Z :=
  match row with
  | [] => []
  | [_] => []
  | ch :: rest => ch :: row_payload_28 rest
  end.

Fixpoint concatenate_rows_28 (rows : list (list Z)) : list Z :=
  match rows with
  | [] => []
  | row :: rest => row_payload_28 row ++ concatenate_rows_28 rest
  end.
