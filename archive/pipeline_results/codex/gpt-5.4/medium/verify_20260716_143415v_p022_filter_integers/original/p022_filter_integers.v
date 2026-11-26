Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.

Import ListNotations.
Local Open Scope Z_scope.

Definition valid_type_tag (tag : Z) : Prop :=
  0 <= tag /\ tag <= 2.

Definition valid_py_cell (cell : Z * Z) : Prop :=
  valid_type_tag (fst cell).

Fixpoint encode_cells (cells : list (Z * Z)) : list Z :=
  match cells with
  | [] => []
  | (ty, payload) :: rest => ty :: payload :: encode_cells rest
  end.

Definition integer_cell (cell : Z * Z) : bool :=
  if Z.eq_dec (fst cell) 0 then true else false.

Definition integer_payloads (cells : list (Z * Z)) : list Z :=
  map snd (filter integer_cell cells).

Definition EncodedPyValues (flat : list Z) : Prop :=
  exists cells,
    flat = encode_cells cells /\
    Forall valid_py_cell cells.

Definition FilterIntegersFlat (flat out : list Z) : Prop :=
  exists cells,
    flat = encode_cells cells /\
    Forall valid_py_cell cells /\
    out = integer_payloads cells.
