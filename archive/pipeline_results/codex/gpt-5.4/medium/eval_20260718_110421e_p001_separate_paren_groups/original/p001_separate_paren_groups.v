Require Import Coq.Lists.List.
Require Import Coq.ZArith.ZArith.
Import ListNotations.
Open Scope Z_scope.

Definition lparen : Z := 40.
Definition rparen : Z := 41.
Definition space_char : Z := 32.

Fixpoint remove_spaces (s : list Z) : list Z :=
  match s with
  | [] => []
  | x :: xs =>
      if Z.eq_dec x space_char then remove_spaces xs else x :: remove_spaces xs
  end.

Definition row_of_group (g : list Z) : list Z := g ++ [0].

Inductive PrimitiveParenGroup : list Z -> Prop :=
| primitive_paren_group :
    forall inner rows,
      RowsForParenBlocks inner rows ->
      PrimitiveParenGroup (lparen :: inner ++ [rparen])

with RowsForParenBlocks : list Z -> list (list Z) -> Prop :=
| rows_for_paren_blocks_nil :
    RowsForParenBlocks [] []
| rows_for_paren_blocks_cons :
    forall g rest rows,
      PrimitiveParenGroup g ->
      RowsForParenBlocks rest rows ->
      RowsForParenBlocks (g ++ rest) (row_of_group g :: rows).

Definition SeparatedParenGroups (raw : list Z) (rows : list (list Z)) : Prop :=
  RowsForParenBlocks (remove_spaces raw) rows.

Definition RowsPrefix (prefix full : list (list Z)) : Prop :=
  exists suffix, full = prefix ++ suffix.
