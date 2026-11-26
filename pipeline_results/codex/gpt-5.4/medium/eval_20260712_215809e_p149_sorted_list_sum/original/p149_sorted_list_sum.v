From Coq Require Import ZArith List Bool Sorting.Permutation Sorting.Sorted.
Require Import SimpleC.StdLib.string_lib.

Import ListNotations.
Local Open Scope Z_scope.

Definition even_length_string_149 (s : list Z) : bool :=
  Z.even (string_length s).

Fixpoint lex_le_149 (s1 s2 : list Z) : Prop :=
  match s1, s2 with
  | [], [] => True
  | [], _ :: _ => True
  | _ :: _, [] => False
  | x1 :: t1, x2 :: t2 => x1 < x2 \/ (x1 = x2 /\ lex_le_149 t1 t2)
  end.

Definition row_before_149 (s1 s2 : list Z) : Prop :=
  string_length s1 < string_length s2 \/
  (string_length s1 = string_length s2 /\ lex_le_149 s1 s2).

Definition sorted_list_sum_spec_149
    (input_rows output_rows : list (list Z)) : Prop :=
  Permutation output_rows (filter even_length_string_149 input_rows) /\
  StronglySorted row_before_149 output_rows.
