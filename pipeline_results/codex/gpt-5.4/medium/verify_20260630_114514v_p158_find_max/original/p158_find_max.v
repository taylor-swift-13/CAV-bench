Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import SimpleC.StdLib.string_lib.

Import ListNotations.
Import naive_C_Rules.

Local Open Scope Z_scope.
Local Open Scope sac.

Fixpoint string_cells_158 (ptrs : list Z) (strs : list (list Z)) : Assertion :=
  match ptrs, strs with
  | p :: ptrs', s :: strs' =>
      store_string p s ** string_cells_158 ptrs' strs'
  | _, _ => emp
  end.

Definition unique_char_count_158 (s : list Z) : Z :=
  Zlength (nodup Z.eq_dec s).

Definition lexicographically_first_158 (candidate other : list Z) : Prop :=
  exists cmp, strcmp_result candidate other cmp /\ cmp <= 0.

Definition better_or_equal_158 (candidate other : list Z) : Prop :=
  unique_char_count_158 other < unique_char_count_158 candidate \/
  (unique_char_count_158 other = unique_char_count_158 candidate /\
   lexicographically_first_158 candidate other).

Definition best_index_158 (strs : list (list Z)) (idx : Z) : Prop :=
  0 <= idx < Zlength strs /\
  forall k,
    0 <= k < Zlength strs ->
    better_or_equal_158 (Znth idx strs nil) (Znth k strs nil).
