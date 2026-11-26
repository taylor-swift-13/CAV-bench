Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.

Import ListNotations.
Open Scope Z_scope.

Fixpoint count_non_space_char (s : list Z) (ch : Z) : Z :=
  match s with
  | [] => 0
  | x :: xs =>
      (if Z.eq_dec x 32
       then 0
       else if Z.eq_dec x ch then 1 else 0) + count_non_space_char xs ch
  end.

Definition space_or_lowercase_char (x : Z) : Prop :=
  x = 32 \/ (97 <= x <= 122).

Definition space_or_lowercase_string (s : list Z) : Prop :=
  Forall space_or_lowercase_char s.

Definition histogram_selected_char (s : list Z) (ch : Z) : Prop :=
  97 <= ch <= 122 /\
  0 < count_non_space_char s ch /\
  (forall ch', 97 <= ch' <= 122 -> count_non_space_char s ch' <= count_non_space_char s ch).

Definition histogram_result
    (s : list Z) (keys_l values_l : list Z) (size : Z) : Prop :=
  0 <= size <= 26 /\
  length keys_l = 256%nat /\
  length values_l = 256%nat /\
  (forall i,
      (i < Z.to_nat size)%nat ->
      let ch := nth i keys_l 0 in
      histogram_selected_char s ch /\
      nth i values_l 0 = count_non_space_char s ch) /\
  (forall i j,
      (i < j < Z.to_nat size)%nat ->
      nth i keys_l 0 < nth j keys_l 0) /\
  (forall ch,
      97 <= ch <= 122 ->
      ((exists i, (i < Z.to_nat size)%nat /\ nth i keys_l 0 = ch) <->
       histogram_selected_char s ch)).
