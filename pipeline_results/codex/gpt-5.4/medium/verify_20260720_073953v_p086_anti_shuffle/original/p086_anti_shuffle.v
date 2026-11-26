Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.Sorting.Permutation.
Require Import Coq.Sorting.Sorted.

Import ListNotations.
Open Scope Z_scope.

Definition Zlength {A} (l : list A) : Z := Z.of_nat (length l).

Definition sublist {A} (lo hi : Z) (l : list A) : list A :=
  firstn (Z.to_nat (Z.max 0 (hi - lo))) (skipn (Z.to_nat (Z.max 0 lo)) l).

Definition sorted_bytes (l : list Z) : Prop :=
  StronglySorted Z.le l.

Definition sort_char_array_spec (inp out : list Z) : Prop :=
  Zlength out = Zlength inp /\
  Permutation inp out /\
  sorted_bytes out.

Definition copy_char_array_spec
    (dst_l src_l : list Z) (off : Z) (out_l : list Z) : Prop :=
  out_l =
    app (sublist 0 off dst_l)
        (app src_l (sublist (off + Zlength src_l) (Zlength dst_l) dst_l)).

Definition word_fragment (w : list Z) : Prop :=
  w <> [] /\ Forall (fun c => c <> 32) w.

Definition word_boundary (rest : list Z) : Prop :=
  rest = [] \/ exists tail, rest = 32 :: tail.

Inductive anti_shuffle_spec : list Z -> list Z -> Prop :=
| anti_shuffle_nil :
    anti_shuffle_spec [] []
| anti_shuffle_space : forall rest rest_out,
    anti_shuffle_spec rest rest_out ->
    anti_shuffle_spec (32 :: rest) (32 :: rest_out)
| anti_shuffle_word : forall word sorted_word rest rest_out,
    word_fragment word ->
    word_boundary rest ->
    sort_char_array_spec word sorted_word ->
    anti_shuffle_spec rest rest_out ->
    anti_shuffle_spec (word ++ rest) (sorted_word ++ rest_out).
