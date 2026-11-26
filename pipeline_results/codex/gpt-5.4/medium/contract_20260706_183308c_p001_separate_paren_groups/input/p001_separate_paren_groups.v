Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import SimpleC.StdLib.string_lib.

Import ListNotations.

Local Open Scope Z_scope.

Fixpoint p001_strip_spaces (s : list Z) : list Z :=
  match s with
  | [] => []
  | c :: rest =>
      if Z.eq_dec c 32 then
        p001_strip_spaces rest
      else
        c :: p001_strip_spaces rest
  end.

Fixpoint p001_concat_groups (groups : list (list Z)) : list Z :=
  match groups with
  | [] => []
  | g :: rest => g ++ p001_concat_groups rest
  end.

Inductive p001_paren_word : list Z -> Prop :=
| p001_paren_word_nil :
    p001_paren_word []
| p001_paren_word_cons : forall g rest,
    p001_paren_group g ->
    p001_paren_word rest ->
    p001_paren_word (g ++ rest)
with p001_paren_group : list Z -> Prop :=
| p001_paren_group_wrap : forall inner,
    p001_paren_word inner ->
    p001_paren_group (40 :: inner ++ [41]).

Definition p001_input_groups (input : list Z) (groups : list (list Z)) : Prop :=
  p001_strip_spaces input = p001_concat_groups groups /\
  Forall p001_paren_group groups.

Fixpoint p001_rows_of_groups (groups : list (list Z)) : list (list Z) :=
  match groups with
  | [] => []
  | g :: rest => c_string g :: p001_rows_of_groups rest
  end.
