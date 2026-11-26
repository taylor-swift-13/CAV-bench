Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.

Import ListNotations.

Local Open Scope Z_scope.
Local Open Scope string_scope.

Fixpoint list_ascii_of_string (s : string) : list ascii :=
  match s with
  | EmptyString => []
  | String c s' => c :: list_ascii_of_string s'
  end.

Fixpoint string_of_list_ascii (l : list ascii) : string :=
  match l with
  | [] => EmptyString
  | c :: l' => String c (string_of_list_ascii l')
  end.

Definition ascii_of_Z (z : Z) : ascii :=
  ascii_of_nat (Z.to_nat z).

Definition string_of_list (l : list Z) : string :=
  string_of_list_ascii (map ascii_of_Z l).

Fixpoint prefix (pre s : string) : bool :=
  match pre, s with
  | EmptyString, _ => true
  | String c pre', String d s' =>
      if ascii_dec c d then prefix pre' s' else false
  | _, _ => false
  end.
