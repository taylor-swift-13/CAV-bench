Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import SimpleC.StdLib.string_lib.

Import ListNotations.

Local Open Scope Z_scope.

Fixpoint total_chars_74 (strs : list (list Z)) : Z :=
  match strs with
  | [] => 0
  | s :: rest => string_length s + total_chars_74 rest
  end.
