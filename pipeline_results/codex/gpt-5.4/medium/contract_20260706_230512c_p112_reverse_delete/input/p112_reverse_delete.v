Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.

Import ListNotations.
Local Open Scope Z_scope.

Definition Zlength {A} (l : list A) : Z :=
  Z.of_nat (length l).

Fixpoint Znth {A} (i : Z) (l : list A) (default : A) : A :=
  match i, l with
  | Z0, x :: _ => x
  | Zpos _, x :: xs => Znth (i - 1) xs default
  | _, _ => default
  end.

Definition terminated_bytes (bytes : list Z) : list Z :=
  bytes ++ [0].

Definition strchr_spec (base : Z) (bytes : list Z) (c ret : Z) : Prop :=
  (ret = 0 /\
   forall i : Z, 0 <= i <= Zlength bytes -> Znth i (terminated_bytes bytes) 0 <> c) \/
  (exists i : Z,
      0 <= i <= Zlength bytes /\
      Znth i (terminated_bytes bytes) 0 = c /\
      ret = base + i).

Fixpoint byte_in (x : Z) (bytes : list Z) : bool :=
  match bytes with
  | [] => false
  | y :: ys => if Z.eq_dec x y then true else byte_in x ys
  end.

Fixpoint reverse_delete_filter (src del : list Z) : list Z :=
  match src with
  | [] => []
  | x :: xs =>
      if byte_in x del
      then reverse_delete_filter xs del
      else x :: reverse_delete_filter xs del
  end.

Definition reverse_delete_true_text : list Z :=
  [84; 114; 117; 101].

Definition reverse_delete_false_text : list Z :=
  [70; 97; 108; 115; 101].

Definition ReverseDeleteRowsSpec (src del : list Z) (rows : list (list Z)) : Prop :=
  let filtered := reverse_delete_filter src del in
  rows =
    [ terminated_bytes filtered;
      terminated_bytes
        (if list_eq_dec Z.eq_dec filtered (rev filtered)
         then reverse_delete_true_text
         else reverse_delete_false_text)
    ].
