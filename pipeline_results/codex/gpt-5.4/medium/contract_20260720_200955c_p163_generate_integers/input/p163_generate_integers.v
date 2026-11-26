From Coq Require Import ZArith Lists.List Bool.

Import ListNotations.
Open Scope Z_scope.

Definition p163_even_digits : list Z := [2; 4; 6; 8].

Definition p163_in_closed_interval (lo hi x : Z) : bool :=
  Z.leb lo x && Z.leb x hi.

Fixpoint p163_filter_interval (lo hi : Z) (xs : list Z) : list Z :=
  match xs with
  | [] => []
  | x :: xs' =>
      if p163_in_closed_interval lo hi x
      then x :: p163_filter_interval lo hi xs'
      else p163_filter_interval lo hi xs'
  end.

Definition p163_generate_integers_result (a b : Z) (out : list Z) : Prop :=
  let lo := Z.min a b in
  let hi := Z.max a b in
  out = p163_filter_interval lo hi p163_even_digits.
