From Coq Require Import ZArith Lists.List.

Import ListNotations.
Open Scope Z_scope.

Definition p152_compare_znth (i : Z) (xs : list Z) (d : Z) : Z :=
  nth (Z.to_nat i) xs d.

Definition he_abs_spec (x r : Z) : Prop :=
  r = Z.abs x.

Definition p152_compare_prefix_len (game_n guess_n : Z) : Z :=
  Z.min game_n guess_n.

Definition p152_compare_result_model
    (game_l guess_l out_l : list Z) : Prop :=
  Zlength out_l = p152_compare_prefix_len (Zlength game_l) (Zlength guess_l) /\
  forall i,
    0 <= i < Zlength out_l ->
    p152_compare_znth i out_l 0 =
    Z.abs (p152_compare_znth i game_l 0 - p152_compare_znth i guess_l 0).
