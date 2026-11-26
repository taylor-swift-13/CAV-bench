Require Import Coq.ZArith.ZArith.
Require Import Coq.micromega.Psatz.
Require Import Coq.Lists.List.
Import ListNotations.
Require Import p163_generate_integers.
Local Open Scope Z_scope.

Ltac solve_candidates a :=
  try (destruct (Z.leb_spec a 2); try lia);
  try (destruct (Z.leb_spec a 4); try lia);
  try (destruct (Z.leb_spec a 6); try lia);
  try (destruct (Z.leb_spec a 8); try lia);
  unfold generate_prefix_list, digit_candidates;
  simpl; try reflexivity; try lia.

Goal forall a, a <= 2 -> generate_prefix_list a 3 = generate_prefix_list a 2 ++ [2].
Proof.
intros.
solve_candidates a.
Qed.
