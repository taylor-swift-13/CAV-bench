Require Import Coq.ZArith.ZArith.
Require Import Coq.micromega.Lia.
Require Import Coq.micromega.Psatz.
Require Import Coq.Lists.List.
Import ListNotations.

Open Scope Z_scope.

(* Car race collision problem:
   n cars drive left-to-right, n cars drive right-to-left.
   Every left-to-right car collides with every right-to-left car.
   Total collisions = n * n. *)

Definition problem_41_spec_z (n : Z) (output : Z) : Prop :=
  output = n * n.
