Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
From AUXLib Require Import ListLib.
Import ListNotations.

Local Open Scope Z_scope.

Definition problem_126_pre (l : list Z) : Prop :=
  forall i, 0 <= i < Zlength l -> 0 <= Znth i l 0.

Definition sorted_nondecreasing (l : list Z) : Prop :=
  forall i, 0 <= i < Zlength l - 1 -> Znth i l 0 <= Znth (i + 1) l 0.

Definition appears_at_most_twice (l : list Z) : Prop :=
  forall x, (count_occ Z.eq_dec l x <= 2)%nat.

Definition problem_126_ok (l : list Z) : Prop :=
  sorted_nondecreasing l /\ appears_at_most_twice l.

Definition problem_126_spec (l : list Z) (result : bool) : Prop :=
  (result = true /\ problem_126_ok l) \/
  (result = false /\ ~ problem_126_ok l).
