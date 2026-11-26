Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Import ListNotations.
Local Open Scope Z_scope.

Definition problem_159_pre (number need remaining : Z) : Prop :=
  0 <= number <= 1000 /\
  0 <= need <= 1000 /\
  0 <= remaining <= 1000.

Definition problem_159_spec (number need remaining : Z) (result : list Z) : Prop :=
  (remaining >= need /\ result = (number + need) :: (remaining - need) :: nil) \/
  (remaining < need /\ result = (number + remaining) :: 0 :: nil).
