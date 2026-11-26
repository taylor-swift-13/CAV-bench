Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.

Import ListNotations.
Open Scope Z_scope.

Definition strchr_spec (base: Z) (l: list Z) (c ret: Z) : Prop :=
  (ret = 0 /\ ~ In c l) \/
  exists prefix suffix,
    l = prefix ++ c :: suffix /\
    ret = base + Z.of_nat (length prefix).

Definition same_chars_spec (l0 l1: list Z) : Prop :=
  forall c : Z, In c l0 <-> In c l1.

Definition same_chars_result (l0 l1: list Z) (ret: Z) : Prop :=
  (ret = 1 /\ same_chars_spec l0 l1) \/
  (ret = 0 /\ ~ same_chars_spec l0 l1).
