Require Import ZArith.
Require Import List.

Import ListNotations.
Open Scope Z_scope.

Definition Znth {A : Type} (i : Z) (l : list A) (d : A) : A :=
  nth (Z.to_nat i) l d.

Definition RotationMatchAt (a b : list Z) (pos shift : Z) : Prop :=
  forall j,
    0 <= j < Zlength b ->
    Znth (pos + j) a 0 = Znth ((shift + j) mod Zlength b) b 0.

Definition RotationOccursAtShift (a b : list Z) (shift : Z) : Prop :=
  exists pos,
    0 <= pos /\
    pos + Zlength b <= Zlength a /\
    RotationMatchAt a b pos shift.

Definition CycpatternCheckSpec (a b : list Z) : Prop :=
  Zlength b = 0 \/
  exists shift,
    0 <= shift < Zlength b /\
    RotationOccursAtShift a b shift.

Definition RotationMatchAtRet
    (a b : list Z) (pos shift ret : Z) : Prop :=
  (ret = 1 /\ RotationMatchAt a b pos shift) \/
  (ret = 0 /\ ~ RotationMatchAt a b pos shift).

Definition RotationOccursAtShiftRet
    (a b : list Z) (shift ret : Z) : Prop :=
  (ret = 1 /\ RotationOccursAtShift a b shift) \/
  (ret = 0 /\ ~ RotationOccursAtShift a b shift).

Definition CycpatternCheckRet (a b : list Z) (ret : Z) : Prop :=
  (ret = 1 /\ CycpatternCheckSpec a b) \/
  (ret = 0 /\ ~ CycpatternCheckSpec a b).
