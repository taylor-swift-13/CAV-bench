Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import SimpleC.SL.SeparationLogic.

Import ListNotations.
Import CRules.

Local Open Scope Z_scope.
Local Open Scope sac.

Definition UpperAlpha (c : Z) : Prop :=
  65 <= c /\ c <= 90.

Definition LowerAlpha (c : Z) : Prop :=
  97 <= c /\ c <= 122.

Definition EnglishLetter (c : Z) : Prop :=
  UpperAlpha c \/ LowerAlpha c.

Definition HasEnglishLetter (s : list Z) : Prop :=
  exists i,
    0 <= i /\ i < Zlength s /\ EnglishLetter (Znth i s 0).

Definition SwapCaseChar (src dst : Z) : Prop :=
  (UpperAlpha src /\ dst = src + 32) \/
  (LowerAlpha src /\ dst = src - 32) \/
  (~ EnglishLetter src /\ dst = src).

Definition SwapCaseString (src dst : list Z) : Prop :=
  Zlength(dst) = Zlength(src) /\
  forall k,
    0 <= k /\ k < Zlength src ->
    SwapCaseChar (Znth k src 0) (Znth k dst 0).

Definition ReverseString (src dst : list Z) : Prop :=
  Zlength(dst) = Zlength(src) /\
  forall k,
    0 <= k /\ k < Zlength src ->
    Znth k dst 0 = Znth (Zlength src - 1 - k) src 0.

Definition P161SolveOutput (src dst : list Z) : Prop :=
  (HasEnglishLetter src /\ SwapCaseString src dst) \/
  (~ HasEnglishLetter src /\ ReverseString src dst).
