From Coq Require Import ZArith List.

Import ListNotations.
Open Scope Z_scope.

Definition bracket_delta (c : Z) : Z :=
  if Z.eq_dec c 60 then 1
  else if Z.eq_dec c 62 then -1
  else 0.

Fixpoint bracket_balance (l : list Z) : Z :=
  match l with
  | [] => 0
  | c :: l0 => bracket_delta c + bracket_balance l0
  end.

Definition PrefixBalanced (l : list Z) : Prop :=
  forall prefix suffix,
    l = prefix ++ suffix ->
    0 <= bracket_balance prefix.

Definition CorrectBracketing (l : list Z) : Prop :=
  PrefixBalanced l /\ bracket_balance l = 0.

Definition IncorrectBracketing (l : list Z) : Prop :=
  ~ CorrectBracketing l.
