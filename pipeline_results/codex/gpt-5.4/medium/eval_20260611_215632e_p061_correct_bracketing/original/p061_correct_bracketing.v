Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.

Import ListNotations.
Open Scope Z_scope.

Definition bracket_delta (c : Z) : Z :=
  if Z.eqb c 40 then 1 else if Z.eqb c 41 then -1 else 0.

Fixpoint bracket_balance (l : list Z) : Z :=
  match l with
  | [] => 0
  | x :: xs => bracket_delta x + bracket_balance xs
  end.

Definition balanced_prefixes (l : list Z) : Prop :=
  forall i : Z,
    0 <= i <= Zlength l ->
    0 <= bracket_balance (firstn (Z.to_nat i) l).

Definition correct_bracketing (l : list Z) : Prop :=
  bracket_balance l = 0 /\ balanced_prefixes l.
