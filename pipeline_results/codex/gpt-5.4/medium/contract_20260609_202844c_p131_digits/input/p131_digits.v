Require Import Coq.ZArith.ZArith.
Require Import Coq.ZArith.Zquot.
Require Import Coq.Lists.List Coq.Arith.Arith.
Require Import Coq.micromega.Lia.
Import ListNotations.

Local Open Scope Z_scope.

Definition problem_131_pre (n : Z) : Prop := n > 0.

Fixpoint tail_odd_prod_fuel (fuel : nat) (n prod has : Z) : Z :=
  match fuel with
  | O => if Z.eqb has 0 then 0 else prod
  | S fuel' =>
      if Z.leb n 0 then
        if Z.eqb has 0 then 0 else prod
      else
        let d := Z.rem n 10 in
        if Z.odd d
        then tail_odd_prod_fuel fuel' (Z.quot n 10) (prod * d) 1
        else tail_odd_prod_fuel fuel' (Z.quot n 10) prod has
  end.

Definition tail_odd_prod (n : Z) : Z :=
  tail_odd_prod_fuel (Z.to_nat n) n 1 0.

Definition digits_state (n prod has : Z) : Z :=
  tail_odd_prod_fuel (Z.to_nat n) n prod has.

Definition problem_131_spec (n r : Z) : Prop :=
  n > 0 /\ r = digits_state n 1 0.
