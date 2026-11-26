Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
From SimpleC.SL Require Import Mem SeparationLogic.

Import ListNotations.
Open Scope Z_scope.

Definition decode_cyclic_source_index (n i : Z) : Z :=
  if i <? (n / 3) * 3 then
    if Z.eqb (i mod 3) 0 then i + 2 else i - 1
  else i.

Definition decode_cyclic_spec (inp out : list Z) : Prop :=
  Zlength(out) = Zlength(inp) /\
  forall i,
    0 <= i < Zlength(inp) ->
    Znth i out 0 = Znth (decode_cyclic_source_index (Zlength(inp)) i) inp 0.
