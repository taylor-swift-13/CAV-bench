Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.

Import ListNotations.
Open Scope Z_scope.

Definition is_bit_char (c : Z) : Prop :=
  c = 48 \/ c = 49.

Definition xor_char (x y : Z) : Z :=
  if Z.eqb x y then 48 else 49.

Definition string_xor_result (a b out : list Z) : Prop :=
  Zlength out = Z.min (Zlength a) (Zlength b) /\
  (forall k,
      0 <= k < Zlength out ->
      Znth k out 0 = xor_char (Znth k a 0) (Znth k b 0)).
