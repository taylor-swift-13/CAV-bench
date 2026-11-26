Require Import Coq.ZArith.ZArith.
Require Import Coq.micromega.Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.

Open Scope Z_scope.

Definition cube_integer (a : Z) : Prop :=
  exists x : Z, x * x * x = a.

Definition problem_77_pre (a : Z) : Prop :=
  a <> INT_MIN.

Definition problem_77_spec (a : Z) (result : bool) : Prop :=
  (result = true <-> cube_integer a).
