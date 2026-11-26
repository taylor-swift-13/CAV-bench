Require Import List ZArith.
Require Import Coq.ZArith.ZArith.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.

Open Scope Z_scope.

Definition pow10 (k : Z) : Z :=
  10 ^ k.

Definition problem_83_pre (n : Z) : Prop :=
  1 <= n <= 10.

Definition problem_83_spec (n ret : Z) : Prop :=
  ret = if Z.eqb n 1 then 1 else 18 * pow10 (n - 2).
