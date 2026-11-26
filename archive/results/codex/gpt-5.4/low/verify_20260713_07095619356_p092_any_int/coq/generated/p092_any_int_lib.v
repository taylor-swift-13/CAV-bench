Require Import Coq.ZArith.ZArith.
From SimpleC.SL Require Import FloatLib.

Local Open Scope Z_scope.

Definition he_round_spec (_x : fp64) (ret : Z) : Prop := True.
