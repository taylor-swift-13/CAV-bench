(* case-local wrapper spec to avoid bare-import collisions during coqc *)
Require Import Coq.Lists.List.
Require Import Coq.ZArith.ZArith.
Import ListNotations.
Open Scope Z_scope.

Require Import Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
Import naive_C_Rules.

Local Open Scope Z_scope.

Definition interval_pair (l : list Z) : Z * Z :=
  (Znth 0 l 0, Znth 1 l 0).

Definition inter_start (i1 i2 : list Z) : Z :=
  Z.max (Znth 0 i1 0) (Znth 0 i2 0).

Definition inter_end (i1 i2 : list Z) : Z :=
  Z.min (Znth 1 i1 0) (Znth 1 i2 0).

Definition inter_len (i1 i2 : list Z) : Z :=
  inter_end i1 i2 - inter_start i1 i2.

Definition prime_prefix (i n : Z) : Prop :=
  forall d, 2 <= d < i -> Z.rem n d <> 0.

Definition prime_len (n : Z) : Prop :=
  2 <= n /\ forall d, 2 <= d /\ d * d <= n -> Z.rem n d <> 0.

Definition problem_127_pre (i1 i2 : list Z) : Prop :=
  let '(s1,e1) := interval_pair i1 in
  let '(s2,e2) := interval_pair i2 in
  (s1 <= e1)%Z /\ (s2 <= e2)%Z.

Definition problem_127_spec (i1 i2 : list Z) (output : Z) : Prop :=
  (output = 1 /\ inter_start i1 i2 <= inter_end i1 i2 /\ prime_len (inter_len i1 i2)) \/
  (output = 0 /\ (inter_end i1 i2 < inter_start i1 i2 \/ ~ prime_len (inter_len i1 i2))).

Definition interval_int_range (l : list Z) : Prop :=
  Zlength l = 2 /\
  forall i, 0 <= i < 2 -> -1000000000 <= Znth i l 0 <= 1000000000.
