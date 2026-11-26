Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Lists.List.
Require Import Coq.Strings.String.
Require Import Coq.micromega.Psatz.
From SimpleC.SL Require Import SeparationLogic.
Require Import p160_bridge_strategy_goal.
Import naive_C_Rules.
Local Open Scope Z_scope.
Local Open Scope sac.
Local Open Scope string.

Lemma p160_bridge_strategy100_correctness : p160_bridge_strategy100.
Proof.
  pre_process_default.
  Intros_p Hn.
  Intros_p Hl.
  subst n2.
  subst l2.
  cancel.
Qed.
