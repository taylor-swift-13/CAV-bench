Require Import Coq.Lists.List.
Require Import Coq.ZArith.ZArith.
Require Import SimpleC.SL.SeparationLogic.

Import ListNotations.

Local Open Scope Z_scope.

Definition OpenParenCode (c : Z) : Prop := c = 40.

Definition CloseParenCode (c : Z) : Prop := c = 41.

Definition ParenCode (c : Z) : Prop :=
  OpenParenCode c \/ CloseParenCode c.

Definition ParenString (s : list Z) : Prop :=
  forall k,
    0 <= k < Zlength s ->
    ParenCode (Znth k s 0).

Definition paren_step (c : Z) : Z :=
  if Z.eq_dec c 40 then 1 else
  if Z.eq_dec c 41 then -1 else 0.

Fixpoint paren_delta (s : list Z) : Z :=
  match s with
  | [] => 0
  | c :: s' => paren_step c + paren_delta s'
  end.

Fixpoint nonnegative_prefix_from (bal : Z) (s : list Z) : Prop :=
  match s with
  | [] => 0 <= bal
  | c :: s' =>
      0 <= bal /\
      nonnegative_prefix_from (bal + paren_step c) s'
  end.

Definition GoodParenString (s : list Z) : Prop :=
  ParenString s /\
  paren_delta s = 0 /\
  nonnegative_prefix_from 0 s.

Definition MatchParensResult (s1 s2 : list Z) : Prop :=
  GoodParenString (s1 ++ s2) \/
  GoodParenString (s2 ++ s1).

Definition MatchParensReturn (s1 s2 : list Z) (ret : Z) : Prop :=
  (MatchParensResult s1 s2 /\ ret = 1) \/
  (~ MatchParensResult s1 s2 /\ ret = 0).
