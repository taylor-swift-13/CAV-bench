Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import SimpleC.SL.SeparationLogic.

Import ListNotations.
Import CRules.

Local Open Scope Z_scope.
Local Open Scope sac.

Definition NestedBracketSubsequence (s : list Z) : Prop :=
  exists i j k m,
    0 <= i /\
    i < j /\
    j < k /\
    k < m /\
    m < Zlength s /\
    Znth i s 0 = 91 /\
    Znth j s 0 = 91 /\
    Znth k s 0 = 93 /\
    Znth m s 0 = 93.

Definition NestedBracketResult (s : list Z) (ret : Z) : Prop :=
  (ret = 1 /\ NestedBracketSubsequence s) \/
  (ret = 0 /\ ~ NestedBracketSubsequence s).
