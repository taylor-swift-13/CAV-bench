Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
From AUXLib Require Import ListLib.

Import ListNotations.

Local Open Scope Z_scope.

Definition strlen (l : list Z) : Z :=
  Zlength l.
