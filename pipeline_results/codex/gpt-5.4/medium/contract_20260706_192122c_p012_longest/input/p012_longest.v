Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.

Import ListNotations.

Local Open Scope Z_scope.

Definition p012_str_len (s : list Z) : Z :=
  Z.of_nat (length s).

Fixpoint p012_all_no_longer_than (bound : Z) (strs : list (list Z)) : Prop :=
  match strs with
  | [] => True
  | s :: rest =>
      p012_str_len s <= bound /\
      p012_all_no_longer_than bound rest
  end.

Fixpoint p012_all_strictly_shorter_than (bound : Z) (strs : list (list Z)) : Prop :=
  match strs with
  | [] => True
  | s :: rest =>
      p012_str_len s < bound /\
      p012_all_strictly_shorter_than bound rest
  end.

Definition p012_first_longest_index (strs : list (list Z)) (i : Z) : Prop :=
  exists prefix s suffix,
    strs = prefix ++ s :: suffix /\
    i = Z.of_nat (length prefix) /\
    p012_all_strictly_shorter_than (p012_str_len s) prefix /\
    p012_all_no_longer_than (p012_str_len s) suffix.
