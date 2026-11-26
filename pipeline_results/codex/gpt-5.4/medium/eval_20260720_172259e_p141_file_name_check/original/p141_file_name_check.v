Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.

Import ListNotations.

Local Open Scope Z_scope.

Definition IsLatinLetter (c : Z) : Prop :=
  (65 <= c /\ c <= 90) \/ (97 <= c /\ c <= 122).

Fixpoint count_digits (s : list Z) : Z :=
  match s with
  | [] => 0
  | c :: s' =>
      (if ((48 <=? c) && (c <=? 57))%bool then 1 else 0) + count_digits s'
  end.

Fixpoint count_byte (target : Z) (s : list Z) : Z :=
  match s with
  | [] => 0
  | c :: s' =>
      (if Z.eqb c target then 1 else 0) + count_byte target s'
  end.

Definition AllowedExtension (ext : list Z) : Prop :=
  ext = [116; 120; 116] \/
  ext = [101; 120; 101] \/
  ext = [100; 108; 108].

Definition StartsWithLatinLetter (stem : list Z) : Prop :=
  match stem with
  | [] => False
  | c :: _ => IsLatinLetter c
  end.

Definition ValidFileName (name : list Z) : Prop :=
  count_digits name <= 3 /\
  count_byte 46 name = 1 /\
  exists stem ext,
    name = stem ++ 46 :: ext /\
    StartsWithLatinLetter stem /\
    AllowedExtension ext.

Definition InvalidFileName (name : list Z) : Prop :=
  ~ ValidFileName name.
