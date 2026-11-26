Require Import ZArith.
Require Import List.

Import ListNotations.
Open Scope Z_scope.

Definition Zlength {A : Type} (l : list A) : Z :=
  Z.of_nat (length l).

Definition Znth {A : Type} (i : Z) (l : list A) (d : A) : A :=
  nth (Z.to_nat i) l d.

Definition ascii_space : Z := 32.
Definition ascii_a : Z := 97.
Definition ascii_z : Z := 122.

Definition is_lowercase (c : Z) : Prop :=
  ascii_a <= c <= ascii_z.

Definition is_lowercase_or_space (c : Z) : Prop :=
  c = ascii_space \/ is_lowercase c.

Fixpoint count_letter (s : list Z) (target : Z) : Z :=
  match s with
  | [] => 0
  | x :: xs =>
      (if Z.eq_dec x target then 1 else 0) + count_letter xs target
  end.

Fixpoint max_lowercase_count_from (n : nat) (s : list Z) : Z :=
  match n with
  | O => 0
  | S n' =>
      Z.max (count_letter s (ascii_a + Z.of_nat n'))
            (max_lowercase_count_from n' s)
  end.

Definition histogram_max_count (s : list Z) : Z :=
  max_lowercase_count_from 26 s.

Fixpoint histogram_keys_from (n : nat) (s : list Z) (mx : Z) : list Z :=
  match n with
  | O => []
  | S n' =>
      let rest := histogram_keys_from n' s mx in
      let c := ascii_a + Z.of_nat n' in
      if andb (Z.eqb (count_letter s c) mx) (negb (Z.eqb mx 0))
      then rest ++ [c]
      else rest
  end.

Definition histogram_keys (s : list Z) : list Z :=
  histogram_keys_from 26 s (histogram_max_count s).

Fixpoint repeat_Z_value (x : Z) (n : nat) : list Z :=
  match n with
  | O => []
  | S n' => x :: repeat_Z_value x n'
  end.

Definition histogram_values (s : list Z) : list Z :=
  repeat_Z_value (histogram_max_count s) (length (histogram_keys s)).

Definition p111_histogram_pre (s : list Z) : Prop :=
  forall i,
    0 <= i < Zlength s ->
    is_lowercase_or_space (Znth i s 0).

Definition p111_histogram_spec (s keys vals : list Z) : Prop :=
  keys = histogram_keys s /\
  vals = histogram_values s /\
  NoDup keys /\
  (forall i,
      0 <= i < Zlength keys ->
      is_lowercase (Znth i keys 0) /\
      Znth i vals 0 = histogram_max_count s /\
      count_letter s (Znth i keys 0) = histogram_max_count s) /\
  (forall c,
      is_lowercase c ->
      count_letter s c = histogram_max_count s ->
      histogram_max_count s > 0 ->
      In c keys).
