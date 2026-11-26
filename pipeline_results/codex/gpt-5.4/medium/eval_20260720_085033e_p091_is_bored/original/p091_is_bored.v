Require Import Coq.Lists.List.
Require Import Coq.ZArith.ZArith.

Import ListNotations.
Local Open Scope Z_scope.

Definition sentence_delim (c : Z) : bool :=
  orb (Z.eqb c 46) (orb (Z.eqb c 63) (Z.eqb c 33)).

Definition next_is_space (s : list Z) : bool :=
  match s with
  | 32 :: _ => true
  | _ => false
  end.

Fixpoint bored_count_from (at_start : bool) (s : list Z) : Z :=
  match s with
  | [] => 0
  | c :: s' =>
      let count_here :=
        match at_start with
        | true =>
            if Z.eqb c 73 then
              if next_is_space s' then 1 else 0
            else 0
        | false => 0
        end in
      let at_start' :=
        if sentence_delim c then true
        else if Z.eqb c 32 then at_start
        else false in
      count_here + bored_count_from at_start' s'
  end.

Definition bored_count (s : list Z) : Z :=
  bored_count_from true s.
