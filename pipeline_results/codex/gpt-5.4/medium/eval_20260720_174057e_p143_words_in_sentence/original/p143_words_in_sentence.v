Require Import ZArith.
Require Import List.
Import ListNotations.
Open Scope Z_scope.

Definition is_ascii_letter (c : Z) : Prop :=
  (65 <= c /\ c <= 90) \/ (97 <= c /\ c <= 122).

Definition SentenceChars (l : list Z) : Prop :=
  Forall (fun c => c = 32 \/ is_ascii_letter c) l.

Fixpoint no_divisor_from (fuel : nat) (n d : Z) : bool :=
  match fuel with
  | O => true
  | S fuel' =>
      if Z.geb d n then true
      else if Z.eqb (Z.rem n d) 0 then false
      else no_divisor_from fuel' n (d + 1)
  end.

Definition primeb (n : Z) : bool :=
  if Z.ltb n 2 then false else no_divisor_from (Z.to_nat n) n 2.

Definition PrimeZ (n : Z) : Prop := primeb n = true.

Definition PrimeLenResult (len ret : Z) : Prop :=
  (ret = 1 /\ PrimeZ len) \/ (ret = 0 /\ ~ PrimeZ len).

Fixpoint skip_spaces (l : list Z) : list Z :=
  match l with
  | [] => []
  | x :: xs => if Z.eq_dec x 32 then skip_spaces xs else l
  end.

Fixpoint take_word (l : list Z) : list Z :=
  match l with
  | [] => []
  | x :: xs => if Z.eq_dec x 32 then [] else x :: take_word xs
  end.

Fixpoint drop_word (l : list Z) : list Z :=
  match l with
  | [] => []
  | x :: xs => if Z.eq_dec x 32 then l else drop_word xs
  end.

Fixpoint split_sentence_words_fuel (fuel : nat) (l : list Z) : list (list Z) :=
  match fuel with
  | O => []
  | S fuel' =>
      match skip_spaces l with
      | [] => []
      | xs =>
          let w := take_word xs in
          w :: split_sentence_words_fuel fuel' (drop_word xs)
      end
  end.

Definition split_sentence_words (l : list Z) : list (list Z) :=
  split_sentence_words_fuel (length l) l.

Fixpoint filter_prime_words (ws : list (list Z)) : list (list Z) :=
  match ws with
  | [] => []
  | w :: ws' =>
      if primeb (Zlength w)
      then w :: filter_prime_words ws'
      else filter_prime_words ws'
  end.

Fixpoint join_words_with_spaces (ws : list (list Z)) : list Z :=
  match ws with
  | [] => []
  | [w] => w
  | w :: ws' => w ++ 32 :: join_words_with_spaces ws'
  end.

Definition PrimeFilteredSentence (inp out : list Z) : Prop :=
  out = join_words_with_spaces (filter_prime_words (split_sentence_words inp)).
