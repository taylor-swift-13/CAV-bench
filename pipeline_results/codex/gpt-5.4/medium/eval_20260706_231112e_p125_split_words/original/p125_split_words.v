Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.Bool.Bool.
Require Import Coq.Arith.Arith.
From SimpleC.SL Require Import SeparationLogic.

Import ListNotations.
Import CRules.

Local Open Scope Z_scope.
Local Open Scope bool_scope.

Definition is_whitespaceb (z : Z) : bool :=
  Z.eqb z 32 ||
  Z.eqb z 9 ||
  Z.eqb z 10 ||
  Z.eqb z 11 ||
  Z.eqb z 12 ||
  Z.eqb z 13.

Definition is_commab (z : Z) : bool :=
  Z.eqb z 44.

Definition is_odd_lowercaseb (z : Z) : bool :=
  (97 <=? z) && (z <=? 122) && Z.even z.

Fixpoint containsb (p : Z -> bool) (xs : list Z) : bool :=
  match xs with
  | [] => false
  | x :: xs' => p x || containsb p xs'
  end.

Fixpoint split_by_aux (sep : Z -> bool) (cur xs : list Z) : list (list Z) :=
  match xs with
  | [] =>
      match cur with
      | [] => []
      | _ => [rev cur]
      end
  | x :: xs' =>
      if sep x then
        match cur with
        | [] => split_by_aux sep [] xs'
        | _ => rev cur :: split_by_aux sep [] xs'
        end
      else
        split_by_aux sep (x :: cur) xs'
  end.

Definition split_by (sep : Z -> bool) (xs : list Z) : list (list Z) :=
  split_by_aux sep [] xs.

Fixpoint odd_lowercase_count (xs : list Z) : Z :=
  match xs with
  | [] => 0
  | x :: xs' =>
      (if is_odd_lowercaseb x then 1 else 0) + odd_lowercase_count xs'
  end.

Fixpoint nat_digits_rev_aux (fuel n : nat) : list Z :=
  match fuel with
  | O => [48]
  | S fuel' =>
      if Nat.ltb n 10 then
        [48 + Z.of_nat n]
      else
        (48 + Z.of_nat (Nat.modulo n 10)) :: nat_digits_rev_aux fuel' (Nat.div n 10)
  end.

Definition decimal_digits (z : Z) : list Z :=
  rev (nat_digits_rev_aux (S (Z.to_nat z)) (Z.to_nat z)).

Definition split_words_words (xs : list Z) : list (list Z) :=
  if containsb is_whitespaceb xs then
    split_by is_whitespaceb xs
  else if containsb is_commab xs then
    split_by is_commab xs
  else
    [decimal_digits (odd_lowercase_count xs)].

Definition split_words_rows (xs : list Z) : list (list Z) :=
  map c_string (split_words_words xs).

Definition strchr_index (l : list Z) (c idx : Z) : Prop :=
  0 <= idx <= Zlength l /\
  Znth idx (c_string l) 0 = c /\
  (forall k : Z, 0 <= k < idx -> Znth k (c_string l) 0 <> c).

Definition strchr_spec (base : Z) (l : list Z) (c ret : Z) : Prop :=
  (exists idx : Z, strchr_index l c idx /\ ret = base + idx * sizeof(CHAR)) \/
  ((forall idx : Z, 0 <= idx <= Zlength l -> Znth idx (c_string l) 0 <> c) /\ ret = 0).
