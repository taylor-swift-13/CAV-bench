Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.Bool.Bool.
Require Import SimpleC.StdLib.string_lib.

Import ListNotations.
Local Open Scope Z_scope.

Definition IsAsciiLetter (c : Z) : Prop :=
  (65 <= c <= 90) \/ (97 <= c <= 122).

Definition IsVowel (c : Z) : Prop :=
  In c [97; 101; 105; 111; 117; 65; 69; 73; 79; 85].

Definition IsConsonant (c : Z) : Prop :=
  IsAsciiLetter c /\ ~ IsVowel c.

Definition LettersAndSpaces (chars : list Z) : Prop :=
  Forall (fun c => c = 32 \/ IsAsciiLetter c) chars.

Definition is_upperb (c : Z) : bool :=
  Z.leb 65 c && Z.leb c 90.

Definition is_lowerb (c : Z) : bool :=
  Z.leb 97 c && Z.leb c 122.

Definition is_ascii_letterb (c : Z) : bool :=
  is_upperb c || is_lowerb c.

Definition is_vowelb (c : Z) : bool :=
  Z.eqb c 97 ||
  Z.eqb c 101 ||
  Z.eqb c 105 ||
  Z.eqb c 111 ||
  Z.eqb c 117 ||
  Z.eqb c 65 ||
  Z.eqb c 69 ||
  Z.eqb c 73 ||
  Z.eqb c 79 ||
  Z.eqb c 85.

Definition is_consonantb (c : Z) : bool :=
  is_ascii_letterb c && negb (is_vowelb c).

Fixpoint count_consonants (word : list Z) : Z :=
  match word with
  | [] => 0
  | c :: rest =>
      (if is_consonantb c then 1 else 0) + count_consonants rest
  end.

Fixpoint split_words_acc
         (chars current_rev : list Z) (acc_rev : list (list Z))
  : list (list Z) :=
  match chars with
  | [] =>
      match current_rev with
      | [] => rev acc_rev
      | _ => rev (rev current_rev :: acc_rev)
      end
  | c :: rest =>
      if Z.eqb c 32 then
        match current_rev with
        | [] => split_words_acc rest [] acc_rev
        | _ => split_words_acc rest [] (rev current_rev :: acc_rev)
        end
      else split_words_acc rest (c :: current_rev) acc_rev
  end.

Definition split_words (chars : list Z) : list (list Z) :=
  split_words_acc chars [] [].

Definition word_to_row (word : list Z) : list Z :=
  c_string word.

Definition nth_Z (i : Z) (xs : list Z) (d : Z) : Z :=
  nth (Z.to_nat i) xs d.

Definition selected_words (chars : list Z) (n : Z) : list (list Z) :=
  filter (fun word => Z.eqb (count_consonants word) n) (split_words chars).

Definition selected_rows (chars : list Z) (n : Z) : list (list Z) :=
  map word_to_row (selected_words chars n).

Definition SelectWordsRowsSpec
           (chars : list Z) (n : Z) (rows : list (list Z)) : Prop :=
  rows = selected_rows chars n.

Definition strchr_spec (str : list Z) (c ret base : Z) : Prop :=
  (ret = 0 /\
   ~ In c (c_string str)) \/
  (exists k,
      0 <= k <= string_length str /\
      nth_Z k (c_string str) 0 = c /\
      (forall j, 0 <= j < k -> nth_Z j (c_string str) 0 <> c) /\
      ret = base + k).
