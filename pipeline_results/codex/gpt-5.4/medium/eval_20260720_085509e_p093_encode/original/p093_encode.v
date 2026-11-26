Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.Bool.Bool.

Import ListNotations.

Local Open Scope Z_scope.

Definition zlength {A} (xs : list A) : Z :=
  Z.of_nat (length xs).

Definition znth {A} (k : Z) (xs : list A) (default : A) : A :=
  nth (Z.to_nat k) xs default.

Definition ascii_visible_nonzero (z : Z) : Prop :=
  1 <= z <= 127.

Definition EncodeInputChars (s : list Z) : Prop :=
  forall k,
    0 <= k < zlength s ->
    ascii_visible_nonzero (znth k s 0).

Definition is_lower_alpha (z : Z) : bool :=
  Z.leb 97 z && Z.leb z 122.

Definition is_upper_alpha (z : Z) : bool :=
  Z.leb 65 z && Z.leb z 90.

Definition swap_case_char (z : Z) : Z :=
  if is_lower_alpha z then z - 32
  else if is_upper_alpha z then z + 32
  else z.

Definition is_ascii_vowel (z : Z) : bool :=
  (Z.eqb z 65) || (Z.eqb z 69) || (Z.eqb z 73) || (Z.eqb z 79) ||
  (Z.eqb z 85) || (Z.eqb z 97) || (Z.eqb z 101) || (Z.eqb z 105) ||
  (Z.eqb z 111) || (Z.eqb z 117).

Definition encode_char (z : Z) : Z :=
  let w := swap_case_char z in
  if is_ascii_vowel w then w + 2 else w.

Definition EncodedString (src dst : list Z) : Prop :=
  zlength dst = zlength src /\
  forall k,
    0 <= k < zlength src ->
    znth k dst 0 = encode_char (znth k src 0).
