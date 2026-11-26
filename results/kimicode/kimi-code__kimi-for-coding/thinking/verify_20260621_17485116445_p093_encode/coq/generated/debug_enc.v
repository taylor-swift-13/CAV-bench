Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Lia.
From AUXLib Require Import ListLib.
Require Import p093_encode.
Local Open Scope Z_scope.

Lemma p093_is_vowel_false : forall c,
  c <> 65 -> c <> 69 -> c <> 73 -> c <> 79 -> c <> 85 ->
  c <> 97 -> c <> 101 -> c <> 105 -> c <> 111 -> c <> 117 ->
  is_vowel c = false.
Proof.
  intros. unfold is_vowel.
  repeat match goal with
    | H: ?x <> ?y |- context [(?x =? ?y)%Z] =>
        rewrite (proj2 (Z.eqb_neq x y) H)
    end.
  reflexivity.
Qed.

Lemma test_nonletter : forall (c: Z), (c < 65 \/ c > 90) -> (c < 97 \/ c > 122) -> encode_char c = c.
Proof.
  intros. unfold encode_char, swap_case.
  destruct (Z.leb_spec 97 c); destruct (Z.leb_spec c 122); try lia;
  destruct (Z.leb_spec 65 c); destruct (Z.leb_spec c 90); try lia.
  all: cbn; assert (is_vowel c = false) by (apply p093_is_vowel_false; intros; lia);
  rewrite H5; reflexivity.
Admitted.
