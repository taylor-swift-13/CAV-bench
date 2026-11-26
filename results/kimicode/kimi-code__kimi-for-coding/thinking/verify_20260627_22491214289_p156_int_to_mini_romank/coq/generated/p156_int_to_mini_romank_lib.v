Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p156_int_to_mini_romank.
Local Open Scope sac.

Lemma char_array_full_eq_list :
  forall (p n : Z) (l1 l2 : list Z),
    l1 = l2 ->
    CharArray.full p n l1 |-- CharArray.full p n l2.
Proof.
  intros. subst. apply derivable1_refl.
Qed.

Lemma char_array_full_app_assoc_l :
  forall (p n : Z) (l1 l2 l3 : list Z),
    CharArray.full p n ((l1 ++ l2) ++ l3) |--
    CharArray.full p n (l1 ++ l2 ++ l3).
Proof.
  intros.
  apply char_array_full_eq_list.
  rewrite app_assoc.
  reflexivity.
Qed.

Lemma char_array_undef_seg_eq_index :
  forall (p n1 n2 cap : Z),
    n1 = n2 ->
    CharArray.undef_seg p n1 cap |-- CharArray.undef_seg p n2 cap.
Proof.
  intros. subst. apply derivable1_refl.
Qed.

Lemma roman_digit_list_length :
  forall one ten five digit,
    0 <= digit <= 9 ->
    Zlength (roman_digit_list one ten five digit) <= 4.
Proof.
  intros one ten five digit Hd.
  assert (digit = 0 \/ digit = 1 \/ digit = 2 \/ digit = 3 \/ digit = 4 \/
          digit = 5 \/ digit = 6 \/ digit = 7 \/ digit = 8 \/ digit = 9) as Hcase
    by lia.
  destruct Hcase as [H | [H | [H | [H | [H | [H | [H | [H | [H | H]]]]]]]]];
    subst digit;
    unfold roman_digit_list;
    try (rewrite Zlength_nil);
    try (repeat rewrite Zlength_cons; rewrite Zlength_nil);
    lia.
Qed.

Lemma roman_output_list_length :
  forall (number : Z),
    1 <= number <= 1000 ->
    Zlength (roman_output_list number) < 64.
Proof.
  intros number Hn.
  unfold roman_output_list, roman_prefix2_list, roman_prefix1_list, roman_thousand_list.
  repeat rewrite Zlength_app.
  pose proof roman_digit_list_length 99 109 100 ((number / 100) mod 10) as Hh.
  pose proof roman_digit_list_length 120 99 108 ((number / 10) mod 10) as Ht.
  pose proof roman_digit_list_length 105 120 118 (number mod 10) as Ho.
  assert (0 <= (number / 100) mod 10 < 10) by (apply Z.mod_pos_bound; lia).
  assert (0 <= (number / 100) mod 10 <= 9) by lia.
  assert (0 <= (number / 10) mod 10 < 10) by (apply Z.mod_pos_bound; lia).
  assert (0 <= (number / 10) mod 10 <= 9) by lia.
  assert (0 <= number mod 10 < 10) by (apply Z.mod_pos_bound; lia).
  assert (0 <= number mod 10 <= 9) by lia.
  specialize (Hh H0). specialize (Ht H2). specialize (Ho H4).
  destruct (Z.eqb number 1000) eqn:Heq.
  - apply Z.eqb_eq in Heq. subst number. simpl.
    repeat rewrite Zlength_app.
    rewrite Zlength_cons, Zlength_nil.
    lia.
  - simpl. repeat rewrite Zlength_app. lia.
Qed.

Lemma roman_digit_list_elements_positive :
  forall one ten five digit x,
    0 <= digit <= 9 ->
    0 < one -> 0 < ten -> 0 < five ->
    In x (roman_digit_list one ten five digit) ->
    0 < x.
Proof.
  intros one ten five digit x Hd Ho Ht Hf Hin.
  assert (digit = 0 \/ digit = 1 \/ digit = 2 \/ digit = 3 \/ digit = 4 \/
          digit = 5 \/ digit = 6 \/ digit = 7 \/ digit = 8 \/ digit = 9) as Hcase
    by lia.
  destruct Hcase as [H | [H | [H | [H | [H | [H | [H | [H | [H | H]]]]]]]]];
    subst digit;
    unfold roman_digit_list in Hin;
    simpl in Hin;
    intuition; subst; lia.
Qed.

Lemma Znth_In :
  forall (A : Type) (l : list A) (k : Z) (d : A),
    0 <= k < Zlength l ->
    In (Znth k l d) l.
Proof.
  intros A l k d Hk.
  unfold Znth.
  apply nth_In.
  destruct Hk as [Hk_low Hk_high].
  rewrite Zlength_correct in Hk_high.
  assert (Z.to_nat k < length l)%nat.
  { rewrite <- (Nat2Z.id (length l)).
    apply (proj1 (Z2Nat.inj_lt k (Z.of_nat (length l)) Hk_low (Zle_0_nat (length l)))).
    assumption. }
  assumption.
Qed.

Lemma roman_digit_list_nonzero :
  forall one ten five digit k d,
    0 <= digit <= 9 ->
    0 < one -> 0 < ten -> 0 < five ->
    0 <= k < Zlength (roman_digit_list one ten five digit) ->
    Znth k (roman_digit_list one ten five digit) d <> 0.
Proof.
  intros one ten five digit k d Hd Ho Ht Hf Hk.
  apply not_eq_sym.
  apply Z.lt_neq.
  apply (roman_digit_list_elements_positive one ten five digit
           (Znth k (roman_digit_list one ten five digit) d));
    try lia.
  apply (Znth_In _ _ _ d).
  lia.
Qed.

Lemma roman_output_list_elements_positive :
  forall (number : Z) (x : Z),
    1 <= number <= 1000 ->
    In x (roman_output_list number) ->
    0 < x.
Proof.
  intros number x Hn Hin.
  unfold roman_output_list, roman_prefix2_list, roman_prefix1_list in Hin.
  repeat (apply in_app_or in Hin; destruct Hin as [Hin | Hin];
          try (unfold roman_thousand_list in Hin;
               destruct (Z.eqb number 1000) eqn:Heq;
               simpl in Hin; intuition; subst; lia);
          try (apply (roman_digit_list_elements_positive _ _ _ _ x);
               try lia; try (apply Z.mod_pos_bound; lia);
               assumption);
          try tauto).
Qed.

Lemma roman_output_list_nonzero :
  forall (number : Z) (k : Z),
    1 <= number <= 1000 ->
    0 <= k < Zlength (roman_output_list number) ->
    Znth k (roman_output_list number) 0 <> 0.
Proof.
  intros number k Hn Hk.
  apply not_eq_sym.
  apply Z.lt_neq.
  apply (roman_output_list_elements_positive number
           (Znth k (roman_output_list number) 0));
    try lia.
  apply (Znth_In _ _ _ 0).
  lia.
Qed.
