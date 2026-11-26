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
From SimpleC.EE.CAV.verify_20260625_0007419346_p098_count_upper Require Import p098_count_upper_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p098_count_upper.
Local Open Scope sac.

(* ---------- Helper lemmas ---------- *)

(* Extending the list does not change count_upper_even_upto_nat as long as
   the count index is within the prefix. *)
Lemma count_upto_nat_app : forall n l1 l2,
  (n <= length l1)%nat ->
  count_upper_even_upto_nat n (l1 ++ l2) = count_upper_even_upto_nat n l1.
Proof.
  induction n; intros l1 l2 Hle; simpl; auto.
  rewrite IHn by lia.
  assert (Znth (Z.of_nat n) (l1 ++ l2) 0 = Znth (Z.of_nat n) l1 0) as Heq.
  { unfold Znth.
    rewrite Nat2Z.id.
    apply app_nth1. lia. }
  rewrite Heq. reflexivity.
Qed.

(* Stepwise increment for count_upper_even_upto. *)
Lemma count_upto_succ : forall i l,
  0 <= i ->
  count_upper_even_upto (i + 1) l =
  count_upper_even_upto i l +
  (if andb (is_even_index i) (is_upper_vowel (Znth i l 0)) then 1 else 0).
Proof.
  intros i l Hi.
  unfold count_upper_even_upto.
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
  simpl count_upper_even_upto_nat.
  rewrite Z2Nat.id by lia.
  destruct (andb (is_even_index i) (is_upper_vowel (Znth i l 0))); lia.
Qed.

(* count_upper_even_from splits over append. *)
Lemma count_from_app : forall l1 l2 i,
  count_upper_even_from i (l1 ++ l2) =
  count_upper_even_from i l1 + count_upper_even_from (i + Zlength l1) l2.
Proof.
  induction l1 as [|a l1 IHl1]; intros l2 i; simpl.
  - rewrite Zlength_nil. replace (i + 0) with i by lia. reflexivity.
  - rewrite IHl1. rewrite Zlength_cons.
    rewrite Z.add_assoc.
    assert (i + 1 + Zlength l1 = i + Z.succ (Zlength l1)) by lia.
    rewrite H. lia.
Qed.

(* Equivalence between forward and backward count over the full list. *)
Lemma count_upto_eq_from : forall l,
  count_upper_even_upto_nat (length l) l = count_upper_even_from 0 l.
Proof.
  induction l using rev_ind.
  - simpl. reflexivity.
  - rewrite app_length. simpl length.
    replace (length l + 1)%nat with (S (length l)) by lia.
    simpl count_upper_even_upto_nat.
    rewrite count_upto_nat_app by lia.
    rewrite IHl.
    rewrite count_from_app. simpl count_upper_even_from.
    assert (Hznth: Znth (Z.of_nat (length l)) (l ++ (x :: nil))%list 0 = x).
    { unfold Znth. rewrite Nat2Z.id. apply nth_middle. }
    rewrite Hznth.
    rewrite Zlength_correct.
    destruct (andb (is_even_index (Z.of_nat (length l))) (is_upper_vowel x)); lia.
Qed.

Lemma count_upto_total : forall l,
  count_upper_even_upto (Zlength l) l = count_upper_even_from 0 l.
Proof.
  intros l. unfold count_upper_even_upto.
  rewrite Zlength_correct.
  rewrite Nat2Z.id.
  apply count_upto_eq_from.
Qed.

(* Bound: count_upper_even_upto is in [0, i]. *)
Lemma count_upto_nat_bound : forall n l,
  0 <= count_upper_even_upto_nat n l <= Z.of_nat n.
Proof.
  induction n; intros l; simpl.
  - lia.
  - specialize (IHn l).
    destruct (andb (is_even_index (Z.of_nat n))
                   (is_upper_vowel (Znth (Z.of_nat n) l 0))); lia.
Qed.

Lemma count_upto_bound : forall i l,
  0 <= i -> 0 <= count_upper_even_upto i l <= i.
Proof.
  intros. unfold count_upper_even_upto.
  pose proof (count_upto_nat_bound (Z.to_nat i) l).
  rewrite Z2Nat.id in H0 by lia. lia.
Qed.

(* ---------- Proof obligations ---------- *)

Lemma proof_of_p098_count_upper_entail_wit_1 : p098_count_upper_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)%list).
    cancel (&( "n") # Int |-> len).
  - split_pures.
    all: try (dump_pre_spatial; lia).
    all: try (dump_pre_spatial; assumption).
    + dump_pre_spatial. unfold count_upper_even_upto. simpl. reflexivity.
Qed.

(* Helper to extract Znth i l 0 from Znth i (l ++ [0]) 0 when 0 <= i < len. *)
Lemma znth_app_in : forall i l len,
  0 <= i < len -> Zlength l = len ->
  Znth i (l ++ 0 :: nil)%list 0 = Znth i l 0.
Proof.
  intros. apply app_Znth1. lia.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_1 : p098_count_upper_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)%list).
  - split_pures.
  all: try (dump_pre_spatial; lia).
  all: try (dump_pre_spatial; assumption).
    + dump_pre_spatial. (* (count + 1) = count_upper_even_upto (i+1) l *)
    rewrite H8.
    rewrite count_upto_succ by lia.
    rewrite app_Znth1 in H by (rewrite H13; lia).
    (* H: Znth i l 0 = 85 *)
    unfold is_even_index, is_upper_vowel.
    rewrite H. rewrite H4.
    simpl.
    simpl.
    lia.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_2 : p098_count_upper_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)%list).
  - split_pures.
  all: try (dump_pre_spatial; lia).
  all: try (dump_pre_spatial; assumption).
    + dump_pre_spatial. rewrite H6. rewrite count_upto_succ by lia.
    rewrite app_Znth1 in H by (rewrite H11; lia).
    unfold is_even_index, is_upper_vowel.
    rewrite H. rewrite H2.
    simpl. simpl. lia.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_3 : p098_count_upper_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)%list).
  - split_pures.
  all: try (dump_pre_spatial; lia).
  all: try (dump_pre_spatial; assumption).
    + dump_pre_spatial. rewrite H4. rewrite count_upto_succ by lia.
    rewrite app_Znth1 in H by (rewrite H9; lia).
    unfold is_even_index, is_upper_vowel.
    rewrite H. rewrite H0.
    simpl. simpl. lia.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_4 : p098_count_upper_entail_wit_2_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)%list).
  - split_pures.
  all: try (dump_pre_spatial; lia).
  all: try (dump_pre_spatial; assumption).
    + dump_pre_spatial. rewrite H5. rewrite count_upto_succ by lia.
    rewrite app_Znth1 in H by (rewrite H10; lia).
    unfold is_even_index, is_upper_vowel.
    rewrite H. rewrite H1.
    simpl. simpl. lia.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_5 : p098_count_upper_entail_wit_2_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)%list).
  - split_pures.
  all: try (dump_pre_spatial; lia).
  all: try (dump_pre_spatial; assumption).
    + dump_pre_spatial. rewrite H7. rewrite count_upto_succ by lia.
    rewrite app_Znth1 in H by (rewrite H12; lia).
    unfold is_even_index, is_upper_vowel.
    rewrite H. rewrite H3.
    simpl. simpl. lia.
Qed.

Lemma is_upper_vowel_false_of_ne : forall x,
  x <> 65 -> x <> 69 -> x <> 73 -> x <> 79 -> x <> 85 ->
  is_upper_vowel x = false.
Proof.
  intros x H65 H69 H73 H79 H85.
  unfold is_upper_vowel.
  repeat rewrite Bool.orb_false_iff.
  repeat split; apply Z.eqb_neq; assumption.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_6 : p098_count_upper_entail_wit_2_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)%list).
  - split_pures.
  all: try (dump_pre_spatial; lia).
  all: try (dump_pre_spatial; assumption).
    + (* Even index, not a vowel: count unchanged *)
    dump_pre_spatial.
    rewrite H8.
    rewrite count_upto_succ by lia.
    rewrite app_Znth1 in H, H0, H1, H2, H3 by (rewrite H13; lia).
    assert (is_upper_vowel (Znth i l 0) = false) as Huv.
    { apply is_upper_vowel_false_of_ne; assumption. }
    rewrite Huv. rewrite andb_false_r. lia.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_7 : p098_count_upper_entail_wit_2_7.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)%list).
  - split_pures.
  all: try (dump_pre_spatial; lia).
  all: try (dump_pre_spatial; assumption).
    + dump_pre_spatial. rewrite H3. rewrite count_upto_succ by lia.
    unfold is_even_index.
    assert (Z.eqb (Z.rem i 2) 0 = false) as Hef.
    { apply Z.eqb_neq. exact H. }
    rewrite Hef. simpl. lia.
Qed.

Lemma proof_of_p098_count_upper_return_wit_1 : p098_count_upper_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)%list).
  - split_pures.
    all: try (dump_pre_spatial; assumption).
    + dump_pre_spatial.
      assert (i = len) by lia. subst i.
      unfold problem_98_spec.
      rewrite H2.
      rewrite <- H7.
      apply count_upto_total.
Qed.
