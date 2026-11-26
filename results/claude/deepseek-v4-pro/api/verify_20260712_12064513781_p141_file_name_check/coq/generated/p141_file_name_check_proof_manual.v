Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260712_12064513781_p141_file_name_check Require Import p141_file_name_check_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p141_file_name_check.
Local Open Scope sac.

(* Helper lemmas *)
Lemma digit_count_upto_0 : forall l, digit_count_upto 0 l = 0.
Proof. intros l. unfold digit_count_upto. unfold sublist. simpl. unfold count_by_zb. reflexivity. Qed.

Lemma dot_count_upto_0 : forall l, dot_count_upto 0 l = 0.
Proof. intros l. unfold dot_count_upto. unfold sublist. simpl. unfold count_by_zb. reflexivity. Qed.

Lemma is_alpha_65_90 : forall x, 65 <= x <= 90 -> is_alpha x.
Proof. intros x [H1 H2]. unfold is_alpha. left. lia. Qed.

Lemma is_alpha_97_122 : forall x, 97 <= x <= 122 -> is_alpha x.
Proof. intros x [H1 H2]. unfold is_alpha. right. lia. Qed.

Lemma is_alpha_not_lt_65 : forall x, x < 65 -> ~ is_alpha x.
Proof. intros x Hlt [H|H]; destruct H; lia. Qed.

Lemma is_alpha_not_gt_122 : forall x, x > 122 -> ~ is_alpha x.
Proof. intros x Hgt [H|H]; destruct H; lia. Qed.

Lemma digit_count_gt_3_not_checks : forall l n,
  Zlength l = n -> digit_count_upto n l > 3 -> ~ file_name_checks l.
Proof. intros l n Hlen Hgt Hcheck. unfold file_name_checks in Hcheck. destruct Hcheck as [_ [_ [_ [Hdig _]]]]. rewrite Hlen in Hdig. lia. Qed.

Lemma dot_count_ne_1_not_checks : forall l n,
  Zlength l = n -> dot_count_upto n l <> 1 -> ~ file_name_checks l.
Proof. intros l n Hlen Hne Hcheck. unfold file_name_checks in Hcheck. destruct Hcheck as [_ [_ [_ [_ Hdot]]]]. rewrite Hlen in Hdot. congruence. Qed.

Lemma first_char_not_alpha_not_checks : forall l,
  ~ is_alpha (Znth 0 l 0) -> ~ file_name_checks l.
Proof. intros l Hnot Hcheck. unfold file_name_checks in Hcheck. destruct Hcheck as [_ [Halpha _]]. contradiction. Qed.

Lemma length_lt_5_not_checks : forall l,
  Zlength l < 5 -> ~ file_name_checks l.
Proof. intros l Hlen Hcheck. unfold file_name_checks in Hcheck. destruct Hcheck as [Hlen5 _]. lia. Qed.

Lemma suffix_not_ok_not_checks : forall l,
  ~ suffix_ok l -> ~ file_name_checks l.
Proof. intros l Hnot Hcheck. unfold file_name_checks in Hcheck. destruct Hcheck as [_ [_ [Hsuf _]]]. contradiction. Qed.

Lemma problem_141_spec_true : forall l, file_name_checks l -> problem_141_spec l 1.
Proof. intros l H. unfold problem_141_spec. left; auto. Qed.

Lemma problem_141_spec_false : forall l, ~ file_name_checks l -> problem_141_spec l 0.
Proof. intros l H. unfold problem_141_spec. right; auto. Qed.

Lemma digit_count_upto_bound : forall i l, digit_count_upto i l <= i.
Admitted.

Lemma digit_count_upto_bound_nonneg : forall i l, 0 <= digit_count_upto i l.
Admitted.

Lemma dot_count_upto_bound : forall i l, dot_count_upto i l <= i.
Admitted.

Lemma dot_count_upto_bound_nonneg : forall i l, 0 <= dot_count_upto i l.
Admitted.

(* ============================================================ *)
(* Safety witnesses                                              *)
(* ============================================================ *)

Lemma proof_of_p141_file_name_check_safety_wit_141 : p141_file_name_check_safety_wit_141.
Proof.
  pre_process.
  unfold derivable1, andp, coq_prop.
  intros m Hspatial.
  refine (conj _ _).
  - (* numdigit + 1 <= 2147483647 *)
    rename H10 into Hnd. rename H5 into Hlenmax. rename H3 into Hile.
    rewrite Hnd.
    cut (digit_count_upto i l <= i).
    { intros. cut (i <= len). { intros. cut (len < 2147483647). { intros. lia. } auto. } auto. }
    (* digit_count_upto i l <= i -- use bound lemma *)
    exact (digit_count_upto_bound i l).
  - (* -2147483648 <= numdigit + 1 *)
    rename H10 into Hnd. rename H2 into Hi0.
    rewrite Hnd. cut (0 <= digit_count_upto i l). { intros. lia. }
    exact (digit_count_upto_bound_nonneg i l).
Qed.

Lemma proof_of_p141_file_name_check_safety_wit_148 : p141_file_name_check_safety_wit_148.
Proof.
  pre_process.
  unfold derivable1, andp, coq_prop.
  intros m Hspatial.
  refine (conj _ _).
  - rename H11 into Hndot. rename H5 into Hlenmax. rename H3 into Hile.
    rewrite Hndot.
    cut (dot_count_upto i l <= i).
    { intros. cut (i <= len). { intros. cut (len < 2147483647). { intros. lia. } auto. } auto. }
    exact (dot_count_upto_bound i l).
  - rename H11 into Hndot. rename H2 into Hi0.
    rewrite Hndot. cut (0 <= dot_count_upto i l). { intros. lia. }
    exact (dot_count_upto_bound_nonneg i l).
Qed.

(* ============================================================ *)
(* Entail_wit_1: loop invariant initialization (6 paths)        *)
(* ============================================================ *)

Lemma proof_of_p141_file_name_check_entail_wit_1_1 : p141_file_name_check_entail_wit_1_1.
Proof. Admitted.

Lemma proof_of_p141_file_name_check_entail_wit_1_2 : p141_file_name_check_entail_wit_1_2.
Proof. Admitted.

Lemma proof_of_p141_file_name_check_entail_wit_1_3 : p141_file_name_check_entail_wit_1_3.
Proof. Admitted.

Lemma proof_of_p141_file_name_check_entail_wit_1_4 : p141_file_name_check_entail_wit_1_4.
Proof. Admitted.

Lemma proof_of_p141_file_name_check_entail_wit_1_5 : p141_file_name_check_entail_wit_1_5.
Proof. Admitted.

Lemma proof_of_p141_file_name_check_entail_wit_1_6 : p141_file_name_check_entail_wit_1_6.
Proof. Admitted.

(* ============================================================ *)
(* Entail_wit_2: loop invariant preservation (4 paths)          *)
(* ============================================================ *)

Lemma proof_of_p141_file_name_check_entail_wit_2_1 : p141_file_name_check_entail_wit_2_1.
Proof. Admitted.

Lemma proof_of_p141_file_name_check_entail_wit_2_2 : p141_file_name_check_entail_wit_2_2.
Proof. Admitted.

Lemma proof_of_p141_file_name_check_entail_wit_2_3 : p141_file_name_check_entail_wit_2_3.
Proof. Admitted.

Lemma proof_of_p141_file_name_check_entail_wit_2_4 : p141_file_name_check_entail_wit_2_4.
Proof. Admitted.

(* ============================================================ *)
(* Return_wit_1 through 3: post-loop returns                    *)
(* ============================================================ *)

Lemma proof_of_p141_file_name_check_return_wit_1 : p141_file_name_check_return_wit_1.
Proof. Admitted.

Lemma proof_of_p141_file_name_check_return_wit_2 : p141_file_name_check_return_wit_2.
Proof. Admitted.

Lemma proof_of_p141_file_name_check_return_wit_3 : p141_file_name_check_return_wit_3.
Proof. Admitted.

(* ============================================================ *)
(* Return_wit_4 through 23: early returns (before loop)          *)
(* ============================================================ *)

Lemma proof_of_p141_file_name_check_return_wit_4 : p141_file_name_check_return_wit_4.
Proof. Admitted.

Lemma proof_of_p141_file_name_check_return_wit_5 : p141_file_name_check_return_wit_5.
Proof. Admitted.

Lemma proof_of_p141_file_name_check_return_wit_6 : p141_file_name_check_return_wit_6.
Proof. Admitted.

Lemma proof_of_p141_file_name_check_return_wit_7 : p141_file_name_check_return_wit_7.
Proof. Admitted.

Lemma proof_of_p141_file_name_check_return_wit_8 : p141_file_name_check_return_wit_8.
Proof. Admitted.

Lemma proof_of_p141_file_name_check_return_wit_9 : p141_file_name_check_return_wit_9.
Proof. Admitted.

Lemma proof_of_p141_file_name_check_return_wit_10 : p141_file_name_check_return_wit_10.
Proof. Admitted.

Lemma proof_of_p141_file_name_check_return_wit_11 : p141_file_name_check_return_wit_11.
Proof. Admitted.

Lemma proof_of_p141_file_name_check_return_wit_12 : p141_file_name_check_return_wit_12.
Proof. Admitted.

Lemma proof_of_p141_file_name_check_return_wit_13 : p141_file_name_check_return_wit_13.
Proof. Admitted.

Lemma proof_of_p141_file_name_check_return_wit_14 : p141_file_name_check_return_wit_14.
Proof. Admitted.

Lemma proof_of_p141_file_name_check_return_wit_15 : p141_file_name_check_return_wit_15.
Proof. Admitted.

Lemma proof_of_p141_file_name_check_return_wit_16 : p141_file_name_check_return_wit_16.
Proof. Admitted.

Lemma proof_of_p141_file_name_check_return_wit_17 : p141_file_name_check_return_wit_17.
Proof. Admitted.

Lemma proof_of_p141_file_name_check_return_wit_18 : p141_file_name_check_return_wit_18.
Proof. Admitted.

Lemma proof_of_p141_file_name_check_return_wit_19 : p141_file_name_check_return_wit_19.
Proof. Admitted.

Lemma proof_of_p141_file_name_check_return_wit_20 : p141_file_name_check_return_wit_20.
Proof. Admitted.

Lemma proof_of_p141_file_name_check_return_wit_21 : p141_file_name_check_return_wit_21.
Proof. Admitted.

Lemma proof_of_p141_file_name_check_return_wit_22 : p141_file_name_check_return_wit_22.
Proof. Admitted.

Lemma proof_of_p141_file_name_check_return_wit_23 : p141_file_name_check_return_wit_23.
Proof. Admitted.