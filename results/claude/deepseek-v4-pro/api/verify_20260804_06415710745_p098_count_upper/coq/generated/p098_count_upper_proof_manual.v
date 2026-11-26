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
From SimpleC.EE.CAV.verify_20260804_06415710745_p098_count_upper Require Import p098_count_upper_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p098_count_upper.
Local Open Scope sac.

(* ===== Helper lemmas ===== *)

Lemma count_upper_even_upto_nat_step : forall n l,
  count_upper_even_upto_nat (S n) l =
  count_upper_even_upto_nat n l +
  (if andb (is_even_index (Z.of_nat n)) (is_upper_vowel (Znth (Z.of_nat n) l 0)) then 1 else 0).
Proof.
  intros n l.
  unfold count_upper_even_upto_nat at 1.
  fold count_upper_even_upto_nat.
  destruct (andb (is_even_index (Z.of_nat n)) (is_upper_vowel (Znth (Z.of_nat n) l 0))); lia.
Qed.

Lemma count_upper_even_upto_step : forall i l,
  0 <= i ->
  count_upper_even_upto (i + 1) l =
  count_upper_even_upto i l +
  (if andb (is_even_index i) (is_upper_vowel (Znth i l 0)) then 1 else 0).
Proof.
  intros i l Hi.
  unfold count_upper_even_upto.
  rewrite Z2Nat.inj_add by lia.
  simpl (Z.to_nat 1).
  rewrite Nat.add_1_r.
  rewrite count_upper_even_upto_nat_step.
  rewrite Z2Nat.id by exact Hi.
  reflexivity.
Qed.

Lemma count_upper_even_upto_nat_bound : forall n l, count_upper_even_upto_nat n l <= Z.of_nat n.
Proof.
  intros n l. revert l. induction n as [|n' IH]; intros l.
  - simpl. lia.
  - rewrite count_upper_even_upto_nat_step.
    specialize (IH l).
    destruct (andb (is_even_index (Z.of_nat n')) (is_upper_vowel (Znth (Z.of_nat n') l 0))); lia.
Qed.

Lemma count_upper_even_upto_bound : forall i l, 0 <= i -> count_upper_even_upto i l <= i.
Proof.
  intros i l Hi.
  unfold count_upper_even_upto.
  pose proof (count_upper_even_upto_nat_bound (Z.to_nat i) l).
  rewrite Z2Nat.id in H by exact Hi.
  exact H.
Qed.

Lemma count_upper_even_upto_nat_app : forall m l x,
  Z.of_nat m <= Zlength l ->
  count_upper_even_upto_nat m (l ++ (x :: nil)) = count_upper_even_upto_nat m l.
Proof.
  induction m; intros l x Hle.
  - reflexivity.
  - rewrite !count_upper_even_upto_nat_step.
    assert (Z.of_nat m < Zlength l) by lia.
    rewrite IHm by lia.
    f_equal.
    rewrite app_Znth1 by (split; [apply Nat2Z.is_nonneg|lia]).
    reflexivity.
Qed.

Lemma count_upper_even_upto_app : forall n l x,
  0 <= n <= Zlength l ->
  count_upper_even_upto n (l ++ (x :: nil)) = count_upper_even_upto n l.
Proof.
  intros n l x [Hn Hle].
  unfold count_upper_even_upto.
  apply count_upper_even_upto_nat_app.
  rewrite Z2Nat.id by exact Hn.
  exact Hle.
Qed.

Lemma count_upper_even_from_app_singleton : forall i (l : list Z) (z : Z),
  count_upper_even_from i (l ++ (z :: nil)) =
  count_upper_even_from i l +
  (if andb (is_even_index (i + Zlength l)) (is_upper_vowel z) then 1 else 0).
Proof.
  intros i l z. revert i z. induction l as [|x xs IH]; intros i z.
  - unfold count_upper_even_from. simpl. rewrite Zlength_nil. replace (i + 0) with i by lia. lia.
  - simpl. rewrite IH.
    rewrite Zlength_cons. simpl.
    rewrite Z.add_succ_r.
    unfold Z.succ at 1.
    rewrite Z.add_assoc.
    assert (i + 1 + Zlength xs = i + Zlength xs + 1) by lia.
    rewrite H.
    reflexivity.
Qed.

Lemma count_upper_even_upto_eq_from : forall l,
  count_upper_even_upto (Zlength l) l = count_upper_even_from 0 l.
Proof.
  induction l as [|last l' IH] using rev_ind.
  - reflexivity.
  - rewrite Zlength_app. rewrite Zlength_cons. rewrite Zlength_nil. simpl.
    set (n := Zlength l').
    assert (Hn_nonneg : 0 <= n) by (unfold n; apply Zlength_nonneg).
    rewrite count_upper_even_upto_step by exact Hn_nonneg.
    assert (Znth n (l' ++ (last :: nil)) 0 = last) as Hznth.
    { rewrite app_Znth2 by (unfold n; lia).
      replace (n - Zlength l') with 0 by (unfold n; lia).
      simpl.
      reflexivity. }
    rewrite Hznth.
    rewrite count_upper_even_upto_app by (unfold n; lia).
    unfold n. rewrite IH.
    rewrite count_upper_even_from_app_singleton.
    rewrite Z.add_0_l.
    reflexivity.
Qed.

(* ===== Character classification lemmas ===== *)

Lemma is_even_index_true : forall i, Z.rem i 2 = 0 -> is_even_index i = true.
Proof.
  intros i Hrem. unfold is_even_index. apply Z.eqb_eq. exact Hrem.
Qed.

Lemma is_even_index_false : forall i, Z.rem i 2 <> 0 -> is_even_index i = false.
Proof.
  intros i Hrem. unfold is_even_index. apply Z.eqb_neq. exact Hrem.
Qed.

Lemma is_upper_vowel_65 : forall x, x = 65 -> is_upper_vowel x = true.
Proof. intros x Hx. subst x. unfold is_upper_vowel. simpl. reflexivity. Qed.

Lemma is_upper_vowel_69 : forall x, x = 69 -> is_upper_vowel x = true.
Proof. intros x Hx. subst x. unfold is_upper_vowel. simpl. reflexivity. Qed.

Lemma is_upper_vowel_73 : forall x, x = 73 -> is_upper_vowel x = true.
Proof. intros x Hx. subst x. unfold is_upper_vowel. simpl. reflexivity. Qed.

Lemma is_upper_vowel_79 : forall x, x = 79 -> is_upper_vowel x = true.
Proof. intros x Hx. subst x. unfold is_upper_vowel. simpl. reflexivity. Qed.

Lemma is_upper_vowel_85 : forall x, x = 85 -> is_upper_vowel x = true.
Proof. intros x Hx. subst x. unfold is_upper_vowel. simpl. reflexivity. Qed.

Lemma is_upper_vowel_not_any : forall x,
  x <> 65 -> x <> 69 -> x <> 73 -> x <> 79 -> x <> 85 ->
  is_upper_vowel x = false.
Proof.
  intros x H65 H69 H73 H79 H85.
  unfold is_upper_vowel.
  destruct (Z.eqb_spec x 65); [contradiction H65; auto|].
  destruct (Z.eqb_spec x 69); [contradiction H69; auto|].
  destruct (Z.eqb_spec x 73); [contradiction H73; auto|].
  destruct (Z.eqb_spec x 79); [contradiction H79; auto|].
  destruct (Z.eqb_spec x 85); [contradiction H85; auto|].
  reflexivity.
Qed.

Lemma Znth_app_l : forall (A : Type) (i : Z) (l1 l2 : list A) (d : A),
  0 <= i < Zlength l1 ->
  Znth i (app l1 l2) d = Znth i l1 d.
Proof.
  intros. apply app_Znth1. exact H.
Qed.

(* ===== Count step lemmas ===== *)

Lemma count_upper_even_upto_step_vowel : forall i l,
  0 <= i ->
  is_even_index i = true ->
  is_upper_vowel (Znth i l 0) = true ->
  count_upper_even_upto (i + 1) l = count_upper_even_upto i l + 1.
Proof.
  intros i l Hi Heven Hvowel.
  rewrite count_upper_even_upto_step by exact Hi.
  rewrite Heven, Hvowel. simpl. reflexivity.
Qed.

Lemma count_upper_even_upto_step_nonvowel : forall i l,
  0 <= i ->
  (is_even_index i = false \/ is_upper_vowel (Znth i l 0) = false) ->
  count_upper_even_upto (i + 1) l = count_upper_even_upto i l.
Proof.
  intros i l Hi [Hnot_even | Hnot_vowel].
  - rewrite count_upper_even_upto_step by exact Hi.
    rewrite Hnot_even. simpl. lia.
  - rewrite count_upper_even_upto_step by exact Hi.
    rewrite Hnot_vowel. rewrite andb_false_r. lia.
Qed.

(* ===== Safety witness proofs ===== *)

Lemma proof_of_p098_count_upper_safety_wit_11 : p098_count_upper_safety_wit_11.
Proof.
  pre_process.
  apply _derivable1_andp_intros.
  - apply dump_spatial_left. simpl.
    rewrite H10.
    pose proof (count_upper_even_upto_bound i l H6) as Hbound.
    apply Z.add_le_mono_r with (p := 1) in Hbound.
    assert (i + 1 <= len) as Hi1 by (apply Z.lt_le_incl; apply Z.lt_succ_diag_r; exact H5).
    apply Z.le_trans with (m := i + 1); [exact Hbound | ].
    apply Z.le_trans with (m := len); [exact Hi1 | apply Z.lt_le_incl; exact H8].
  - apply dump_spatial_left. simpl. lia.
Qed.

Lemma proof_of_p098_count_upper_safety_wit_13 : p098_count_upper_safety_wit_13.
Proof.
  pre_process.
  apply _derivable1_andp_intros.
  - apply dump_spatial_left. simpl.
    rewrite H10.
    pose proof (count_upper_even_upto_bound i l H6) as Hbound.
    apply Z.add_le_mono_r with (p := 1) in Hbound.
    assert (i + 1 <= len) as Hi1 by (apply Z.lt_le_incl; apply Z.lt_succ_diag_r; exact H5).
    apply Z.le_trans with (m := i + 1); [exact Hbound | ].
    apply Z.le_trans with (m := len); [exact Hi1 | apply Z.lt_le_incl; exact H8].
  - apply dump_spatial_left. simpl. lia.
Qed.

Lemma proof_of_p098_count_upper_safety_wit_15 : p098_count_upper_safety_wit_15.
Proof.
  pre_process.
  apply _derivable1_andp_intros.
  - apply dump_spatial_left. simpl.
    rewrite H10.
    pose proof (count_upper_even_upto_bound i l H6) as Hbound.
    apply Z.add_le_mono_r with (p := 1) in Hbound.
    assert (i + 1 <= len) as Hi1 by (apply Z.lt_le_incl; apply Z.lt_succ_diag_r; exact H5).
    apply Z.le_trans with (m := i + 1); [exact Hbound | ].
    apply Z.le_trans with (m := len); [exact Hi1 | apply Z.lt_le_incl; exact H8].
  - apply dump_spatial_left. simpl. lia.
Qed.

Lemma proof_of_p098_count_upper_safety_wit_17 : p098_count_upper_safety_wit_17.
Proof.
  pre_process.
  apply _derivable1_andp_intros.
  - apply dump_spatial_left. simpl.
    rewrite H10.
    pose proof (count_upper_even_upto_bound i l H6) as Hbound.
    apply Z.add_le_mono_r with (p := 1) in Hbound.
    assert (i + 1 <= len) as Hi1 by (apply Z.lt_le_incl; apply Z.lt_succ_diag_r; exact H5).
    apply Z.le_trans with (m := i + 1); [exact Hbound | ].
    apply Z.le_trans with (m := len); [exact Hi1 | apply Z.lt_le_incl; exact H8].
  - apply dump_spatial_left. simpl. lia.
Qed.

Lemma proof_of_p098_count_upper_safety_wit_19 : p098_count_upper_safety_wit_19.
Proof.
  pre_process.
  apply _derivable1_andp_intros.
  - apply dump_spatial_left. simpl.
    rewrite H10.
    pose proof (count_upper_even_upto_bound i l H6) as Hbound.
    apply Z.add_le_mono_r with (p := 1) in Hbound.
    assert (i + 1 <= len) as Hi1 by (apply Z.lt_le_incl; apply Z.lt_succ_diag_r; exact H5).
    apply Z.le_trans with (m := i + 1); [exact Hbound | ].
    apply Z.le_trans with (m := len); [exact Hi1 | apply Z.lt_le_incl; exact H8].
  - apply dump_spatial_left. simpl. lia.
Qed.

(* ===== Entailment witness proofs ===== *)

Lemma proof_of_p098_count_upper_entail_wit_1 : p098_count_upper_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
    cancel ((&("n")) # Int |-> len).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. unfold count_upper_even_upto. simpl. reflexivity.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_1 : p098_count_upper_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial.
      rewrite H3.
      apply count_upper_even_upto_step_vowel; try lia.
      * apply is_even_index_true. exact H2.
      * apply is_upper_vowel_85.
        rewrite Znth_app_l in H0 by (rewrite H5; lia).
        exact H0.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_2 : p098_count_upper_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial.
      rewrite H3.
      apply count_upper_even_upto_step_vowel; try lia.
      * apply is_even_index_true. exact H2.
      * apply is_upper_vowel_73.
        rewrite Znth_app_l in H0 by (rewrite H5; lia).
        exact H0.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_3 : p098_count_upper_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial.
      rewrite H3.
      apply count_upper_even_upto_step_vowel; try lia.
      * apply is_even_index_true. exact H2.
      * apply is_upper_vowel_65.
        rewrite Znth_app_l in H0 by (rewrite H5; lia).
        exact H0.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_4 : p098_count_upper_entail_wit_2_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial.
      rewrite H3.
      apply count_upper_even_upto_step_vowel; try lia.
      * apply is_even_index_true. exact H2.
      * apply is_upper_vowel_69.
        rewrite Znth_app_l in H0 by (rewrite H5; lia).
        exact H0.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_5 : p098_count_upper_entail_wit_2_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial.
      rewrite H3.
      apply count_upper_even_upto_step_vowel; try lia.
      * apply is_even_index_true. exact H2.
      * apply is_upper_vowel_79.
        rewrite Znth_app_l in H0 by (rewrite H5; lia).
        exact H0.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_6 : p098_count_upper_entail_wit_2_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial.
      rewrite H3.
      apply count_upper_even_upto_step_nonvowel; try lia.
      right.
      apply is_upper_vowel_not_any.
      * rewrite Znth_app_l in H0 by (rewrite H5; lia). exact H0.
      * rewrite Znth_app_l in H1 by (rewrite H5; lia). exact H1.
      * rewrite Znth_app_l in H2 by (rewrite H5; lia). exact H2.
      * rewrite Znth_app_l in H9 by (rewrite H5; lia). exact H9.
      * rewrite Znth_app_l in H8 by (rewrite H5; lia). exact H8.
Qed.

Lemma proof_of_p098_count_upper_entail_wit_2_7 : p098_count_upper_entail_wit_2_7.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial.
      rewrite H3.
      apply count_upper_even_upto_step_nonvowel; try lia.
      left.
      apply is_even_index_false.
      intro Hrem.
      apply H2.
      exact Hrem.
Qed.

(* ===== Return witness proof ===== *)

Lemma proof_of_p098_count_upper_return_wit_1 : p098_count_upper_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial.
      unfold problem_98_spec.
      rewrite H1.
      assert (i = Zlength l) by (rewrite H5; lia).
      subst i.
      rewrite count_upper_even_upto_eq_from.
      reflexivity.
Qed.