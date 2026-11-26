Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
Require Import Coq.Sorting.Sorted.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260622_18502922682_p034_unique Require Import p034_unique_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p034_unique.
Local Open Scope sac.

(* ===== Auxiliary lemmas about seen_values ===== *)

Lemma seen_values_aux_app : forall l1 l2 seen,
  seen_values_aux seen (l1 ++ l2) =
  seen_values_aux (seen_values_aux seen l1) l2.
Proof.
  induction l1 as [| x xs IH]; intros l2 seen; simpl; auto.
  destruct (in_dec Z.eq_dec x seen); auto.
Qed.

Lemma seen_values_aux_in_seen : forall l seen,
  forall z, In z seen -> In z (seen_values_aux seen l).
Proof.
  induction l as [| x xs IH]; intros seen z Hz; simpl; auto.
  destruct (in_dec Z.eq_dec x seen).
  - apply IH; auto.
  - apply IH. apply in_or_app. left; auto.
Qed.

Lemma seen_values_aux_subset : forall l seen,
  forall z, In z (seen_values_aux seen l) -> In z seen \/ In z l.
Proof.
  induction l as [| x xs IH]; intros seen z Hin; simpl in *; auto.
  destruct (in_dec Z.eq_dec x seen).
  - destruct (IH _ _ Hin) as [|]; auto.
  - destruct (IH _ _ Hin) as [Hs|]; auto.
    apply in_app_or in Hs. destruct Hs as [|[->|[]]]; auto.
Qed.

Lemma NoDup_snoc : forall (l : list Z) x,
  NoDup l -> ~ In x l -> NoDup (l ++ x :: nil).
Proof.
  induction l as [| y ys IH]; intros x Hnd Hnin; simpl in *.
  - constructor.
    + intros [].
    + constructor.
  - inversion Hnd; subst.
    constructor.
    + intros Hin. apply in_app_or in Hin. destruct Hin as [Hin|[Hin|[]]].
      * contradiction.
      * subst y. apply Hnin. left; reflexivity.
    + apply IH; auto.
Qed.

Lemma seen_values_aux_NoDup : forall l seen,
  NoDup seen -> NoDup (seen_values_aux seen l).
Proof.
  induction l as [| x xs IH]; intros seen Hnd; simpl; auto.
  destruct (in_dec Z.eq_dec x seen).
  - apply IH; auto.
  - apply IH. apply NoDup_snoc; auto.
Qed.

Lemma seen_values_NoDup : forall l, NoDup (seen_values l).
Proof.
  intros. unfold seen_values. apply seen_values_aux_NoDup. constructor.
Qed.

Lemma seen_values_aux_complete : forall l seen z,
  In z (seen ++ l) -> In z (seen_values_aux seen l).
Proof.
  induction l as [| x xs IH]; intros seen z Hin.
  - rewrite app_nil_r in Hin. simpl. auto.
  - simpl. destruct (in_dec Z.eq_dec x seen) as [Hxs|Hxs].
    + apply IH. apply in_app_or in Hin. apply in_or_app.
      destruct Hin as [Hz | [Hz | Hz]].
      * left; auto.
      * left; subst; auto.
      * right; auto.
    + apply IH.
      rewrite <- app_assoc. simpl.
      apply in_app_or in Hin. apply in_or_app.
      destruct Hin as [Hz | Hz].
      * left; auto.
      * right; auto.
Qed.

Lemma seen_values_In : forall l z, In z (seen_values l) <-> In z l.
Proof.
  intros l z. unfold seen_values. split; intros H.
  - apply seen_values_aux_subset in H. destruct H as [[]|]; auto.
  - apply seen_values_aux_complete. simpl. auto.
Qed.

(* ===== Sublist helpers ===== *)

Lemma sublist_extend_one : forall (l : list Z) i,
  0 <= i < Zlength l ->
  sublist 0 (i + 1) l = sublist 0 i l ++ (Znth i l 0 :: nil).
Proof.
  intros l i Hi.
  rewrite (sublist_split 0 (i + 1) i l) by lia.
  f_equal.
  apply sublist_single. lia.
Qed.

(* ===== contains proofs ===== *)

Lemma proof_of_contains_entail_wit_1 : contains_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z) l.
  entailer!.
  - rewrite IntArray.seg_empty.
    entailer!.
  - unfold list_not_contains; simpl; intros [].
Qed.

Lemma proof_of_contains_entail_wit_2 : contains_entail_wit_2.
Proof.
  pre_process.
  Exists l1_2 (tail l2_2).
  entailer!.
  - sep_apply_l_atomic (IntArray.seg_merge_to_seg a_pre 0 i n_pre l1_2 l2_2).
    + dump_pre_spatial; lia.
    + rewrite <- H1. cancel.
  - destruct l2_2 as [| h t].
    + rewrite app_nil_r in H1. rewrite H1 in H5. lia.
    + rewrite Z.sub_diag in H. rewrite Znth0_cons in H. subst h.
      rewrite H1. reflexivity.
Qed.

Lemma proof_of_contains_entail_wit_3 : contains_entail_wit_3.
Proof.
  pre_process.
  destruct l2_2 as [| h t].
  { rewrite app_nil_r in H1. rewrite H1 in H5. lia. }
  rewrite Z.sub_diag in H. rewrite Znth0_cons in H.
  assert (Hlen : Zlength (h :: t) = n_pre - i).
  { rewrite H1 in H5. rewrite Zlength_app in H5. lia. }
  Exists (l1_2 ++ (h :: nil)) t.
  entailer!.
  - sep_apply (IntArray.seg_split_to_seg a_pre i (i+1) n_pre (h :: t)); try lia.
    replace (i + 1 - i) with 1 by lia.
    rewrite sublist_cons1 by lia.
    replace (1 - 1) with 0 by lia.
    rewrite Zsublist_nil by lia.
    rewrite sublist_cons2 by lia.
    replace (n_pre - i - 1) with (n_pre - (i + 1)) by lia.
    rewrite sublist_self by (rewrite Zlength_cons in Hlen; lia).
    sep_apply (IntArray.seg_merge_to_seg a_pre 0 i (i+1) l1_2 (h :: nil)); try lia.
    entailer!.
  - unfold list_not_contains in *. intros Hin.
    apply in_app_or in Hin. destruct Hin as [Hin | [Heq | []]].
    + apply H6; auto.
    + apply H; auto.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
  - rewrite H1. rewrite <- app_assoc. simpl. reflexivity.
Qed.

Lemma proof_of_contains_return_wit_1 : contains_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = n_pre) by lia.
  rewrite Hi in *.
  rewrite H0 in H4. rewrite Zlength_app in H4.
  assert (Hl2 : l2 = nil).
  { destruct l2; auto. rewrite Zlength_cons in H4. pose proof Zlength_nonneg l2. lia. }
  subst l2.
  rewrite app_nil_r in H0. subst l.
  Right.
  entailer!.
  - sep_apply (IntArray.seg_merge_to_seg a_pre 0 n_pre n_pre l1 (@nil Z)); try lia.
    rewrite app_nil_r. entailer!.
Qed.

Lemma proof_of_contains_return_wit_2 : contains_return_wit_2.
Proof.
  pre_process.
  Left.
  entailer!.
  unfold list_contains. rewrite H. apply in_or_app. right. left. reflexivity.
Qed.

(* ===== p034_unique proofs ===== *)

Lemma proof_of_p034_unique_entail_wit_1 : p034_unique_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  entailer!.
  - rewrite IntArray.seg_empty.
    sep_apply IntArray.undef_full_to_undef_seg.
    entailer!.
  - split.
    + split; [lia | pose proof Zlength_nonneg input_l; lia].
    + unfold seen_values. rewrite Zsublist_nil by lia. reflexivity.
Qed.

Lemma proof_of_p034_unique_entail_wit_2_1 : p034_unique_entail_wit_2_1.
Proof.
  pre_process.
  Exists (unique_l_2 ++ (Znth i input_l 0 :: nil)).
  entailer!.
  - destruct H13 as [_ Heq].
    unfold seen_values in Heq.
    split.
    + lia.
    + rewrite (sublist_extend_one input_l i) by lia.
      rewrite Heq.
      unfold seen_values.
      rewrite seen_values_aux_app.
      simpl.
      destruct (in_dec Z.eq_dec (Znth i input_l 0) (seen_values_aux nil (sublist 0 i input_l))) as [Hin|_].
      * rewrite <- Heq in Hin. unfold list_not_contains in H1. contradiction.
      * reflexivity.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
Qed.

Lemma proof_of_p034_unique_entail_wit_2_2 : p034_unique_entail_wit_2_2.
Proof.
  pre_process.
  Exists unique_l_2.
  entailer!.
  destruct H13 as [_ Heq].
  unfold seen_values in Heq.
  split.
  - lia.
  - rewrite (sublist_extend_one input_l i) by lia.
    rewrite Heq.
    unfold seen_values.
    rewrite seen_values_aux_app.
    simpl.
    destruct (in_dec Z.eq_dec (Znth i input_l 0) (seen_values_aux nil (sublist 0 i input_l))) as [_|Hnin].
    + reflexivity.
    + rewrite <- Heq in Hnin. unfold list_contains in H1. contradiction.
Qed.

Lemma proof_of_p034_unique_return_wit_1 : p034_unique_return_wit_1.
Proof.
  pre_process.
  Exists sorted_full_l sorted_l output_size_2 data_2.
  entailer!.
  (* Need: problem_34_spec input_l sorted_l *)
  assert (Hi: i = l_size_pre) by lia.
  destruct H14 as [_ Hunique_eq].
  rewrite Hi in Hunique_eq.
  rewrite sublist_self in Hunique_eq by lia.
  unfold problem_34_spec.
  split; [| split].
  - unfold sorted_int_list_by in H2.
    simpl in H2. exact H2.
  - eapply Permutation_NoDup; [exact H3|].
    rewrite Hunique_eq. apply seen_values_NoDup.
  - intros z.
    split; intros HIn.
    + apply (Permutation_in _ H3).
      rewrite Hunique_eq. apply (proj2 (seen_values_In input_l z)). auto.
    + apply (Permutation_in _ (Permutation_sym H3)) in HIn.
      rewrite Hunique_eq in HIn.
      apply (proj1 (seen_values_In input_l z)). auto.
Qed.
