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
From SimpleC.EE.CAV.verify_20260721_1939525749_p034_unique Require Import p034_unique_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p034_unique.
Local Open Scope sac.

(* ===== Helper lemmas about sublist ===== *)

Lemma sublist_0_0_nil : forall (l : list Z), sublist 0 0 l = nil.
Proof. intros. apply Zsublist_nil. lia. Qed.

Lemma sublist_0_all : forall (l : list Z), sublist 0 (Zlength l) l = l.
Proof. intros. apply sublist_self. reflexivity. Qed.

Lemma sublist_0_succ : forall (l : list Z) (i : Z),
  0 <= i -> i < Zlength l ->
  sublist 0 (i + 1) l = sublist 0 i l ++ (Znth i l 0 :: nil).
Proof.
  intros l i Hi HiLt.
  rewrite (@sublist_split Z 0 (i + 1) i l) by lia.
  rewrite (@sublist_single Z 0 i l) by (split; auto).
  reflexivity.
Qed.

Lemma nth_In : forall {A : Type} (l : list A) (n : nat) (d : A),
  (n < length l)%nat -> In (nth n l d) l.
Proof.
  intros A l.
  induction l as [| x xs IH]; intros n d Hlt.
  - simpl in Hlt. lia.
  - simpl. destruct n as [| n'].
    + left. reflexivity.
    + right. apply IH. simpl in Hlt. lia.
Qed.

Lemma Znth_In : forall (l : list Z) (i : Z),
  0 <= i -> i < Zlength l -> In (Znth i l 0) l.
Proof.
  intros l i Hi HiLt.
  unfold Znth.
  apply nth_In.
  rewrite Zlength_correct in HiLt.
  assert (Hlt : (Z.to_nat i < length l)%nat).
  { rewrite Nat2Z.inj_lt. rewrite Z2Nat.id by lia. exact HiLt. }
  exact Hlt.
Qed.

(* ===== Helper lemmas about seen_values ===== *)

Lemma seen_values_aux_app : forall (seen a b : list Z),
  seen_values_aux seen (a ++ b) = seen_values_aux (seen_values_aux seen a) b.
Proof.
  intros seen a.
  revert seen.
  induction a as [| x xs IH]; intros seen b; simpl.
  - reflexivity.
  - destruct (in_dec Z.eq_dec x seen) as [Hin | Hnotin].
    + apply IH.
    + apply IH.
Qed.

Lemma seen_values_nil_eq : seen_values nil = nil.
Proof. reflexivity. Qed.

Lemma seen_values_snoc_notin : forall (a : list Z) (x : Z),
  ~ In x (seen_values a) -> seen_values (a ++ (x :: nil)) = seen_values a ++ (x :: nil).
Proof.
  intros a x Hnotin.
  unfold seen_values.
  rewrite seen_values_aux_app.
  simpl.
  destruct (in_dec Z.eq_dec x (seen_values_aux nil a)) as [Hin | Hnotin'].
  - exfalso. apply Hnotin. exact Hin.
  - reflexivity.
Qed.

Lemma seen_values_snoc_in : forall (a : list Z) (x : Z),
  In x (seen_values a) -> seen_values (a ++ (x :: nil)) = seen_values a.
Proof.
  intros a x Hin.
  unfold seen_values.
  rewrite seen_values_aux_app.
  simpl.
  destruct (in_dec Z.eq_dec x (seen_values_aux nil a)) as [Hin' | Hnotin'].
  - reflexivity.
  - exfalso. apply Hnotin'. exact Hin.
Qed.

Lemma NoDup_snoc : forall (l : list Z) (x : Z),
  NoDup l -> ~ In x l -> NoDup (l ++ (x :: nil)).
Proof.
  intros l x Hnd Hnotin.
  apply NoDup_app.
  - exact Hnd.
  - apply NoDup_cons. intro Hc. simpl in Hc. tauto. apply NoDup_nil.
  - intros y Hy. simpl. intro Hyeq. destruct Hyeq as [Heq | Hcontra].
    + subst y. apply Hnotin. exact Hy.
    + contradiction.
Qed.

Lemma seen_values_aux_NoDup : forall (seen rest : list Z),
  NoDup seen -> NoDup (seen_values_aux seen rest).
Proof.
  intros seen rest.
  revert seen.
  induction rest as [| x xs IH]; intro seen; intro Hnd; simpl.
  - exact Hnd.
  - destruct (in_dec Z.eq_dec x seen) as [Hin | Hnotin].
    + apply IH. exact Hnd.
    + apply IH. apply NoDup_snoc; auto.
Qed.

Lemma seen_values_NoDup : forall (l : list Z), NoDup (seen_values l).
Proof.
  intros l. unfold seen_values. apply seen_values_aux_NoDup. apply NoDup_nil.
Qed.

Lemma seen_values_aux_in_iff : forall (seen rest : list Z) (z : Z),
  In z (seen_values_aux seen rest) <-> In z seen \/ In z rest.
Proof.
  intros seen rest. revert seen.
  induction rest as [| x xs IH]; intros seen z; simpl.
  - split.
    + intro H. left. exact H.
    + intro H. destruct H as [H | H']. exact H. contradiction.
  - destruct (in_dec Z.eq_dec x seen) as [Hin | Hnotin]; simpl.
    + rewrite IH. split.
      * intro H. destruct H as [Hs | Hr]; [left; exact Hs | right; right; exact Hr].
      * intro H. destruct H as [Hs | [Hx | Hr]].
        -- left. exact Hs.
        -- left. subst z. exact Hin.
        -- right. exact Hr.
    + rewrite IH. split.
      * intro H. destruct H as [Hs | Hr].
        -- assert (Happ : In z seen \/ In z (x :: nil)).
           { apply in_app_or. exact Hs. }
           destruct Happ as [Ha | Hb].
           ++ left. exact Ha.
           ++ simpl in Hb. destruct Hb as [Hc | Hd].
              ** right. left. exact Hc.
              ** contradiction.
        -- right. right. exact Hr.
      * intro H. destruct H as [Hs | [Hx | Hr]].
        -- left. apply in_or_app. left. exact Hs.
        -- left. apply in_or_app. right. simpl. left. exact Hx.
        -- right. exact Hr.
Qed.


Lemma seen_values_in_iff : forall (l : list Z) (z : Z),
  In z (seen_values l) <-> In z l.
Proof.
  intros l z. unfold seen_values.
  rewrite seen_values_aux_in_iff.
  split.
  - intro H. destruct H as [Hs | Hr]; [simpl in Hs; contradiction | exact Hr].
  - intro Hin. right. exact Hin.
Qed.

(* ===== Witness proofs ===== *)

Lemma proof_of_contains_entail_wit_1 : contains_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - split_pures.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial.
      unfold list_not_contains. rewrite sublist_0_0_nil. simpl. tauto.
Qed.

Lemma proof_of_contains_entail_wit_2 : contains_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold list_not_contains.
      rewrite (sublist_0_succ l i).
      * intro Hin. apply in_app_or in Hin. destruct Hin as [Hin1 | Hin2].
        -- exact (H6 Hin1).
        -- simpl in Hin2. destruct Hin2 as [Heq | Hf].
           ++ assert (Hi0 : i - 0 = i) by lia. rewrite Hi0 in H. exact (H Heq).
           ++ exact Hf.
      * lia.
      * rewrite <- H3. exact H0.
Qed.

Lemma proof_of_contains_return_wit_1 : contains_return_wit_1.
Proof.
  pre_process.
  Right.
  split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      unfold list_not_contains, list_contains.
      assert (Hi : i = n_pre) by lia.
      subst i.
      rewrite H2 in H5.
      rewrite sublist_0_all in H5.
      exact H5.
    + dump_pre_spatial. exact H2.
Qed.

Lemma proof_of_contains_return_wit_2 : contains_return_wit_2.
Proof.
  pre_process.
  Left.
  split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - split_pures.
    + dump_pre_spatial. discriminate.
    + dump_pre_spatial.
      unfold list_contains.
      rewrite <- H.
      apply Znth_In.
      * lia.
      * lia.
    + dump_pre_spatial. exact H3.
Qed.

Lemma proof_of_p034_unique_entail_wit_1 : p034_unique_entail_wit_1.
Proof.
  pre_process.
  Exists nil.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 l_size_pre).
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - cancel (IntArray.undef_seg retval_2 0 l_size_pre).
    cancel (IntArray.full l_pre l_size_pre input_l).
    cancel ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval_2).
    cancel ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
  - split_pures; dump_pre_spatial;
    try (exact H0); try (exact H); try (exact H1); try (exact H3);
    try lia; try (rewrite Zlength_nil; reflexivity);
    try (unfold unique_first_loop;
         try (rewrite (sublist_0_0_nil input_l));
         try rewrite seen_values_nil_eq;
         repeat (split; try lia; try reflexivity)).
Qed.

Lemma proof_of_p034_unique_entail_wit_2_1 : p034_unique_entail_wit_2_1.
Proof.
  pre_process.
  Exists (output_l_2 ++ (Znth i input_l 0 :: nil)).
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.undef_seg data (output_size + 1) l_size_pre).
    cancel (IntArray.seg data 0 (output_size + 1) (app output_l_2 (cons (Znth i input_l 0) nil))).
  - split_pures; dump_pre_spatial;
    try (exact H4); try (exact H5); try (exact H6); try (exact H8);
    try lia;
    try (rewrite Zlength_app, Zlength_cons, Zlength_nil; rewrite H2; lia).
    all: unfold unique_first_loop in H14; unfold unique_first_loop;
         split; [lia |
           destruct H14 as [Hr Hsv]; rewrite Hsv;
           rewrite (sublist_0_succ input_l i);
           [ symmetry; apply seen_values_snoc_notin;
             unfold list_not_contains in H1; rewrite Hsv in H1; exact H1
           | lia | lia ]].
Qed.

Lemma proof_of_p034_unique_entail_wit_2_2 : p034_unique_entail_wit_2_2.
Proof.
  pre_process.
  Exists output_l_2.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.undef_seg data output_size l_size_pre).
    cancel (IntArray.seg data 0 output_size output_l_2).
  - split_pures; dump_pre_spatial;
    try (exact H4); try (exact H5); try (exact H6); try (exact H8);
    try (exact H2); try lia.
    all: unfold unique_first_loop in H14; unfold unique_first_loop;
         split; [lia |
           destruct H14 as [Hr Hsv]; rewrite Hsv;
           rewrite (sublist_0_succ input_l i);
           [ symmetry; apply seen_values_snoc_in;
             unfold list_contains in H1; rewrite Hsv in H1; exact H1
           | lia | lia ]].
Qed.

Lemma proof_of_p034_unique_return_wit_1 : p034_unique_return_wit_1.
Proof.
  pre_process.
  Exists sorted_full_l sorted_l output_size_2 data_2.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data_2).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int |-> output_size_2).
    cancel (IntArray.full data_2 l_size_pre sorted_full_l).
  - split_pures; dump_pre_spatial;
    try (exact H5); try (exact H6); try (exact H12); try (exact H);
    try (exact H0); try (exact H1); try lia.
    all: unfold problem_34_spec;
         assert (Hi : i = l_size_pre) by lia; subst i;
         unfold unique_first_loop in H14;
         destruct H14 as [Hr Hsv];
         rewrite H9 in Hsv; rewrite sublist_0_all in Hsv;
         repeat split;
      [ unfold sorted_int_list_by in H2;
        destruct (Z.eqb 1 0) eqn:Heq; [ discriminate | exact H2 ]
      | apply Permutation_NoDup; [ exact H3 | rewrite Hsv; apply seen_values_NoDup ]
      | intro z; rewrite seen_values_in_iff; split;
        [ intro Hz; apply Permutation_in with (l := output_l_2);
          [ exact H3 | rewrite Hsv; exact Hz ]
        | intro Hz; apply Permutation_in with (l := sorted_l);
          [ apply Permutation_sym; exact H3 | exact Hz ] ] ].
Qed.
