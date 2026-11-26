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
From SimpleC.EE.CAV.verify_20260712_06074114237_p034_unique Require Import p034_unique_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p034_unique.
Local Open Scope sac.

(* ------------------------------------------------------------------ *)
(* Helper lemmas about the reference dedup function [seen_values].     *)
(* These are pure mathematical facts about the read-only spec in the   *)
(* deps library; they are used to discharge the manual VCs below.      *)
(* ------------------------------------------------------------------ *)

Lemma seen_values_aux_app : forall (l1 acc l2 : list Z),
  seen_values_aux acc (l1 ++ l2) =
  seen_values_aux (seen_values_aux acc l1) l2.
Proof.
  induction l1 as [| x xs IH]; intros acc l2; simpl.
  - reflexivity.
  - destruct (in_dec Z.eq_dec x acc); apply IH.
Qed.

Lemma seen_values_snoc : forall (l : list Z) (x : Z),
  seen_values (l ++ x :: nil) =
  (if in_dec Z.eq_dec x (seen_values l)
   then seen_values l
   else seen_values l ++ x :: nil).
Proof.
  intros l x. unfold seen_values.
  rewrite seen_values_aux_app.
  remember (seen_values_aux nil l) as acc.
  simpl. reflexivity.
Qed.

Lemma seen_values_aux_In : forall (l acc : list Z) (z : Z),
  In z (seen_values_aux acc l) <-> In z acc \/ In z l.
Proof.
  induction l as [| x xs IH]; intros acc z; simpl.
  - tauto.
  - destruct (in_dec Z.eq_dec x acc) as [Hin | Hnin].
    + rewrite IH. split.
      * intros [H | H]; [ left; exact H | right; right; exact H ].
      * intros [H | [H | H]].
        -- left; exact H.
        -- subst z; left; exact Hin.
        -- right; exact H.
    + rewrite IH, in_app_iff. simpl. tauto.
Qed.

Lemma seen_values_In : forall (l : list Z) (z : Z),
  In z (seen_values l) <-> In z l.
Proof.
  intros l z. unfold seen_values.
  rewrite seen_values_aux_In. simpl. tauto.
Qed.

Lemma NoDup_snoc : forall (l : list Z) (x : Z),
  NoDup l -> ~ In x l -> NoDup (l ++ x :: nil).
Proof.
  induction l as [| a l IH]; intros x H Hnin; simpl.
  - apply NoDup_cons; [ simpl; tauto | apply NoDup_nil ].
  - apply NoDup_cons_iff in H. destruct H as [Hna Hnd].
    apply NoDup_cons.
    + rewrite in_app_iff. simpl. intros [Hc | [Hc | Hc]].
      * apply Hna; exact Hc.
      * apply Hnin; left; symmetry; exact Hc.
      * exact Hc.
    + apply IH; [ exact Hnd | ]. intro Hc. apply Hnin; right; exact Hc.
Qed.

Lemma seen_values_aux_NoDup : forall (l acc : list Z),
  NoDup acc -> NoDup (seen_values_aux acc l).
Proof.
  induction l as [| x xs IH]; intros acc H; simpl.
  - exact H.
  - destruct (in_dec Z.eq_dec x acc) as [Hin | Hnin].
    + apply IH; exact H.
    + apply IH. apply NoDup_snoc; [ exact H | exact Hnin ].
Qed.

Lemma seen_values_NoDup : forall (l : list Z), NoDup (seen_values l).
Proof.
  intros l. unfold seen_values. apply seen_values_aux_NoDup. apply NoDup_nil.
Qed.

Lemma Znth_In_Z : forall (l : list Z) (i : Z) (d : Z),
  0 <= i < Zlength l -> In (Znth i l d) l.
Proof.
  intros l i d [H0 H1]. unfold Znth. apply nth_In.
  rewrite Nat2Z.inj_lt.
  rewrite Z2Nat.id by lia.
  rewrite <- Zlength_correct.
  exact H1.
Qed.

(* [sublist] one-step extension used by the loop-step VCs. *)
Lemma sublist_extend : forall (l : list Z) (i : Z),
  0 <= i < Zlength l ->
  sublist 0 (i + 1) l = sublist 0 i l ++ Znth i l 0 :: nil.
Proof.
  intros l i Hi.
  rewrite (sublist_split 0 (i + 1) i l) by lia.
  rewrite (sublist_single 0 i l) by lia.
  reflexivity.
Qed.

(* ------------------------------------------------------------------ *)
(* Manual VCs.                                                         *)
(* ------------------------------------------------------------------ *)

Lemma proof_of_contains_entail_wit_1 : contains_entail_wit_1.
Proof.
  pre_process.
  assert (Hgoal : list_not_contains x_pre (sublist 0 0 l)).
  { unfold list_not_contains. change (sublist 0 0 l) with (@nil Z). simpl. tauto. }
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; solve [ lia | assumption | exact Hgoal ].
Qed.

Lemma proof_of_contains_entail_wit_2 : contains_entail_wit_2.
Proof.
  pre_process.
  assert (Hgoal : list_not_contains x_pre (sublist 0 (i + 1) l)).
  { assert (Hni : list_not_contains x_pre (sublist 0 i l)) by assumption.
    assert (Hneq : Znth (i - 0) l 0 <> x_pre) by assumption.
    replace (i - 0) with i in Hneq by lia.
    assert (Hsub : sublist 0 (i + 1) l = sublist 0 i l ++ Znth i l 0 :: nil).
    { apply sublist_extend.
      assert (i < n_pre) by assumption.
      assert (n_pre = Zlength l) by assumption. lia. }
    unfold list_not_contains in *. rewrite Hsub, in_app_iff. simpl. tauto. }
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; solve [ lia | assumption | exact Hgoal ].
Qed.

Lemma proof_of_contains_return_wit_1 : contains_return_wit_1.
Proof.
  pre_process.
  Right.
  assert (Hgoal : list_not_contains x_pre l).
  { assert (Hni : list_not_contains x_pre (sublist 0 i l)) by assumption.
    assert (Hsl : sublist 0 i l = l).
    { assert (Hi : i = n_pre) by lia.
      assert (Hz : n_pre = Zlength l) by assumption.
      rewrite Hi. apply sublist_self. lia. }
    rewrite Hsl in Hni. exact Hni. }
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; solve [ lia | assumption | exact Hgoal ].
Qed.

Lemma proof_of_contains_return_wit_2 : contains_return_wit_2.
Proof.
  pre_process.
  Left.
  assert (Hgoal : list_contains x_pre l).
  { assert (Heq : Znth (i - 0) l 0 = x_pre) by assumption.
    replace (i - 0) with i in Heq by lia.
    unfold list_contains. rewrite <- Heq.
    apply Znth_In_Z.
    assert (i < n_pre) by assumption.
    assert (n_pre = Zlength l) by assumption. lia. }
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; solve [ lia | assumption | exact Hgoal ].
Qed.

Lemma proof_of_p034_unique_entail_wit_1 : p034_unique_entail_wit_1.
Proof.
  pre_process.
  assert (Hufl0 : unique_first_loop input_l 0 (@nil Z)).
  { unfold unique_first_loop. split.
    - pose proof (Zlength_nonneg input_l). lia.
    - reflexivity. }
  Exists (@nil Z).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 l_size_pre).
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial;
      solve [ lia
            | assumption
            | (rewrite Zlength_nil; reflexivity)
            | exact Hufl0 ].
Qed.

Lemma proof_of_p034_unique_entail_wit_2_1 : p034_unique_entail_wit_2_1.
Proof.
  pre_process.
  assert (Hgoal_ufl :
    unique_first_loop input_l (i + 1) (seen_2 ++ Znth i input_l 0 :: nil)).
  { assert (Hufl : unique_first_loop input_l i seen_2) by assumption.
    assert (Hnc : list_not_contains (Znth i input_l 0) seen_2) by assumption.
    unfold unique_first_loop in *. destruct Hufl as [Hr Heq].
    unfold list_not_contains in Hnc.
    assert (Hlt : i < l_size_pre) by assumption.
    assert (Hzl : l_size_pre = Zlength input_l) by assumption.
    split.
    - lia.
    - assert (Hsub : sublist 0 (i + 1) input_l
                     = sublist 0 i input_l ++ Znth i input_l 0 :: nil).
      { apply sublist_extend. lia. }
      rewrite Hsub, seen_values_snoc, <- Heq.
      destruct (in_dec Z.eq_dec (Znth i input_l 0) seen_2) as [Hin | Hnin].
      + exfalso. apply Hnc. exact Hin.
      + reflexivity. }
  assert (Hlen : output_size + 1 = Zlength (seen_2 ++ Znth i input_l 0 :: nil)).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil.
    assert (Hos : output_size = Zlength seen_2) by assumption. lia. }
  Exists (seen_2 ++ Znth i input_l 0 :: nil).
  split_pure_spatial.
  - cancel (IntArray.seg data 0 (output_size + 1) (seen_2 ++ Znth i input_l 0 :: nil)).
    cancel (IntArray.undef_seg data (output_size + 1) l_size_pre).
    cancel (IntArray.full l_pre l_size_pre input_l).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
  - split_pures; dump_pre_spatial;
      solve [ lia | assumption | exact Hlen | exact Hgoal_ufl ].
Qed.

Lemma proof_of_p034_unique_entail_wit_2_2 : p034_unique_entail_wit_2_2.
Proof.
  pre_process.
  assert (Hgoal_ufl : unique_first_loop input_l (i + 1) seen_2).
  { assert (Hufl : unique_first_loop input_l i seen_2) by assumption.
    assert (Hc : list_contains (Znth i input_l 0) seen_2) by assumption.
    unfold unique_first_loop in *. destruct Hufl as [Hr Heq].
    unfold list_contains in Hc.
    assert (Hlt : i < l_size_pre) by assumption.
    assert (Hzl : l_size_pre = Zlength input_l) by assumption.
    split.
    - lia.
    - assert (Hsub : sublist 0 (i + 1) input_l
                     = sublist 0 i input_l ++ Znth i input_l 0 :: nil).
      { apply sublist_extend. lia. }
      rewrite Hsub, seen_values_snoc, <- Heq.
      destruct (in_dec Z.eq_dec (Znth i input_l 0) seen_2) as [Hin | Hnin].
      + reflexivity.
      + exfalso. apply Hnin. exact Hc. }
  Exists seen_2.
  split_pure_spatial.
  - cancel (IntArray.seg data 0 output_size seen_2).
    cancel (IntArray.undef_seg data output_size l_size_pre).
    cancel (IntArray.full l_pre l_size_pre input_l).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
  - split_pures; dump_pre_spatial;
      solve [ lia | assumption | exact Hgoal_ufl ].
Qed.

Lemma proof_of_p034_unique_return_wit_1 : p034_unique_return_wit_1.
Proof.
  pre_process.
  assert (Hspec : problem_34_spec input_l sorted_l).
  { assert (Hufl : unique_first_loop input_l i seen) by assumption.
    assert (Hsort : sorted_int_list_by 1 sorted_l) by assumption.
    assert (Hperm : Permutation seen sorted_l) by assumption.
    unfold unique_first_loop in Hufl. destruct Hufl as [Hr Heq].
    assert (Hi : i = Zlength input_l).
    { assert (i >= l_size_pre) by assumption.
      assert (i <= l_size_pre) by assumption.
      assert (l_size_pre = Zlength input_l) by assumption. lia. }
    assert (Hseen : seen = seen_values input_l).
    { rewrite Heq, Hi.
      rewrite (sublist_self input_l (Zlength input_l)) by reflexivity.
      reflexivity. }
    unfold problem_34_spec. split; [| split].
    - exact Hsort.
    - apply (Permutation_NoDup Hperm). rewrite Hseen. apply seen_values_NoDup.
    - intro z. split.
      + intro Hz. eapply Permutation_in.
        * exact Hperm.
        * rewrite Hseen. apply (proj2 (seen_values_In input_l z)). exact Hz.
      + intro Hz. assert (Hzs : In z seen).
        { eapply Permutation_in.
          - apply Permutation_sym. exact Hperm.
          - exact Hz. }
        rewrite Hseen in Hzs.
        exact (proj1 (seen_values_In input_l z) Hzs). }
  Exists sorted_full_l sorted_l output_size_2 data_2.
  split_pure_spatial.
  - cancel (IntArray.full data_2 l_size_pre sorted_full_l).
    cancel (IntArray.full l_pre l_size_pre input_l).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data_2).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> output_size_2).
  - split_pures; dump_pre_spatial; solve [ lia | assumption | exact Hspec ].
Qed.
