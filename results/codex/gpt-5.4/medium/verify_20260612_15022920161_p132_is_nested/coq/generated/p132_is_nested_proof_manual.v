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
From SimpleC.EE.CAV.verify_20260612_15022920161_p132_is_nested Require Import p132_is_nested_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
From SimpleC.EE.QCP_demos_LLM Require Import majorityElement_lib.
Require Import string_bridge.
Require Import p132_is_nested.
Local Open Scope sac.

Lemma proof_of_p132_is_nested_entail_wit_1 : p132_is_nested_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  Exists l.
  split_pure_spatial.
  - subst retval. cancel.
  - split_pures.
    + dump_pre_spatial. rewrite app_nil_l. reflexivity.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. rewrite Zlength_nil. reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. simpl. reflexivity.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_1 : p132_is_nested_entail_wit_2_1.
Proof.
  pre_process.
  assert (Hlt : i < Zlength (l1_2 ++ l2_2)).
  { rewrite <- H2. rewrite H3. exact H1. }
  destruct (app_Znth_suffix_cons l1_2 l2_2 i 0 H4 Hlt) as [a [rest [Hl2 Hz]]].
  rewrite H2 in H.
  rewrite app_Znth1 in H by (split; [exact H5 | exact Hlt]).
  rewrite Hz in H.
  subst a.
  Exists ((l1_2 ++ 91 :: nil)%list).
  Exists rest.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. rewrite H2, Hl2. rewrite <- app_assoc. reflexivity.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. rewrite H4. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial. exact H11.
    + dump_pre_spatial.
      assert (Happ: forall s xs ys, subseq_state_list s (xs ++ ys) = subseq_state_list (subseq_state_list s xs) ys) by
        (intros s xs; revert s; induction xs as [|x xs IH]; intros s ys; simpl; [reflexivity | apply IH]).
      rewrite Happ. rewrite H12. rewrite H0. simpl. unfold subseq_step. simpl. reflexivity.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_2 : p132_is_nested_entail_wit_2_2.
Proof.
  pre_process.
  assert (Hlt : i < Zlength (l1_2 ++ l2_2)).
  { rewrite <- H2. rewrite H3. exact H1. }
  destruct (app_Znth_suffix_cons l1_2 l2_2 i 0 H4 Hlt) as [a [rest [Hl2 Hz]]].
  rewrite H2 in H.
  rewrite app_Znth1 in H by (split; [exact H5 | exact Hlt]).
  rewrite Hz in H.
  Exists ((l1_2 ++ a :: nil)%list).
  Exists rest.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. rewrite H2, Hl2. rewrite <- app_assoc. reflexivity.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. rewrite H4. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial. exact H11.
    + dump_pre_spatial.
      assert (Happ: forall s xs ys, subseq_state_list s (xs ++ ys) = subseq_state_list (subseq_state_list s xs) ys) by
        (intros s xs; revert s; induction xs as [|x xs IH]; intros s ys; simpl; [reflexivity | apply IH]).
      rewrite Happ. rewrite H12. rewrite H0. simpl. unfold subseq_step. simpl.
      destruct (Z.eqb_spec a 91) as [Heq | Hneq].
      * contradiction.
      * reflexivity.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_3 : p132_is_nested_entail_wit_2_3.
Proof.
  pre_process.
  assert (Hlt : i < Zlength (l1_2 ++ l2_2)).
  { rewrite <- H3. rewrite H4. exact H2. }
  destruct (app_Znth_suffix_cons l1_2 l2_2 i 0 H5 Hlt) as [a [rest [Hl2 Hz]]].
  rewrite H3 in H.
  rewrite app_Znth1 in H by (split; [exact H6 | exact Hlt]).
  rewrite Hz in H.
  subst a.
  Exists ((l1_2 ++ 91 :: nil)%list).
  Exists rest.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. rewrite H3, Hl2. rewrite <- app_assoc. reflexivity.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. rewrite H5. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial. exact H11.
    + dump_pre_spatial. exact H12.
    + dump_pre_spatial.
      assert (Happ: forall s xs ys, subseq_state_list s (xs ++ ys) = subseq_state_list (subseq_state_list s xs) ys) by
        (intros s xs; revert s; induction xs as [|x xs IH]; intros s ys; simpl; [reflexivity | apply IH]).
      rewrite Happ. rewrite H13. rewrite H0. simpl. unfold subseq_step. simpl. reflexivity.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_4 : p132_is_nested_entail_wit_2_4.
Proof.
  pre_process.
  assert (Hlt : i < Zlength (l1_2 ++ l2_2)).
  { rewrite <- H3. rewrite H4. exact H2. }
  destruct (app_Znth_suffix_cons l1_2 l2_2 i 0 H5 Hlt) as [a [rest [Hl2 Hz]]].
  rewrite H3 in H.
  rewrite app_Znth1 in H by (split; [exact H6 | exact Hlt]).
  rewrite Hz in H.
  Exists ((l1_2 ++ a :: nil)%list).
  Exists rest.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. rewrite H3, Hl2. rewrite <- app_assoc. reflexivity.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. rewrite H5. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial. exact H11.
    + dump_pre_spatial. exact H12.
    + dump_pre_spatial.
      assert (Happ: forall s xs ys, subseq_state_list s (xs ++ ys) = subseq_state_list (subseq_state_list s xs) ys) by
        (intros s xs; revert s; induction xs as [|x xs IH]; intros s ys; simpl; [reflexivity | apply IH]).
      rewrite Happ. rewrite H13. rewrite H0. simpl. unfold subseq_step. simpl.
      destruct (Z.eqb_spec a 91) as [Heq | Hneq].
      * contradiction.
      * reflexivity.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_5 : p132_is_nested_entail_wit_2_5.
Proof.
  pre_process.
  assert (Hlt : i < Zlength (l1_2 ++ l2_2)).
  { rewrite <- H4. rewrite H5. exact H3. }
  destruct (app_Znth_suffix_cons l1_2 l2_2 i 0 H6 Hlt) as [a [rest [Hl2 Hz]]].
  rewrite H4 in H.
  rewrite app_Znth1 in H by (split; [exact H7 | exact Hlt]).
  rewrite Hz in H.
  subst a.
  Exists ((l1_2 ++ 93 :: nil)%list).
  Exists rest.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. rewrite H4, Hl2. rewrite <- app_assoc. reflexivity.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. rewrite H6. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H11.
    + dump_pre_spatial. exact H12.
    + dump_pre_spatial. exact H13.
    + dump_pre_spatial.
      assert (Happ: forall s xs ys, subseq_state_list s (xs ++ ys) = subseq_state_list (subseq_state_list s xs) ys) by
        (intros s xs; revert s; induction xs as [|x xs IH]; intros s ys; simpl; [reflexivity | apply IH]).
      rewrite Happ. rewrite H14. rewrite H0. simpl. unfold subseq_step. simpl.
      repeat rewrite Z.eqb_refl.
      reflexivity.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_6 : p132_is_nested_entail_wit_2_6.
Proof.
  pre_process.
  assert (Hlt : i < Zlength (l1_2 ++ l2_2)).
  { rewrite <- H4. rewrite H5. exact H3. }
  destruct (app_Znth_suffix_cons l1_2 l2_2 i 0 H6 Hlt) as [a [rest [Hl2 Hz]]].
  rewrite H4 in H.
  rewrite app_Znth1 in H by (split; [exact H7 | exact Hlt]).
  rewrite Hz in H.
  Exists ((l1_2 ++ a :: nil)%list).
  Exists rest.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. rewrite H4, Hl2. rewrite <- app_assoc. reflexivity.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. rewrite H6. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial. exact H11.
    + dump_pre_spatial. exact H12.
    + dump_pre_spatial. exact H13.
    + dump_pre_spatial.
      assert (Happ: forall s xs ys, subseq_state_list s (xs ++ ys) = subseq_state_list (subseq_state_list s xs) ys) by
        (intros s xs; revert s; induction xs as [|x xs IH]; intros s ys; simpl; [reflexivity | apply IH]).
      rewrite Happ. rewrite H14. rewrite H0. simpl. unfold subseq_step. simpl.
      repeat rewrite Z.eqb_refl.
      destruct (Z.eqb_spec a 93) as [Heq | Hneq].
      * contradiction.
      * reflexivity.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_7 : p132_is_nested_entail_wit_2_7.
Proof.
  pre_process.
  assert (Hlt : i < Zlength (l1_2 ++ l2_2)).
  { rewrite <- H5. rewrite H6. exact H4. }
  destruct (app_Znth_suffix_cons l1_2 l2_2 i 0 H7 Hlt) as [a [rest [Hl2 Hz]]].
  rewrite H5 in H.
  rewrite app_Znth1 in H by (split; [exact H8 | exact Hlt]).
  rewrite Hz in H.
  subst a.
  Exists ((l1_2 ++ 93 :: nil)%list).
  Exists rest.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. rewrite H5, Hl2. rewrite <- app_assoc. reflexivity.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. rewrite H7. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H12.
    + dump_pre_spatial. exact H13.
    + dump_pre_spatial. exact H14.
    + dump_pre_spatial.
      assert (Happ: forall s xs ys, subseq_state_list s (xs ++ ys) = subseq_state_list (subseq_state_list s xs) ys) by
        (intros s xs; revert s; induction xs as [|x xs IH]; intros s ys; simpl; [reflexivity | apply IH]).
      rewrite Happ. rewrite H15. rewrite H0. simpl. unfold subseq_step. simpl.
      repeat rewrite Z.eqb_refl.
      reflexivity.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_8 : p132_is_nested_entail_wit_2_8.
Proof.
  pre_process.
  assert (Hlt : i < Zlength (l1_2 ++ l2_2)).
  { rewrite <- H5. rewrite H6. exact H4. }
  destruct (app_Znth_suffix_cons l1_2 l2_2 i 0 H7 Hlt) as [a [rest [Hl2 Hz]]].
  rewrite H5 in H.
  rewrite app_Znth1 in H by (split; [exact H8 | exact Hlt]).
  rewrite Hz in H.
  Exists ((l1_2 ++ a :: nil)%list).
  Exists rest.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. rewrite H5, Hl2. rewrite <- app_assoc. reflexivity.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. rewrite H7. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial. exact H11.
    + dump_pre_spatial. exact H12.
    + dump_pre_spatial. exact H13.
    + dump_pre_spatial. exact H14.
    + dump_pre_spatial.
      assert (Happ: forall s xs ys, subseq_state_list s (xs ++ ys) = subseq_state_list (subseq_state_list s xs) ys) by
        (intros s xs; revert s; induction xs as [|x xs IH]; intros s ys; simpl; [reflexivity | apply IH]).
      rewrite Happ. rewrite H15. rewrite H0. simpl. unfold subseq_step. simpl.
      repeat rewrite Z.eqb_refl.
      destruct (Z.eqb_spec a 93) as [Heq | Hneq].
      * contradiction.
      * reflexivity.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_9 : p132_is_nested_entail_wit_2_9.
Proof.
  pre_process.
  assert (Hstate : state = 4) by lia.
  assert (Hlt : i < Zlength (l1_2 ++ l2_2)).
  { rewrite <- H4. rewrite H5. exact H3. }
  destruct (app_Znth_suffix_cons l1_2 l2_2 i 0 H6 Hlt) as [a [rest [Hl2 Hz]]].
  Exists ((l1_2 ++ a :: nil)%list).
  Exists rest.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. rewrite H4, Hl2. rewrite <- app_assoc. reflexivity.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. rewrite H6. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H11.
    + dump_pre_spatial. exact H12.
    + dump_pre_spatial. exact H13.
    + dump_pre_spatial.
      assert (Happ: forall s xs ys, subseq_state_list s (xs ++ ys) = subseq_state_list (subseq_state_list s xs) ys) by
        (intros s xs; revert s; induction xs as [|x xs IH]; intros s ys; simpl; [reflexivity | apply IH]).
      rewrite Happ. rewrite H14. rewrite Hstate. simpl. unfold subseq_step. simpl. reflexivity.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_3 : p132_is_nested_entail_wit_3.
Proof.
  pre_process.
  assert (Hi : i = len) by lia.
  match goal with
  | Hz : Zlength l = len, Hsplit : l = app l1 l2, Hi1 : i = Zlength l1 |- _ =>
      assert (Hl1len : Zlength l1 = len) by (rewrite <- Hi1; exact Hi);
      pose proof Hz as Hlen;
      rewrite Hsplit in Hlen;
      rewrite Zlength_app in Hlen;
      rewrite Hl1len in Hlen;
      assert (Hl2len : Zlength l2 = 0) by lia
  end.
  apply Zlength_nil_inv in Hl2len.
  subst l2.
  match goal with
  | Hsplit : l = app l1 nil |- _ =>
      rewrite app_nil_r in Hsplit;
      subst l
  end.
  split_pure_spatial.
  - subst i. cancel. rewrite H1. cancel.
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial. exact H10.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_4 : p132_is_nested_entail_wit_4.
Proof.
  pre_process.
Qed.

Lemma proof_of_p132_is_nested_return_wit_1 : p132_is_nested_return_wit_1.
Proof.
  pre_process.
  apply _derivable1_andp_intros.
  - dump_pre_spatial. exact H5.
  - split_pure_spatial.
    + cancel.
    + dump_pre_spatial.
      unfold problem_132_spec, bool_of.
      split; intro Contra; [discriminate Contra | rewrite H6 in Contra; contradiction].
Qed.

Lemma proof_of_p132_is_nested_return_wit_2 : p132_is_nested_return_wit_2.
Proof.
  pre_process.
  apply _derivable1_andp_intros.
  - dump_pre_spatial. exact H3.
  - split_pure_spatial.
    + cancel.
    + dump_pre_spatial.
      unfold problem_132_spec, bool_of.
      rewrite Z.eqb_refl.
      split; intros; [exact H4 | reflexivity].
Qed.
