Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Import ListNotations.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
Require Import Lia.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260721_22271014482_p058_common Require Import p058_common_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p058_common.
Local Open Scope sac.

(* ===== Helper lemmas ===== *)

Lemma sublist_0_succ : forall (l: list Z) (i: Z),
  0 <= i < Zlength l -> sublist 0 (i + 1) l = sublist 0 i l ++ [Znth i l 0].
Proof. intros l i Hi. rewrite (sublist_split 0 (i+1) i l) by lia.
  rewrite (sublist_single 0 i l) by lia. reflexivity. Qed.

Lemma common_values_aux_app : forall (l1: list Z) (seen l2 l3: list Z),
  common_values_aux seen (l1 ++ l2) l3 = common_values_aux (common_values_aux seen l1 l3) l2 l3.
Proof.
  induction l1; intros seen l2 l3; simpl.
  - reflexivity.
  - destruct (in_dec Z.eq_dec a seen) eqn:H1; simpl.
    + apply IHl1.
    + destruct (in_dec Z.eq_dec a l3) eqn:H2; simpl; apply IHl1.
Qed.

Lemma nth_in_aux : forall (A : Type) (l : list A) (n : nat) (d : A),
  (n < length l)%nat -> In (nth n l d) l.
Proof.
  intros A l. induction l as [| h t IHl]; intros n d Hn.
  - inversion Hn.
  - simpl. destruct n as [| n'].
    + left. reflexivity.
    + right. apply IHl. simpl in Hn. lia.
Qed.

Lemma Znth_in : forall (l: list Z) (i: Z) (d: Z),
  0 <= i < Zlength l -> In (Znth i l d) l.
Proof.
  intros l i d [Hge Hlt]. unfold Znth.
  rewrite Zlength_correct in Hlt.
  assert (Hpos : 0 <= Z.of_nat (length l)) by apply Nat2Z.is_nonneg.
  assert (Hnat : (Z.to_nat i < Z.to_nat (Z.of_nat (length l)))%nat).
  { apply (proj1 (Z2Nat.inj_lt i (Z.of_nat (length l)) Hge Hpos)). exact Hlt. }
  rewrite Nat2Z.id in Hnat.
  apply nth_in_aux. exact Hnat.
Qed.

Lemma cv_aux_single : forall (seen: list Z) (a: Z) (l2: list Z),
  common_values_aux seen [a] l2 =
    (if in_dec Z.eq_dec a seen then seen
     else if in_dec Z.eq_dec a l2 then seen ++ [a]
     else seen)%list.
Proof. intros seen a l2. simpl.
  destruct (in_dec Z.eq_dec a seen) eqn:H1; simpl; reflexivity. Qed.

Lemma in_sniff : forall (x a: Z) (l: list Z), In x (l ++ [a]) <-> (In x l \/ a = x).
Proof. intros. rewrite in_app_iff. split.
- intros [H | H]. left. exact H. simpl in H. destruct H as [H | []]. right. exact H.
- intros [H | H]. left. exact H. right. simpl. left. exact H.
Qed.

Lemma cv_aux_in : forall (seen rest l2: list Z) (x: Z),
  (forall y, In y seen -> In y l2) ->
  In x (common_values_aux seen rest l2) <-> (In x seen \/ (In x rest /\ In x l2)).
Proof.
  intros seen rest. generalize dependent seen.
  induction rest as [| a rest IHrest]; intros seen l2 x Hinvar; simpl.
  - split.
    + intros H. left. exact H.
    + intros [H | [H _]]. exact H. contradiction.
  - destruct (in_dec Z.eq_dec a seen) as [Ha | Hna]; simpl.
    + assert (HinL2 : In a l2) by (apply Hinvar; exact Ha).
      rewrite (IHrest seen l2 x Hinvar).
      split.
      * intros [H | [H1 H2]]. left; exact H. right; split; [right; exact H1 | exact H2].
      * intros [H | [H1 H2]]. left; exact H. destruct H1 as [H1 | H1].
        -- left. subst. exact Ha.
        -- right. split; [exact H1 | exact H2].
    + destruct (in_dec Z.eq_dec a l2) as [Hb | Hnb]; simpl.
      * assert (Hinvar2 : forall y, In y (seen ++ [a]) -> In y l2).
        { intros y Hy. apply in_app_iff in Hy. destruct Hy as [Hy | Hy].
          - apply Hinvar. exact Hy.
          - simpl in Hy. destruct Hy as [Hy | []]. subst. exact Hb. }
        rewrite (IHrest (seen ++ [a]) l2 x Hinvar2).
        rewrite in_sniff.
        split.
        -- intros [H | [H1 H2]].
           ++ destruct H as [H | H].
              ** left. exact H.
              ** right. split; [left; exact H | subst; exact Hb].
           ++ right. split; [right; exact H1 | exact H2].
        -- intros [H | [H1 H2]]. left; left; exact H.
           destruct H1 as [H1 | H1].
           ++ left; right; exact H1.
           ++ right; split; [exact H1 | exact H2].
      * rewrite (IHrest seen l2 x Hinvar).
        split.
        -- intros [H | [H1 H2]]. left; exact H. right; split; [right; exact H1 | exact H2].
        -- intros [H | [H1 H2]]. left; exact H. destruct H1 as [H1 | H1].
           ++ exfalso. apply Hnb. subst. exact H2.
           ++ right. split; [exact H1 | exact H2].
Qed.

Lemma cv_set : forall (l1 l2: list Z) (x: Z),
  In x (common_values l1 l2) <-> (In x l1 /\ In x l2).
Proof.
  intros l1 l2 x. unfold common_values.
  assert (Hinvar : forall y, In y [] -> In y l2) by (intros y Hy; contradiction).
  rewrite (cv_aux_in [] l1 l2 x Hinvar).
  split.
  - intros [H | H]. contradiction. exact H.
  - intros H. right. exact H.
Qed.

(* ===== Witness proofs ===== *)

Lemma proof_of_contains_entail_wit_1 : contains_entail_wit_1.
Proof.
  pre_process. split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity.
    unfold list_not_contains; intros Hcontra; inversion Hcontra.
Qed.

Lemma proof_of_contains_entail_wit_2 : contains_entail_wit_2.
Proof.
  pre_process. split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity.
    unfold list_not_contains. intros Hcontra.
    assert (Hsub : sublist 0 (i + 1) l = sublist 0 i l ++ [Znth i l 0]).
    { apply sublist_0_succ. split; [assumption | lia]. }
    rewrite Hsub in Hcontra. apply in_app_iff in Hcontra.
    destruct Hcontra as [Hcontra | Hcontra].
    + match goal with H : list_not_contains ?x ?l |- _ =>
        unfold list_not_contains in H; exact (H Hcontra) end.
    + simpl in Hcontra. destruct Hcontra as [Heq | []]. subst.
      match goal with H : Znth (i - 0) ?l 0 <> ?x |- _ =>
        replace (i - 0) with i in H by lia; contradiction end.
Qed.

Lemma proof_of_contains_return_wit_1 : contains_return_wit_1.
Proof.
  pre_process. split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity;
      try (cancel (IntArray.seg a_pre 0 n_pre l)).
    right. split.
    + lia.
    + split.
      { unfold list_not_contains in *. intros Hcontra.
        assert (Hsub : sublist 0 i l = l).
        { rewrite <- (sublist_self l (Zlength l)) by reflexivity.
          assert (i = Zlength l) by lia. subst. reflexivity. }
        rewrite Hsub in Hcontra. match goal with H : ~ In x_pre l |- _ => exact H end. }
      { split; [assumption | cancel (IntArray.seg a_pre 0 n_pre l)] }
Qed.

Lemma proof_of_contains_return_wit_2 : contains_return_wit_2.
Proof.
  pre_process. split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity;
      try (cancel (IntArray.seg a_pre 0 n_pre l)).
    left. split.
    + lia.
    + split.
      { unfold list_contains. apply Znth_in. split; assumption. }
      { split; [assumption | cancel (IntArray.seg a_pre 0 n_pre l)] }
Qed.

Lemma proof_of_p058_common_entail_wit_1 : p058_common_entail_wit_1.
Proof.
  pre_process. Exists nil. split_pure_spatial.
  - cancel (IntArray.full l1_pre l1_size_pre input_l1).
    cancel (IntArray.full l2_pre l2_size_pre input_l2).
    cancel ((&((retval # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval_2)).
    cancel ((&((retval # "<anonymous struct>" ->ₛ "size")) # Int |-> 0)).
    prop_apply IntArray.undef_full_split.
    cancel (IntArray.undef_seg retval_2 0 l1_size_pre).
    cancel (IntArray.seg retval_2 0 0 nil).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. try lia; try assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. try lia; try assumption.
    + dump_pre_spatial. try lia; try assumption.
    + dump_pre_spatial. try lia; try assumption.
    + dump_pre_spatial. try lia; try assumption.
    + dump_pre_spatial. try lia; try assumption.
    + dump_pre_spatial. try lia; try assumption.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. rewrite Zlength_nil. reflexivity.
    + dump_pre_spatial. apply NoDup_nil.
Qed.

Lemma proof_of_p058_common_entail_wit_4_1 : p058_common_entail_wit_4_1.
Proof.
  pre_process. Exists (app output_l_2 (cons (Znth (i - 0) input_l1 0) nil)).
  split_pure_spatial.
  - cancel (IntArray.seg data 0 (output_size + 1) (app output_l_2 (cons (Znth (i - 0) input_l1 0) nil))).
    cancel (IntArray.undef_seg data (output_size + 1) l1_size_pre).
    cancel (IntArray.seg l2_pre 0 l2_size_pre input_l2).
    cancel (IntArray.seg l1_pre 0 l1_size_pre input_l1).
    cancel ((&((out # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data)).
    cancel ((&((out # "<anonymous struct>" ->ₛ "size")) # Int |-> 0)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. try lia; try assumption.
    + dump_pre_spatial. try lia; try assumption.
    + dump_pre_spatial. try lia; try assumption.
    + dump_pre_spatial. try lia; try assumption.
    + dump_pre_spatial. try lia; try assumption.
    + dump_pre_spatial. try lia; try assumption.
    + dump_pre_spatial.
      unfold common_values.
      assert (Hsub : sublist 0 (i + 1) input_l1 = sublist 0 i input_l1 ++ [Znth (i - 0) input_l1 0]).
      { replace (i - 0) with i by lia. apply sublist_0_succ.
        split; [exact H6 | rewrite <- H16; lia]. }
      rewrite Hsub. rewrite common_values_aux_app. rewrite cv_aux_single.
      assert (Hcv : common_values_aux [] (sublist 0 i input_l1) input_l2 = output_l_2).
      { exact H19. }
      rewrite Hcv.
      destruct (in_dec Z.eq_dec (Znth (i - 0) input_l1 0) output_l_2) eqn:E1.
      { exfalso. apply H12. unfold list_contains, list_not_contains in *.
        unfold list_contains. exact i0. }
      destruct (in_dec Z.eq_dec (Znth (i - 0) input_l1 0) input_l2) eqn:E2.
      { reflexivity. }
      { exfalso. apply H1. unfold list_contains, list_not_contains in *.
        unfold list_not_contains. exact n0. }
    + dump_pre_spatial.
      assert (Hlen : Zlength (output_l_2 ++ [Znth (i - 0) input_l1 0]) = Zlength output_l_2 + 1).
      { rewrite Zlength_app, Zlength_cons, Zlength_nil. lia. }
      rewrite Hlen. rewrite H13. lia.
    + dump_pre_spatial.
      apply NoDup_app; auto.
      intros b Hb Hin. apply H12. unfold list_contains, list_not_contains in *.
      unfold list_contains. apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
      exact Hin. simpl in Hin. subst. contradiction.
      exact H20.
Qed.

Lemma proof_of_p058_common_entail_wit_4_2 : p058_common_entail_wit_4_2.
Proof.
  pre_process. Exists output_l_2. split_pure_spatial.
  - cancel (IntArray.seg l2_pre 0 l2_size_pre input_l2).
    cancel (IntArray.seg data 0 output_size output_l_2).
    cancel (IntArray.seg l1_pre 0 l1_size_pre input_l1).
    cancel ((&((out # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data)).
    cancel ((&((out # "<anonymous struct>" ->ₛ "size")) # Int |-> 0)).
    cancel (IntArray.undef_seg data output_size l1_size_pre).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. try lia; try assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. try lia; try assumption.
    + dump_pre_spatial. try lia; try assumption.
    + dump_pre_spatial. try lia; try assumption.
    + dump_pre_spatial. try lia; try assumption.
    + dump_pre_spatial. try lia; try assumption.
    + dump_pre_spatial. try lia; try assumption.
    + dump_pre_spatial.
      unfold common_values.
      assert (Hsub : sublist 0 (i + 1) input_l1 = sublist 0 i input_l1 ++ [Znth (i - 0) input_l1 0]).
      { replace (i - 0) with i by lia. apply sublist_0_succ.
        split; [exact H4 | rewrite <- H12; lia]. }
      rewrite Hsub. rewrite common_values_aux_app. rewrite cv_aux_single.
      assert (Hcv : common_values_aux [] (sublist 0 i input_l1) input_l2 = output_l_2) by exact H15.
      rewrite Hcv.
      destruct (in_dec Z.eq_dec (Znth (i - 0) input_l1 0) output_l_2) eqn:E1.
      { reflexivity. }
      destruct (in_dec Z.eq_dec (Znth (i - 0) input_l1 0) input_l2) eqn:E2.
      { reflexivity. }
      { reflexivity. }
    + dump_pre_spatial. try lia; try assumption.
    + dump_pre_spatial. try lia; try assumption.
Qed.

Lemma proof_of_p058_common_entail_wit_4_3 : p058_common_entail_wit_4_3.
Proof.
  pre_process. Exists output_l_2. split_pure_spatial.
  - cancel (IntArray.seg data 0 output_size output_l_2).
    cancel (IntArray.seg l1_pre 0 l1_size_pre input_l1).
    cancel ((&((out # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data)).
    cancel ((&((out # "<anonymous struct>" ->ₛ "size")) # Int |-> 0)).
    cancel (IntArray.seg l2_pre 0 l2_size_pre input_l2).
    cancel (IntArray.undef_seg data output_size l1_size_pre).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. try lia; try assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. try lia; try assumption.
    + dump_pre_spatial. try lia; try assumption.
    + dump_pre_spatial. try lia; try assumption.
    + dump_pre_spatial. try lia; try assumption.
    + dump_pre_spatial. try lia; try assumption.
    + dump_pre_spatial. try lia; try assumption.
    + dump_pre_spatial.
      unfold common_values.
      assert (Hsub : sublist 0 (i + 1) input_l1 = sublist 0 i input_l1 ++ [Znth (i - 0) input_l1 0]).
      { replace (i - 0) with i by lia. apply sublist_0_succ.
        split; [exact H2 | rewrite <- H11; lia]. }
      rewrite Hsub. rewrite common_values_aux_app. rewrite cv_aux_single.
      assert (Hcv : common_values_aux [] (sublist 0 i input_l1) input_l2 = output_l_2) by exact H14.
      rewrite Hcv.
      destruct (in_dec Z.eq_dec (Znth (i - 0) input_l1 0) output_l_2) eqn:E1.
      { reflexivity. }
      { reflexivity. }
    + dump_pre_spatial. try lia; try assumption.
    + dump_pre_spatial. try lia; try assumption.
Qed.

Lemma proof_of_p058_common_return_wit_1 : p058_common_return_wit_1.
Proof.
  pre_process.
  Exists sorted_full_l. Exists sorted_l. Exists output_size_2. Exists data_2.
  split_pure_spatial.
  - cancel (IntArray.full data_2 l1_size_pre sorted_full_l).
    cancel ((&((out # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data_2)).
    cancel ((&((out # "<anonymous struct>" ->ₛ "size")) # Int |-> output_size_2)).
    cancel (IntArray.seg l1_pre 0 l1_size_pre input_l1).
    cancel (IntArray.seg l2_pre 0 l2_size_pre input_l2).
  - split_pures.
    + dump_pre_spatial. try lia; try assumption.
    + dump_pre_spatial. try lia; try assumption.
    + dump_pre_spatial. try lia; try assumption.
    + dump_pre_spatial. try lia; try assumption.
    + dump_pre_spatial. try lia; try assumption.
    + dump_pre_spatial. try lia; try assumption.
    + dump_pre_spatial. try lia; try assumption.
    + dump_pre_spatial. try lia; try assumption.
    + dump_pre_spatial. try lia; try assumption.
    + dump_pre_spatial.
      unfold problem_58_spec. repeat split.
      * intros x Hx.
        assert (Hi_eq : i = l1_size_pre) by lia.
        assert (Hsub : sublist 0 i input_l1 = input_l1).
        { subst. apply sublist_self. reflexivity. }
        rewrite Hsub in H16.
        unfold list_contains in *.
        apply (proj1 (cv_set input_l1 input_l2 x)).
        destruct (Permutation_sym H12) as Hperm.
        apply Permutation_in with (l := output_l_2); assumption.
        exact Hx.
      * intros x [Hx1 Hx2].
        assert (Hi_eq : i = l1_size_pre) by lia.
        assert (Hsub : sublist 0 i input_l1 = input_l1).
        { subst. apply sublist_self. reflexivity. }
        rewrite Hsub in H16.
        unfold list_contains in *.
        apply Permutation_in with (l := output_l_2).
        apply H12.
        apply (proj2 (cv_set input_l1 input_l2 x)).
        split; assumption.
      * unfold sorted_int_list_by in H13. rewrite Z.eqb_refl in H13. exact H13.
      * apply (Permutation_NoDup H12). exact H17.
Qed.
