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
From SimpleC.EE.CAV.verify_20260702_0041563582_p061_correct_bracketing Require Import p061_correct_bracketing_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p061_correct_bracketing.
Local Open Scope sac.

(* Helper lemmas *)

Lemma paren_level_upto_0 : forall l, paren_level_upto 0 l = 0.
Proof. intros. unfold paren_level_upto. simpl. reflexivity. Qed.

Lemma paren_delta_bound : forall x, paren_delta x <= 1.
Proof. intros. unfold paren_delta. destruct (Z.eqb x 40); destruct (Z.eqb x 41); lia. Qed.

Lemma paren_level_upto_bound_simple : forall i l, 0 <= i -> paren_level_upto i l <= i.
Proof.
  intros i l Hi. unfold paren_level_upto.
  assert (forall n : nat, paren_level_upto_nat n l <= Z.of_nat n).
  { induction n; simpl; [lia | pose proof (paren_delta_bound (Znth (Z.of_nat n) l 0)); lia]. }
  specialize (H (Z.to_nat i)). rewrite Z2Nat.id in H by lia. exact H.
Qed.

Lemma paren_level_upto_nat_S : forall n l,
  paren_level_upto_nat (S n) l = paren_level_upto_nat n l + paren_delta (Znth (Z.of_nat n) l 0).
Proof. intros. simpl. reflexivity. Qed.

Lemma paren_level_upto_S : forall i l, 0 <= i ->
  paren_level_upto (i + 1) l = paren_level_upto i l + paren_delta (Znth i l 0).
Proof.
  intros i l Hi. unfold paren_level_upto.
  rewrite Z2Nat.inj_add by lia. replace (Z.to_nat 1) with 1%nat by lia.
  replace (Z.to_nat i + 1)%nat with (S (Z.to_nat i)) by lia.
  rewrite paren_level_upto_nat_S. assert (Z.of_nat (Z.to_nat i) = i) by lia. rewrite H. reflexivity.
Qed.

Lemma paren_nonnegative_prefix_0 : forall l, paren_nonnegative_prefix 0 l.
Proof. intros. unfold paren_nonnegative_prefix. intros k Hk. lia. Qed.

Lemma paren_level_upto_nonpos : forall i l, i <= 0 -> paren_level_upto i l = 0.
Proof. intros i l Hi. unfold paren_level_upto. replace (Z.to_nat i) with 0%nat by lia. reflexivity. Qed.

Lemma paren_nonnegative_prefix_S : forall i l,
  paren_nonnegative_prefix (i + 1) l <-> paren_nonnegative_prefix i l /\ 0 <= paren_level_upto (i + 1) l.
Proof.
  intros i l. unfold paren_nonnegative_prefix. split.
  - intros H. split.
    + intros k Hk. apply H. lia.
    + destruct (Z_le_gt_dec 0 i) as [Hi | Hi].
      * apply (H i). split; lia.
      * assert (i + 1 <= 0) by lia. pose proof (paren_level_upto_nonpos (i + 1) l H0). rewrite H1. lia.
  - intros [H1 H2] k Hk. assert (k < i \/ k = i) as [Hlt | Heq] by lia.
    + apply H1. lia. + subst k. exact H2.
Qed.

Lemma Znth_app_l_char : forall l i, 0 <= i < Zlength l ->
  Znth i (app l (cons 0 nil)) 0 = Znth i l 0.
Proof. intros l i Hi. erewrite (@app_Znth1 Z 0 l (cons 0 nil) i Hi). reflexivity. Qed.

Lemma bool_of_spec : forall z, bool_of z = true <-> z = 1.
Proof. intros. unfold bool_of. rewrite Z.eqb_eq. tauto. Qed.

(* Witness proofs *)

Lemma proof_of_p061_correct_bracketing_safety_wit_4 : p061_correct_bracketing_safety_wit_4.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    pose proof (paren_level_upto_bound_simple i l H1).
    rewrite <- H4 in H7. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p061_correct_bracketing_entail_wit_1 : p061_correct_bracketing_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  { cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))).
    rewrite H. cancel. }
  { split_pures.
    - dump_pre_spatial. lia.
    - dump_pre_spatial. lia.
    - dump_pre_spatial. lia.
    - dump_pre_spatial. rewrite paren_level_upto_0. lia.
    - dump_pre_spatial. lia.
    - dump_pre_spatial. apply paren_nonnegative_prefix_0. }
Qed.

Lemma proof_of_p061_correct_bracketing_entail_wit_2_1 : p061_correct_bracketing_entail_wit_2_1.
Proof.
  pre_process.
  sep_apply_l_atomic (CharArray.full_Zlength brackets_pre (len + 1) (app l (cons 0 nil))).
  Intros_p Hzlen.
  entailer!.
  - apply paren_nonnegative_prefix_S. split; [exact H8 | ].
    rewrite paren_level_upto_S by lia.
    rewrite <- H6.
    assert (Hchar_val : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
    { apply Znth_app_l_char. rewrite Hzlen. lia. }
    assert (paren_delta (Znth i l 0) = 0).
    { unfold paren_delta.
      destruct (Z.eqb (Znth i l 0) 40) eqn:H40.
      - exfalso. apply H1. rewrite <- Hchar_val. apply Z.eqb_eq in H40. exact H40.
      - destruct (Z.eqb (Znth i l 0) 41) eqn:H41.
        + exfalso. apply H0. rewrite <- Hchar_val. apply Z.eqb_eq in H41. exact H41.
        + reflexivity. }
    rewrite H. lia.
  - rewrite paren_level_upto_S by lia. rewrite <- H6.
    assert (Hchar_val : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
    { apply Znth_app_l_char. rewrite Hzlen. lia. }
    assert (paren_delta (Znth i l 0) = 0).
    { unfold paren_delta.
      destruct (Z.eqb (Znth i l 0) 40) eqn:H40.
      - exfalso. apply H1. rewrite <- Hchar_val. apply Z.eqb_eq in H40. exact H40.
      - destruct (Z.eqb (Znth i l 0) 41) eqn:H41.
        + exfalso. apply H0. rewrite <- Hchar_val. apply Z.eqb_eq in H41. exact H41.
        + reflexivity. }
    rewrite H. lia.
Qed.

Lemma proof_of_p061_correct_bracketing_entail_wit_2_2 : p061_correct_bracketing_entail_wit_2_2.
Proof.
  pre_process.
  sep_apply_l_atomic (CharArray.full_Zlength brackets_pre (len + 1) (app l (cons 0 nil))).
  Intros_p Hzlen.
  entailer!.
  - apply paren_nonnegative_prefix_S. split; [exact H8 | ].
    rewrite paren_level_upto_S by lia. rewrite <- H6.
    assert (Hchar_val : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
    { apply Znth_app_l_char. rewrite Hzlen. lia. }
    assert (paren_delta (Znth i l 0) = -1).
    { unfold paren_delta.
      destruct (Z.eqb (Znth i l 0) 40) eqn:H40.
      - exfalso. apply H2. rewrite <- Hchar_val. apply Z.eqb_eq in H40. exact H40.
      - destruct (Z.eqb (Znth i l 0) 41) eqn:H41.
        + apply Z.eqb_eq in H41. subst. reflexivity.
        + exfalso. apply H1. rewrite <- Hchar_val. apply Z.eqb_eq in H41. exact H41. }
    rewrite H. lia.
  - rewrite paren_level_upto_S by lia. rewrite <- H6.
    assert (Hchar_val : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
    { apply Znth_app_l_char. rewrite Hzlen. lia. }
    assert (paren_delta (Znth i l 0) = -1).
    { unfold paren_delta.
      destruct (Z.eqb (Znth i l 0) 40) eqn:H40.
      - exfalso. apply H2. rewrite <- Hchar_val. apply Z.eqb_eq in H40. exact H40.
      - destruct (Z.eqb (Znth i l 0) 41) eqn:H41.
        + apply Z.eqb_eq in H41. subst. reflexivity.
        + exfalso. apply H1. rewrite <- Hchar_val. apply Z.eqb_eq in H41. exact H41. }
    rewrite H. lia.
Qed.

Lemma proof_of_p061_correct_bracketing_entail_wit_2_3 : p061_correct_bracketing_entail_wit_2_3.
Proof.
  pre_process.
  sep_apply_l_atomic (CharArray.full_Zlength brackets_pre (len + 1) (app l (cons 0 nil))).
  Intros_p Hzlen.
  entailer!.
  - apply paren_nonnegative_prefix_S. split; [exact H8 | ].
    rewrite paren_level_upto_S by lia. rewrite <- H6.
    assert (Hchar_val : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
    { apply Znth_app_l_char. rewrite Hzlen. lia. }
    assert (paren_delta (Znth i l 0) = 1).
    { unfold paren_delta.
      destruct (Z.eqb (Znth i l 0) 40) eqn:H40.
      - apply Z.eqb_eq in H40. subst. reflexivity.
      - destruct (Z.eqb (Znth i l 0) 41) eqn:H41.
        + exfalso. apply H2. rewrite <- Hchar_val. apply Z.eqb_eq in H41. exact H41.
        + exfalso. apply H1. rewrite <- Hchar_val. apply Z.eqb_eq in H41. exact H41. }
    rewrite H. lia.
  - rewrite paren_level_upto_S by lia. rewrite <- H6.
    assert (Hchar_val : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
    { apply Znth_app_l_char. rewrite Hzlen. lia. }
    assert (paren_delta (Znth i l 0) = 1).
    { unfold paren_delta.
      destruct (Z.eqb (Znth i l 0) 40) eqn:H40.
      - apply Z.eqb_eq in H40. subst. reflexivity.
      - destruct (Z.eqb (Znth i l 0) 41) eqn:H41.
        + exfalso. apply H2. rewrite <- Hchar_val. apply Z.eqb_eq in H41. exact H41.
        + exfalso. apply H1. rewrite <- Hchar_val. apply Z.eqb_eq in H41. exact H41. }
    rewrite H. lia.
Qed.

Lemma proof_of_p061_correct_bracketing_return_wit_1 : p061_correct_bracketing_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = len) by lia. subst i.
  split_pure_spatial.
  { cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))). }
  { split_pures.
    - dump_pre_spatial. exact H.
    - dump_pre_spatial.
      unfold problem_61_spec. rewrite bool_of_spec.
      split; intro.
      * unfold paren_balanced. split.
        -- rewrite H0. rewrite H4. symmetry. apply H2.
        -- exact H1.
      * reflexivity. }
Qed.

Lemma proof_of_p061_correct_bracketing_return_wit_2 : p061_correct_bracketing_return_wit_2.
Proof.
  pre_process.
  assert (Hi : i = len) by lia. subst i.
  split_pure_spatial.
  { cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))). }
  { split_pures.
    - dump_pre_spatial. exact H.
    - dump_pre_spatial.
      unfold problem_61_spec. rewrite bool_of_spec.
      split.
      * intros Heq. apply Z.eqb_eq in Heq.
        unfold paren_balanced. intros [Hbal Hnonneg].
        rewrite H0 in Hbal. rewrite H4 in Hbal. lia.
      * intro Hbal. exfalso.
        unfold paren_balanced in Hbal. destruct Hbal as [Hbal Hnonneg].
        rewrite H0 in Hbal. rewrite H4 in Hbal. lia. }
Qed.

Lemma proof_of_p061_correct_bracketing_return_wit_3 : p061_correct_bracketing_return_wit_3.
Proof.
  pre_process.
  sep_apply_l_atomic (CharArray.full_Zlength brackets_pre (len + 1) (app l (cons 0 nil))).
  Intros_p Hzlen.
  assert (Hchar_val : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
  { apply Znth_app_l_char. rewrite Hzlen. lia. }
  rewrite Hchar_val in *.
  assert (Hdelta : paren_delta (Znth i l 0) = -1).
  { unfold paren_delta.
    destruct (Z.eqb (Znth i l 0) 40) eqn:H40.
    - exfalso. apply H3. apply Z.eqb_eq in H40. exact H40.
    - destruct (Z.eqb (Znth i l 0) 41) eqn:H41.
      + apply Z.eqb_eq in H41. subst. reflexivity.
      + exfalso. apply H2. apply Z.eqb_eq in H41. exact H41. }
  assert (Hlevel_next : paren_level_upto (i + 1) l = level - 1).
  { rewrite paren_level_upto_S by lia. rewrite Hdelta. lia. }
  rewrite Hlevel_next in H.
  assert (level = 0) by lia. subst level.
  split_pure_spatial.
  { cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))). }
  { split_pures.
    - dump_pre_spatial. exact H0.
    - dump_pre_spatial.
      unfold problem_61_spec. rewrite bool_of_spec.
      split.
      * intros Heq. apply Z.eqb_eq in Heq. inversion Heq.
      * intros Hbal. unfold paren_balanced in Hbal. destruct Hbal as [_ Hnonneg].
        assert (i + 1 <= Zlength l) by (rewrite H4; lia).
        apply Hnonneg in H1. lia. }
Qed.

