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
From SimpleC.EE.CAV.verify_20260804_08521519589_p119_match_parens Require Import p119_match_parens_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p119_match_parens.
Local Open Scope sac.

(* ---- Helper lemmas ---- *)

Lemma paren_delta_bound : forall x, -1 <= paren_delta x <= 1.
Proof.
  intros. unfold paren_delta.
  destruct (Z.eqb x 40) eqn:Heq40.
  - rewrite Z.eqb_eq in Heq40. subst. lia.
  - destruct (Z.eqb x 41) eqn:Heq41.
    + rewrite Z.eqb_eq in Heq41. subst. lia.
    + lia.
Qed.

Lemma paren_level_upto_nat_bound : forall n l,
  - (Z.of_nat n) <= paren_level_upto_nat n l <= Z.of_nat n.
Proof.
  induction n; intros l; simpl.
  - lia.
  - pose proof (paren_delta_bound (Znth (Z.of_nat n) l 0)).
    specialize (IHn l).
    lia.
Qed.

Lemma paren_level_upto_bound : forall i l,
  0 <= i ->
  -i <= paren_level_upto i l <= i.
Proof.
  intros. unfold paren_level_upto.
  pose proof (paren_level_upto_nat_bound (Z.to_nat i) l).
  rewrite Z2Nat.id in H0 by lia.
  exact H0.
Qed.

Lemma paren_level_upto_S : forall i l,
  0 <= i ->
  paren_level_upto (i + 1) l = paren_level_upto i l + paren_delta (Znth i l 0).
Proof.
  intros.
  unfold paren_level_upto.
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
  simpl.
  rewrite Z2Nat.id by lia.
  reflexivity.
Qed.

Lemma paren_good_prefix_flag_S_nonneg : forall i l,
  0 <= i ->
  paren_level_upto (i + 1) l >= 0 ->
  paren_good_prefix_flag (i + 1) l = paren_good_prefix_flag i l.
Proof.
  intros.
  unfold paren_good_prefix_flag, paren_good_prefix_bool_nat.
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
  simpl.
  replace (Z.of_nat (Z.to_nat i)) with i by (apply Z2Nat.id; lia).
  apply Z.leb_le in H0.
  rewrite H0.
  simpl.
  destruct (paren_good_prefix_bool_nat (Z.to_nat i) l); reflexivity.
Qed.

Lemma paren_good_prefix_flag_S_neg : forall i l,
  0 <= i ->
  paren_level_upto (i + 1) l < 0 ->
  paren_good_prefix_flag (i + 1) l = 0.
Proof.
  intros.
  unfold paren_good_prefix_flag, paren_good_prefix_bool_nat.
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
  simpl.
  replace (Z.of_nat (Z.to_nat i)) with i by (apply Z2Nat.id; lia).
  apply Z.leb_nle in H0.
  rewrite H0.
  reflexivity.
Qed.

Lemma paren_level_upto_0 : forall l, paren_level_upto 0 l = 0.
Proof.
  intros. unfold paren_level_upto. simpl. reflexivity.
Qed.

Lemma paren_good_prefix_flag_0 : forall l, paren_good_prefix_flag 0 l = 1.
Proof.
  intros. unfold paren_good_prefix_flag. simpl. reflexivity.
Qed.

Lemma paren_delta_40 : paren_delta 40 = 1.
Proof.
  unfold paren_delta. rewrite Z.eqb_refl. reflexivity.
Qed.

Lemma paren_delta_41 : paren_delta 41 = -1.
Proof.
  unfold paren_delta. rewrite Z.eqb_refl. simpl. rewrite Z.eqb_refl. reflexivity.
Qed.

Lemma paren_delta_other : forall x, x <> 40 -> x <> 41 -> paren_delta x = 0.
Proof.
  intros. unfold paren_delta.
  destruct (Z.eqb x 40) eqn:Heq40.
  - apply Z.eqb_eq in Heq40. contradiction.
  - destruct (Z.eqb x 41) eqn:Heq41.
    + apply Z.eqb_eq in Heq41. contradiction.
    + reflexivity.
Qed.

(* ---- Safety witnesses: integer overflow bounds checks ---- *)

Ltac safety_proof :=
  pre_process;
  split_pures;
  [ apply dump_spatial_left; lia
  | apply dump_spatial_left; lia ].

Lemma proof_of_p119_match_parens_safety_wit_5 : p119_match_parens_safety_wit_5.
Proof. safety_proof. Qed.

Lemma proof_of_p119_match_parens_safety_wit_8 : p119_match_parens_safety_wit_8.
Proof. safety_proof. Qed.

Lemma proof_of_p119_match_parens_safety_wit_24 : p119_match_parens_safety_wit_24.
Proof. safety_proof. Qed.

Lemma proof_of_p119_match_parens_safety_wit_27 : p119_match_parens_safety_wit_27.
Proof. safety_proof. Qed.

Lemma proof_of_p119_match_parens_safety_wit_49 : p119_match_parens_safety_wit_49.
Proof. safety_proof. Qed.

Lemma proof_of_p119_match_parens_safety_wit_52 : p119_match_parens_safety_wit_52.
Proof. safety_proof. Qed.

Lemma proof_of_p119_match_parens_safety_wit_68 : p119_match_parens_safety_wit_68.
Proof. safety_proof. Qed.

Lemma proof_of_p119_match_parens_safety_wit_71 : p119_match_parens_safety_wit_71.
Proof. safety_proof. Qed.

(* ---- Entailment witness: Loop 1 entry ---- *)

Lemma proof_of_p119_match_parens_entail_wit_1 : p119_match_parens_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s1_pre (len1 + 1) (app l1 (cons 0 nil))).
    cancel (CharArray.full s2_pre (len2 + 1) (app l2 (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite paren_level_upto_0. reflexivity.
    + dump_pre_spatial. rewrite paren_good_prefix_flag_0. reflexivity.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
Qed.

(* ---- Entailment witnesses: Loop 1 body preservation (6 cases) ---- *)

Ltac entail_loop1_body_case char_eq char_cond_delta :=
  pre_process;
  split_pure_spatial;
  [ cancel (CharArray.full s1_pre (len1 + 1) (app l1 (cons 0 nil)));
    cancel (CharArray.full s2_pre (len2 + 1) (app l2 (cons 0 nil)))
  | split_pures ].

Lemma proof_of_p119_match_parens_entail_wit_2_1 : p119_match_parens_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s1_pre (len1 + 1) (app l1 (cons 0 nil))).
    cancel (CharArray.full s2_pre (len2 + 1) (app l2 (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite paren_level_upto_S by lia.
      rewrite H. rewrite paren_delta_40. lia.
    + dump_pre_spatial.
      rewrite paren_good_prefix_flag_S_neg by lia.
      { reflexivity. }
      rewrite paren_level_upto_S by lia.
      rewrite H. rewrite paren_delta_40. lia.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
Qed.

Lemma proof_of_p119_match_parens_entail_wit_2_2 : p119_match_parens_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s1_pre (len1 + 1) (app l1 (cons 0 nil))).
    cancel (CharArray.full s2_pre (len2 + 1) (app l2 (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite paren_level_upto_S by lia.
      rewrite H. rewrite paren_delta_41. lia.
    + dump_pre_spatial.
      rewrite paren_good_prefix_flag_S_neg by lia.
      { reflexivity. }
      rewrite paren_level_upto_S by lia.
      rewrite H. rewrite paren_delta_41. lia.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
Qed.

Lemma proof_of_p119_match_parens_entail_wit_2_3 : p119_match_parens_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s1_pre (len1 + 1) (app l1 (cons 0 nil))).
    cancel (CharArray.full s2_pre (len2 + 1) (app l2 (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite paren_level_upto_S by lia.
      rewrite H. rewrite paren_delta_other by assumption. lia.
    + dump_pre_spatial.
      rewrite paren_good_prefix_flag_S_neg by lia.
      { reflexivity. }
      rewrite paren_level_upto_S by lia.
      rewrite H. rewrite paren_delta_other by assumption. lia.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
Qed.

Lemma proof_of_p119_match_parens_entail_wit_2_4 : p119_match_parens_entail_wit_2_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s1_pre (len1 + 1) (app l1 (cons 0 nil))).
    cancel (CharArray.full s2_pre (len2 + 1) (app l2 (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite paren_level_upto_S by lia.
      rewrite H. rewrite paren_delta_other by assumption. lia.
    + dump_pre_spatial.
      rewrite paren_good_prefix_flag_S_nonneg by lia.
      { rewrite H. reflexivity. }
      rewrite paren_level_upto_S by lia.
      rewrite H. rewrite paren_delta_other by assumption. lia.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
Qed.

Lemma proof_of_p119_match_parens_entail_wit_2_5 : p119_match_parens_entail_wit_2_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s1_pre (len1 + 1) (app l1 (cons 0 nil))).
    cancel (CharArray.full s2_pre (len2 + 1) (app l2 (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite paren_level_upto_S by lia.
      rewrite H. rewrite paren_delta_41. lia.
    + dump_pre_spatial.
      rewrite paren_good_prefix_flag_S_nonneg by lia.
      { rewrite H. reflexivity. }
      rewrite paren_level_upto_S by lia.
      rewrite H. rewrite paren_delta_41. lia.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
Qed.

Lemma proof_of_p119_match_parens_entail_wit_2_6 : p119_match_parens_entail_wit_2_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s1_pre (len1 + 1) (app l1 (cons 0 nil))).
    cancel (CharArray.full s2_pre (len2 + 1) (app l2 (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite paren_level_upto_S by lia.
      rewrite H. rewrite paren_delta_40. lia.
    + dump_pre_spatial.
      rewrite paren_good_prefix_flag_S_nonneg by lia.
      { rewrite H. reflexivity. }
      rewrite paren_level_upto_S by lia.
      rewrite H. rewrite paren_delta_40. lia.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
Qed.

(* ---- Entailment witness: Loop 1 exit -> Loop 2 entry ---- *)

Lemma proof_of_p119_match_parens_entail_wit_3 : p119_match_parens_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s1_pre (len1 + 1) (app l1 (cons 0 nil))).
    cancel (CharArray.full s2_pre (len2 + 1) (app l2 (cons 0 nil))).
  - assert (Hi_eq : i = len1) by lia.
    subst i.
    rewrite H0 in H1.
    exists (paren_level_upto len1 l1).
    split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. rewrite paren_level_upto_0. lia.
    + dump_pre_spatial.
      split; intros Hcan1.
      * destruct Hcan1. split; [exact Hcan1 |].
        intros k Hk. assert (k = 0) by lia. subst k. rewrite paren_level_upto_0. lia.
      * exfalso. apply Hcan1. reflexivity.
    + dump_pre_spatial.
      split; intros Hcan0.
      * exfalso. apply Hcan0. reflexivity.
      * destruct Hcan0 as [Hbad | [k [Hk Hneg]]].
        -- left. exact Hbad.
        -- assert (k = 0) by lia. subst k. rewrite paren_level_upto_0 in Hneg. lia.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
Qed.

(* ---- Entailment witnesses: Loop 2 body preservation (6 cases) ---- *)

Lemma proof_of_p119_match_parens_entail_wit_4_1 : p119_match_parens_entail_wit_4_1.
Proof.
  pre_process.
  Intros_p Hbase.
  split_pure_spatial.
  - cancel (CharArray.full s2_pre (len2 + 1) (app l2 (cons 0 nil))).
    cancel (CharArray.full s1_pre (len1 + 1) (app l1 (cons 0 nil))).
  - exists (paren_level_upto len1 l1).
    split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      rewrite paren_level_upto_S by lia.
      rewrite H. rewrite paren_delta_40. lia.
    + dump_pre_spatial.
      split; intros Hdisc; [exfalso; apply Hdisc; reflexivity |].
      right. exists (i + 1). split; [lia |].
      rewrite paren_level_upto_S by lia.
      rewrite H. rewrite paren_delta_40. lia.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
Qed.

Lemma proof_of_p119_match_parens_entail_wit_4_2 : p119_match_parens_entail_wit_4_2.
Proof.
  pre_process.
  Intros_p Hbase.
  split_pure_spatial.
  - cancel (CharArray.full s2_pre (len2 + 1) (app l2 (cons 0 nil))).
    cancel (CharArray.full s1_pre (len1 + 1) (app l1 (cons 0 nil))).
  - exists (paren_level_upto len1 l1).
    split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      rewrite paren_level_upto_S by lia.
      rewrite H. rewrite paren_delta_41. lia.
    + dump_pre_spatial.
      split; intros Hdisc; [exfalso; apply Hdisc; reflexivity |].
      right. exists (i + 1). split; [lia |].
      rewrite paren_level_upto_S by lia.
      rewrite H. rewrite paren_delta_41. lia.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
Qed.

Lemma proof_of_p119_match_parens_entail_wit_4_3 : p119_match_parens_entail_wit_4_3.
Proof.
  pre_process.
  Intros_p Hbase.
  split_pure_spatial.
  - cancel (CharArray.full s2_pre (len2 + 1) (app l2 (cons 0 nil))).
    cancel (CharArray.full s1_pre (len1 + 1) (app l1 (cons 0 nil))).
  - exists (paren_level_upto len1 l1).
    split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      rewrite paren_level_upto_S by lia.
      rewrite H. rewrite paren_delta_other by assumption. lia.
    + dump_pre_spatial.
      split; intros Hdisc; [exfalso; apply Hdisc; reflexivity |].
      right. exists (i + 1). split; [lia |].
      rewrite paren_level_upto_S by lia.
      rewrite H. rewrite paren_delta_other by assumption. lia.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
Qed.

Lemma proof_of_p119_match_parens_entail_wit_4_4 : p119_match_parens_entail_wit_4_4.
Proof.
  pre_process.
  Intros_p Hbase.
  split_pure_spatial.
  - cancel (CharArray.full s2_pre (len2 + 1) (app l2 (cons 0 nil))).
    cancel (CharArray.full s1_pre (len1 + 1) (app l1 (cons 0 nil))).
  - exists (paren_level_upto len1 l1).
    split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      rewrite paren_level_upto_S by lia.
      rewrite H. rewrite paren_delta_other by assumption. lia.
    + dump_pre_spatial.
      split; intros Hcan1.
      * destruct Hcan1. split; [exact Hcan1 |].
        intros k Hk. destruct (Z.eq_dec k (i + 1)).
        -- subst k. rewrite paren_level_upto_S by lia.
           rewrite H. rewrite paren_delta_other by assumption. lia.
        -- apply H0. lia.
      * exfalso. apply Hcan1. reflexivity.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
Qed.

Lemma proof_of_p119_match_parens_entail_wit_4_5 : p119_match_parens_entail_wit_4_5.
Proof.
  pre_process.
  Intros_p Hbase.
  split_pure_spatial.
  - cancel (CharArray.full s2_pre (len2 + 1) (app l2 (cons 0 nil))).
    cancel (CharArray.full s1_pre (len1 + 1) (app l1 (cons 0 nil))).
  - exists (paren_level_upto len1 l1).
    split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      rewrite paren_level_upto_S by lia.
      rewrite H. rewrite paren_delta_41. lia.
    + dump_pre_spatial.
      split; intros Hcan1.
      * destruct Hcan1. split; [exact Hcan1 |].
        intros k Hk. destruct (Z.eq_dec k (i + 1)).
        -- subst k. rewrite paren_level_upto_S by lia.
           rewrite H. rewrite paren_delta_41. lia.
        -- apply H0. lia.
      * exfalso. apply Hcan1. reflexivity.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
Qed.

Lemma proof_of_p119_match_parens_entail_wit_4_6 : p119_match_parens_entail_wit_4_6.
Proof.
  pre_process.
  Intros_p Hbase.
  split_pure_spatial.
  - cancel (CharArray.full s2_pre (len2 + 1) (app l2 (cons 0 nil))).
    cancel (CharArray.full s1_pre (len1 + 1) (app l1 (cons 0 nil))).
  - exists (paren_level_upto len1 l1).
    split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      rewrite paren_level_upto_S by lia.
      rewrite H. rewrite paren_delta_40. lia.
    + dump_pre_spatial.
      split; intros Hcan1.
      * destruct Hcan1. split; [exact Hcan1 |].
        intros k Hk. destruct (Z.eq_dec k (i + 1)).
        -- subst k. rewrite paren_level_upto_S by lia.
           rewrite H. rewrite paren_delta_40. lia.
        -- apply H0. lia.
      * exfalso. apply Hcan1. reflexivity.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
Qed.

(* ---- Entailment witness: Loop 2 exit (first attempt done) ---- *)

Lemma proof_of_p119_match_parens_entail_wit_5 : p119_match_parens_entail_wit_5.
Proof.
  pre_process.
  Intros_p Hbase.
  split_pure_spatial.
  - cancel (CharArray.full s1_pre (len1 + 1) (app l1 (cons 0 nil))).
    cancel (CharArray.full s2_pre (len2 + 1) (app l2 (cons 0 nil))).
  - assert (Hi_eq : i = len2) by lia.
    subst i. rewrite H in H0.
    split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite paren_level_upto_0. reflexivity.
    + dump_pre_spatial. rewrite paren_good_prefix_flag_0. reflexivity.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
Qed.

(* ---- Entailment witnesses: Loop 3 body preservation (6 cases) ---- *)

Lemma proof_of_p119_match_parens_entail_wit_6_1 : p119_match_parens_entail_wit_6_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s2_pre (len2 + 1) (app l2 (cons 0 nil))).
    cancel (CharArray.full s1_pre (len1 + 1) (app l1 (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite paren_level_upto_0. reflexivity.
    + dump_pre_spatial. rewrite paren_good_prefix_flag_0. reflexivity.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
Qed.

Lemma proof_of_p119_match_parens_entail_wit_6_2 : p119_match_parens_entail_wit_6_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s2_pre (len2 + 1) (app l2 (cons 0 nil))).
    cancel (CharArray.full s1_pre (len1 + 1) (app l1 (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite paren_level_upto_S by lia.
      rewrite H. rewrite paren_delta_40. lia.
    + dump_pre_spatial.
      rewrite paren_good_prefix_flag_S_neg by lia.
      { reflexivity. }
      rewrite paren_level_upto_S by lia.
      rewrite H. rewrite paren_delta_40. lia.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
Qed.

Lemma proof_of_p119_match_parens_entail_wit_6_3 : p119_match_parens_entail_wit_6_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s2_pre (len2 + 1) (app l2 (cons 0 nil))).
    cancel (CharArray.full s1_pre (len1 + 1) (app l1 (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite paren_level_upto_S by lia.
      rewrite H. rewrite paren_delta_41. lia.
    + dump_pre_spatial.
      rewrite paren_good_prefix_flag_S_neg by lia.
      { reflexivity. }
      rewrite paren_level_upto_S by lia.
      rewrite H. rewrite paren_delta_41. lia.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
Qed.

Lemma proof_of_p119_match_parens_entail_wit_6_4 : p119_match_parens_entail_wit_6_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s2_pre (len2 + 1) (app l2 (cons 0 nil))).
    cancel (CharArray.full s1_pre (len1 + 1) (app l1 (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite paren_level_upto_S by lia.
      rewrite H. rewrite paren_delta_other by assumption. lia.
    + dump_pre_spatial.
      rewrite paren_good_prefix_flag_S_neg by lia.
      { reflexivity. }
      rewrite paren_level_upto_S by lia.
      rewrite H. rewrite paren_delta_other by assumption. lia.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
Qed.

Lemma proof_of_p119_match_parens_entail_wit_6_5 : p119_match_parens_entail_wit_6_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s2_pre (len2 + 1) (app l2 (cons 0 nil))).
    cancel (CharArray.full s1_pre (len1 + 1) (app l1 (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite paren_level_upto_S by lia.
      rewrite H. rewrite paren_delta_other by assumption. lia.
    + dump_pre_spatial.
      rewrite paren_good_prefix_flag_S_nonneg by lia.
      { rewrite H. reflexivity. }
      rewrite paren_level_upto_S by lia.
      rewrite H. rewrite paren_delta_other by assumption. lia.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
Qed.

Lemma proof_of_p119_match_parens_entail_wit_6_6 : p119_match_parens_entail_wit_6_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s2_pre (len2 + 1) (app l2 (cons 0 nil))).
    cancel (CharArray.full s1_pre (len1 + 1) (app l1 (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite paren_level_upto_S by lia.
      rewrite H. rewrite paren_delta_41. lia.
    + dump_pre_spatial.
      rewrite paren_good_prefix_flag_S_nonneg by lia.
      { rewrite H. reflexivity. }
      rewrite paren_level_upto_S by lia.
      rewrite H. rewrite paren_delta_41. lia.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
Qed.

(* ---- Entailment witness: Loop 3 exit -> Loop 4 entry ---- *)

Lemma proof_of_p119_match_parens_entail_wit_7 : p119_match_parens_entail_wit_7.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s2_pre (len2 + 1) (app l2 (cons 0 nil))).
    cancel (CharArray.full s1_pre (len1 + 1) (app l1 (cons 0 nil))).
  - assert (Hi_eq : i = len2) by lia.
    subst i. rewrite H0 in H1.
    exists (paren_level_upto len2 l2).
    split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. rewrite paren_level_upto_0. lia.
    + dump_pre_spatial.
      split; intros Hcan1.
      * destruct Hcan1. split; [exact Hcan1 |].
        intros k Hk. assert (k = 0) by lia. subst k. rewrite paren_level_upto_0. lia.
      * exfalso. apply Hcan1. reflexivity.
    + dump_pre_spatial.
      split; intros Hcan0.
      * exfalso. apply Hcan0. reflexivity.
      * destruct Hcan0 as [Hbad | [k [Hk Hneg]]].
        -- left. exact Hbad.
        -- assert (k = 0) by lia. subst k. rewrite paren_level_upto_0 in Hneg. lia.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
Qed.

(* ---- Entailment witnesses: Loop 4 body preservation (6 cases) ---- *)

Lemma proof_of_p119_match_parens_entail_wit_8_1 : p119_match_parens_entail_wit_8_1.
Proof.
  pre_process.
  Intros_p Hbase.
  split_pure_spatial.
  - cancel (CharArray.full s1_pre (len1 + 1) (app l1 (cons 0 nil))).
    cancel (CharArray.full s2_pre (len2 + 1) (app l2 (cons 0 nil))).
  - exists (paren_level_upto len2 l2).
    split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      rewrite paren_level_upto_S by lia.
      rewrite H. rewrite paren_delta_40. lia.
    + dump_pre_spatial.
      split; intros Hdisc; [exfalso; apply Hdisc; reflexivity |].
      right. exists (i + 1). split; [lia |].
      rewrite paren_level_upto_S by lia.
      rewrite H. rewrite paren_delta_40. lia.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
Qed.

Lemma proof_of_p119_match_parens_entail_wit_8_2 : p119_match_parens_entail_wit_8_2.
Proof.
  pre_process.
  Intros_p Hbase.
  split_pure_spatial.
  - cancel (CharArray.full s1_pre (len1 + 1) (app l1 (cons 0 nil))).
    cancel (CharArray.full s2_pre (len2 + 1) (app l2 (cons 0 nil))).
  - exists (paren_level_upto len2 l2).
    split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      rewrite paren_level_upto_S by lia.
      rewrite H. rewrite paren_delta_41. lia.
    + dump_pre_spatial.
      split; intros Hdisc; [exfalso; apply Hdisc; reflexivity |].
      right. exists (i + 1). split; [lia |].
      rewrite paren_level_upto_S by lia.
      rewrite H. rewrite paren_delta_41. lia.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
Qed.

Lemma proof_of_p119_match_parens_entail_wit_8_3 : p119_match_parens_entail_wit_8_3.
Proof.
  pre_process.
  Intros_p Hbase.
  split_pure_spatial.
  - cancel (CharArray.full s1_pre (len1 + 1) (app l1 (cons 0 nil))).
    cancel (CharArray.full s2_pre (len2 + 1) (app l2 (cons 0 nil))).
  - exists (paren_level_upto len2 l2).
    split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      rewrite paren_level_upto_S by lia.
      rewrite H. rewrite paren_delta_other by assumption. lia.
    + dump_pre_spatial.
      split; intros Hdisc; [exfalso; apply Hdisc; reflexivity |].
      right. exists (i + 1). split; [lia |].
      rewrite paren_level_upto_S by lia.
      rewrite H. rewrite paren_delta_other by assumption. lia.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
Qed.

Lemma proof_of_p119_match_parens_entail_wit_8_4 : p119_match_parens_entail_wit_8_4.
Proof.
  pre_process.
  Intros_p Hbase.
  split_pure_spatial.
  - cancel (CharArray.full s1_pre (len1 + 1) (app l1 (cons 0 nil))).
    cancel (CharArray.full s2_pre (len2 + 1) (app l2 (cons 0 nil))).
  - exists (paren_level_upto len2 l2).
    split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      rewrite paren_level_upto_S by lia.
      rewrite H. rewrite paren_delta_other by assumption. lia.
    + dump_pre_spatial.
      split; intros Hcan1.
      * destruct Hcan1. split; [exact Hcan1 |].
        intros k Hk. destruct (Z.eq_dec k (i + 1)).
        -- subst k. rewrite paren_level_upto_S by lia.
           rewrite H. rewrite paren_delta_other by assumption. lia.
        -- apply H0. lia.
      * exfalso. apply Hcan1. reflexivity.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
Qed.

Lemma proof_of_p119_match_parens_entail_wit_8_5 : p119_match_parens_entail_wit_8_5.
Proof.
  pre_process.
  Intros_p Hbase.
  split_pure_spatial.
  - cancel (CharArray.full s1_pre (len1 + 1) (app l1 (cons 0 nil))).
    cancel (CharArray.full s2_pre (len2 + 1) (app l2 (cons 0 nil))).
  - exists (paren_level_upto len2 l2).
    split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      rewrite paren_level_upto_S by lia.
      rewrite H. rewrite paren_delta_41. lia.
    + dump_pre_spatial.
      split; intros Hcan1.
      * destruct Hcan1. split; [exact Hcan1 |].
        intros k Hk. destruct (Z.eq_dec k (i + 1)).
        -- subst k. rewrite paren_level_upto_S by lia.
           rewrite H. rewrite paren_delta_41. lia.
        -- apply H0. lia.
      * exfalso. apply Hcan1. reflexivity.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
Qed.

Lemma proof_of_p119_match_parens_entail_wit_8_6 : p119_match_parens_entail_wit_8_6.
Proof.
  pre_process.
  Intros_p Hbase.
  split_pure_spatial.
  - cancel (CharArray.full s1_pre (len1 + 1) (app l1 (cons 0 nil))).
    cancel (CharArray.full s2_pre (len2 + 1) (app l2 (cons 0 nil))).
  - exists (paren_level_upto len2 l2).
    split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      rewrite paren_level_upto_S by lia.
      rewrite H. rewrite paren_delta_40. lia.
    + dump_pre_spatial.
      split; intros Hcan1.
      * destruct Hcan1. split; [exact Hcan1 |].
        intros k Hk. destruct (Z.eq_dec k (i + 1)).
        -- subst k. rewrite paren_level_upto_S by lia.
           rewrite H. rewrite paren_delta_40. lia.
        -- apply H0. lia.
      * exfalso. apply Hcan1. reflexivity.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
Qed.

(* ---- Return witnesses ---- *)

Lemma proof_of_p119_match_parens_return_wit_1 : p119_match_parens_return_wit_1.
Proof.
  pre_process.
  Intros_p Hbase.
  split_pure_spatial.
  - cancel (CharArray.full s1_pre (len1 + 1) (app l1 (cons 0 nil))).
    cancel (CharArray.full s2_pre (len2 + 1) (app l2 (cons 0 nil))).
  - assert (Hi_eq : i = len1) by lia.
    subst i. rewrite H in H0.
    split_pures.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial.
      unfold problem_119_spec, bool_of.
      rewrite Z.eqb_refl.
      split.
      * intros [_ Hdisc]. exfalso. apply Hdisc. reflexivity.
      * intro. exfalso. apply H. exact H1.
Qed.

Lemma proof_of_p119_match_parens_return_wit_2 : p119_match_parens_return_wit_2.
Proof.
  pre_process.
  Intros_p Hbase.
  split_pure_spatial.
  - cancel (CharArray.full s1_pre (len1 + 1) (app l1 (cons 0 nil))).
    cancel (CharArray.full s2_pre (len2 + 1) (app l2 (cons 0 nil))).
  - assert (Hi_eq : i = len1) by lia.
    subst i. rewrite H in H0.
    split_pures.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial.
      unfold problem_119_spec, bool_of.
      rewrite Z.eqb_refl.
      split; [intro; right | intro]; exact H0.
Qed.

Lemma proof_of_p119_match_parens_return_wit_3 : p119_match_parens_return_wit_3.
Proof.
  pre_process.
  Intros_p Hbase.
  split_pure_spatial.
  - cancel (CharArray.full s1_pre (len1 + 1) (app l1 (cons 0 nil))).
    cancel (CharArray.full s2_pre (len2 + 1) (app l2 (cons 0 nil))).
  - assert (Hi_eq : i = len2) by lia.
    subst i. rewrite H in H0.
    split_pures.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial.
      unfold problem_119_spec, bool_of.
      rewrite Z.eqb_refl.
      split; [intro; left | intro]; exact H0.
Qed.

Lemma proof_of_p119_match_parens_return_wit_4 : p119_match_parens_return_wit_4.
Proof.
  pre_process.
  Intros_p Hbase.
  split_pure_spatial.
  - cancel (CharArray.full s1_pre (len1 + 1) (app l1 (cons 0 nil))).
    cancel (CharArray.full s2_pre (len2 + 1) (app l2 (cons 0 nil))).
  - assert (Hi_eq : i = len2) by lia.
    subst i. rewrite H in H0.
    split_pures.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial.
      unfold problem_119_spec, bool_of.
      rewrite Z.eqb_refl.
      split.
      * intros [_ Hdisc]. exfalso. apply Hdisc. reflexivity.
      * intro. exfalso. apply H. exact H1.
Qed.