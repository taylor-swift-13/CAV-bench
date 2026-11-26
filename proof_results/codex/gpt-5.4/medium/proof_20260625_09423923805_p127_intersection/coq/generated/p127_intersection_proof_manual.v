Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.proof_20260625_09423923805_p127_intersection Require Import p127_intersection_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p127_intersection.
Local Open Scope sac.

Lemma proof_of_p127_intersection_safety_wit_5 : p127_intersection_safety_wit_5.
Proof.
  pre_process.
  entailer!.
  all: unfold interval_int_range, problem_127_pre in *; simpl in *.
  - destruct H4 as [_ Hr1]. destruct H5 as [_ Hr2].
    pose proof (Hr2 0 ltac:(lia)).
    pose proof (Hr2 1 ltac:(lia)).
    lia.
  - destruct H4 as [_ Hr1]. destruct H5 as [_ Hr2].
    pose proof (Hr2 0 ltac:(lia)).
    pose proof (Hr2 1 ltac:(lia)).
    lia.
Qed.

Lemma proof_of_p127_intersection_safety_wit_6 : p127_intersection_safety_wit_6.
Proof.
  pre_process.
  entailer!.
  all: unfold interval_int_range, problem_127_pre in *; simpl in *.
  - destruct H4 as [_ Hr1]. destruct H5 as [_ Hr2].
    pose proof (Hr1 0 ltac:(lia)).
    pose proof (Hr2 1 ltac:(lia)).
    lia.
  - destruct H4 as [_ Hr1]. destruct H5 as [_ Hr2].
    pose proof (Hr1 0 ltac:(lia)).
    pose proof (Hr2 1 ltac:(lia)).
    lia.
Qed.

Lemma proof_of_p127_intersection_safety_wit_7 : p127_intersection_safety_wit_7.
Proof.
  pre_process.
  entailer!.
  all: unfold interval_int_range, problem_127_pre in *; simpl in *.
  - destruct H4 as [_ Hr1]. destruct H5 as [_ Hr2].
    pose proof (Hr1 1 ltac:(lia)).
    pose proof (Hr2 0 ltac:(lia)).
    lia.
  - destruct H4 as [_ Hr1]. destruct H5 as [_ Hr2].
    pose proof (Hr1 1 ltac:(lia)).
    pose proof (Hr2 0 ltac:(lia)).
    lia.
Qed.

Lemma proof_of_p127_intersection_safety_wit_8 : p127_intersection_safety_wit_8.
Proof.
  pre_process.
  entailer!.
  all: unfold interval_int_range, problem_127_pre in *; simpl in *.
  - destruct H4 as [_ Hr1].
    pose proof (Hr1 0 ltac:(lia)).
    pose proof (Hr1 1 ltac:(lia)).
    lia.
  - destruct H4 as [_ Hr1].
    pose proof (Hr1 0 ltac:(lia)).
    pose proof (Hr1 1 ltac:(lia)).
    lia.
Qed.

Lemma proof_of_p127_intersection_safety_wit_12 : p127_intersection_safety_wit_12.
Proof.
  pre_process.
Qed.

Lemma proof_of_p127_intersection_entail_wit_1_1 : p127_intersection_entail_wit_1_1.
Proof.
  pre_process.
  entailer!.
  - unfold interval_int_range in H5. destruct H5 as [_ Hr].
    pose proof (Hr 0 ltac:(lia)).
    pose proof (Hr 1 ltac:(lia)).
    lia.
  - unfold interval_int_range in H5. destruct H5 as [_ Hr].
    pose proof (Hr 0 ltac:(lia)).
    pose proof (Hr 1 ltac:(lia)).
    lia.
  - unfold inter_len, inter_start, inter_end. simpl.
    rewrite Z.max_r by lia. rewrite Z.min_r by lia. lia.
  - unfold inter_end. simpl. rewrite Z.min_r by lia. reflexivity.
  - unfold inter_start. simpl. rewrite Z.max_r by lia. reflexivity.
Qed.

Lemma proof_of_p127_intersection_entail_wit_1_2 : p127_intersection_entail_wit_1_2.
Proof.
  pre_process.
  entailer!.
  - unfold interval_int_range in H4, H5.
    destruct H4 as [_ Hr1]. destruct H5 as [_ Hr2].
    pose proof (Hr1 0 ltac:(lia)).
    pose proof (Hr2 1 ltac:(lia)).
    lia.
  - unfold interval_int_range in H4, H5.
    destruct H4 as [_ Hr1]. destruct H5 as [_ Hr2].
    pose proof (Hr1 0 ltac:(lia)).
    pose proof (Hr2 1 ltac:(lia)).
    lia.
  - unfold inter_len, inter_start, inter_end. simpl.
    rewrite Z.max_l by lia. rewrite Z.min_r by lia. lia.
  - unfold inter_end. simpl. rewrite Z.min_r by lia. reflexivity.
  - unfold inter_start. simpl. rewrite Z.max_l by lia. reflexivity.
Qed.

Lemma proof_of_p127_intersection_entail_wit_1_3 : p127_intersection_entail_wit_1_3.
Proof.
  pre_process.
  entailer!.
  - unfold interval_int_range in H4, H5.
    destruct H4 as [_ Hr1]. destruct H5 as [_ Hr2].
    pose proof (Hr1 1 ltac:(lia)).
    pose proof (Hr2 0 ltac:(lia)).
    lia.
  - unfold interval_int_range in H4, H5.
    destruct H4 as [_ Hr1]. destruct H5 as [_ Hr2].
    pose proof (Hr1 1 ltac:(lia)).
    pose proof (Hr2 0 ltac:(lia)).
    lia.
  - unfold inter_len, inter_start, inter_end. simpl.
    rewrite Z.max_r by lia. rewrite Z.min_l by lia. lia.
  - unfold inter_end. simpl. rewrite Z.min_l by lia. reflexivity.
  - unfold inter_start. simpl. rewrite Z.max_r by lia. reflexivity.
Qed.

Lemma proof_of_p127_intersection_entail_wit_1_4 : p127_intersection_entail_wit_1_4.
Proof.
  pre_process.
  entailer!.
  - unfold interval_int_range in H4.
    destruct H4 as [_ Hr].
    pose proof (Hr 0 ltac:(lia)).
    pose proof (Hr 1 ltac:(lia)).
    lia.
  - unfold interval_int_range in H4.
    destruct H4 as [_ Hr].
    pose proof (Hr 0 ltac:(lia)).
    pose proof (Hr 1 ltac:(lia)).
    lia.
  - unfold inter_len, inter_start, inter_end. simpl.
    rewrite Z.max_l by lia. rewrite Z.min_l by lia. lia.
  - unfold inter_end. simpl. rewrite Z.min_l by lia. reflexivity.
  - unfold inter_start. simpl. rewrite Z.max_l by lia. reflexivity.
Qed.

Lemma proof_of_p127_intersection_entail_wit_2 : p127_intersection_entail_wit_2.
Proof.
  pre_process.
  entailer!.
  unfold prime_prefix.
  intros d Hd.
  lia.
Qed.

Lemma proof_of_p127_intersection_entail_wit_3 : p127_intersection_entail_wit_3.
Proof.
  pre_process.
  entailer!.
  unfold prime_prefix in *.
  intros d Hd.
  assert (d < i \/ d = i) by lia.
  destruct H18 as [Hlt | Heq].
  - apply H17; lia.
  - subst d. exact H.
Qed.

Lemma proof_of_p127_intersection_return_wit_1 : p127_intersection_return_wit_1.
Proof.
  pre_process.
  entailer!.
  unfold problem_127_spec, prime_len, prime_prefix.
    left.
    split.
    + reflexivity.
	    + split.
	      * unfold inter_len in H11. lia.
	      * split.
	        { rewrite <- H11. exact H12. }
	        intros d Hd.
	        destruct Hd as [Hd1 Hd2].
	        assert (d * d <= l) by (rewrite H11; exact Hd2).
	        assert (d < i) by nia.
	        rewrite <- H11.
	        apply H16; lia.
Qed.

Lemma proof_of_p127_intersection_return_wit_2 : p127_intersection_return_wit_2.
Proof.
  pre_process.
  entailer!.
  unfold problem_127_spec, prime_len.
    right.
	    split.
	    + reflexivity.
	    + right.
	      intro Hprime.
	      destruct Hprime as [_ Hprime].
	      assert (i * i <= inter_len i1 i2) by (rewrite <- H12; exact H0).
	      specialize (Hprime i (conj H15 H18)).
	      rewrite <- H12 in Hprime.
	      contradiction.
Qed.

Lemma proof_of_p127_intersection_return_wit_3 : p127_intersection_return_wit_3.
Proof.
  pre_process.
  entailer!.
  unfold problem_127_spec, prime_len.
    right.
    split.
    + reflexivity.
    + right.
      intro Hprime.
      destruct Hprime as [Hge _].
      lia.
Qed.
