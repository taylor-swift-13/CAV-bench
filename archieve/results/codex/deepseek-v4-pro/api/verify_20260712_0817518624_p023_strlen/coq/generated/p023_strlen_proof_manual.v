Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260712_0817518624_p023_strlen Require Import p023_strlen_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string.
Local Open Scope list.
Import naive_C_Rules.
Require Import p023_strlen.
From ListLib Require Import Length.
Local Open Scope sac.

Lemma Znth_app_cons_0_nonzero : forall (l : list Z) (i : Z),
  Znth i (l ++ 0 :: nil) 0 <> 0 -> i < Zlength l.
Proof.
  intros.
  destruct (Z_lt_le_dec i (Zlength l)); [lia|].
  rewrite app_Znth2 with (l' := 0 :: nil) (d := 0) in H by lia.
  unfold Znth in H. simpl in H.
  destruct (Z.to_nat (i - Zlength l)) eqn:E.
  - exfalso. apply H. reflexivity.
  - simpl in H. destruct n; simpl in H; exfalso; apply H; reflexivity.
Qed.

Lemma proof_of_p023_strlen_entail_wit_2 : p023_strlen_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  1: cancel.
  split_pures.
  1: (dump_pre_spatial; lia).
  1: (dump_pre_spatial;
      rewrite Zlength_correct in H3;
      apply Znth_app_cons_0_nonzero in H;
      rewrite Zlength_correct in H;
      lia).
  1: (dump_pre_spatial; auto).
  1: (dump_pre_spatial; auto).
  1: (dump_pre_spatial; auto).
Qed.

Lemma proof_of_p023_strlen_return_wit_1 : p023_strlen_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  1: cancel.
  split_pures.
  1: (dump_pre_spatial;
      rewrite Zlength_correct in H3;
      unfold problem_23_pre in H4;
      intros k Hk;
      apply H4;
      rewrite Zlength_correct;
      lia).
  1: (dump_pre_spatial;
      rewrite Zlength_correct in H3;
      unfold problem_23_pre in H4;
      destruct (Z_lt_le_dec i (Z.of_nat (length l)));
      [rewrite app_Znth1 with (l' := 0 :: nil) (d := 0) in H by (rewrite Zlength_correct; lia);
       assert (i < Zlength l) as Hi by (rewrite Zlength_correct; lia);
       specialize (H4 i);
       assert (0 <= i < Zlength l) as Hrange by (split; lia);
       apply H4 in Hrange;
       exfalso; apply Hrange; exact H
      | rewrite H3 in l0; apply Z.le_antisymm; [exact H1 | exact l0]]).
  1: (dump_pre_spatial;
      unfold problem_23_spec;
      lia).
  1: (dump_pre_spatial; auto).
Qed.
