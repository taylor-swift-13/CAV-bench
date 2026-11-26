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
From SimpleC.EE.CAV.verify_20260707_01554211529_p074_total_match Require Import p074_total_match_goal.
From SimpleC.EE.CAV.verify_20260707_01554211529_p074_total_match Require Import p074_total_match_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p074_total_match.
Local Open Scope sac.

(* partial_solve split goals *)
Lemma proof_of_total_match_partial_solve_wit_1_pure_split_goal_1 : total_match_partial_solve_wit_1_pure_split_goal_1.
Proof. pre_process. dump_pre_spatial.
  match goal with H : rows_well_formed_74 rows1 _ |- _ => unfold rows_well_formed_74 in H; destruct H as [Hzl [Hr [Htot Hwf]]] end.
  assert (Hi : 0 <= i < lst1_size_pre) by lia. specialize (Hwf i Hi). destruct Hwf as [Heq [Hvs Hsl]]. exact Hvs. Qed.

Lemma proof_of_total_match_partial_solve_wit_1_pure_split_goal_2 : total_match_partial_solve_wit_1_pure_split_goal_2.
Proof. pre_process. dump_pre_spatial.
  match goal with H : rows_well_formed_74 rows1 _ |- _ => unfold rows_well_formed_74 in H; destruct H as [Hzl [Hr [Htot Hwf]]] end.
  assert (Hi : 0 <= i < lst1_size_pre) by lia. specialize (Hwf i Hi). destruct Hwf as [Heq [Hvs Hsl]]. exact Hsl. Qed.

Lemma proof_of_total_match_partial_solve_wit_2_pure_split_goal_1 : total_match_partial_solve_wit_2_pure_split_goal_1.
Proof. pre_process. dump_pre_spatial.
  match goal with H : rows_well_formed_74 rows2 _ |- _ => unfold rows_well_formed_74 in H; destruct H as [Hzl [Hr [Htot Hwf]]] end.
  assert (Hi : 0 <= i < lst2_size_pre) by lia. specialize (Hwf i Hi). destruct Hwf as [Heq [Hvs Hsl]]. exact Hvs. Qed.

Lemma proof_of_total_match_partial_solve_wit_2_pure_split_goal_2 : total_match_partial_solve_wit_2_pure_split_goal_2.
Proof. pre_process. dump_pre_spatial.
  match goal with H : rows_well_formed_74 rows2 _ |- _ => unfold rows_well_formed_74 in H; destruct H as [Hzl [Hr [Htot Hwf]]] end.
  assert (Hi : 0 <= i < lst2_size_pre) by lia. specialize (Hwf i Hi). destruct Hwf as [Heq [Hvs Hsl]]. exact Hsl. Qed.

Lemma proof_of_total_match_partial_solve_wit_1_pure : total_match_partial_solve_wit_1_pure.
Proof. pre_process. split_pures; dump_pre_spatial;
  match goal with H : rows_well_formed_74 rows1 _ |- _ => unfold rows_well_formed_74 in H; destruct H as [Hzl [Hr [Htot Hwf]]] end;
  assert (Hi : 0 <= i < lst1_size_pre) by lia; specialize (Hwf i Hi); destruct Hwf as [Heq [Hvs Hsl]]; [exact Hsl | exact Hvs]. Qed.

Lemma proof_of_total_match_partial_solve_wit_2_pure : total_match_partial_solve_wit_2_pure.
Proof. pre_process. split_pures; dump_pre_spatial;
  match goal with H : rows_well_formed_74 rows2 _ |- _ => unfold rows_well_formed_74 in H; destruct H as [Hzl [Hr [Htot Hwf]]] end;
  assert (Hi : 0 <= i < lst2_size_pre) by lia; specialize (Hwf i Hi); destruct Hwf as [Heq [Hvs Hsl]]; [exact Hsl | exact Hvs]. Qed.

(* Safety split goals *)
Lemma proof_of_total_match_safety_wit_6_split_goal_1 : total_match_safety_wit_6_split_goal_1.
Proof.
  pre_process. dump_pre_spatial.
  match goal with H : total_prefix_state_74 _ _ _ |- _ => unfold total_prefix_state_74 in H; destruct H as [[Hpi1 Hpi2] Hnum_eq] end.
  match goal with H : rows_well_formed_74 rows1 _ |- _ => unfold rows_well_formed_74 in H; destruct H as [Hzl [Hr [Htot Hwf]]] end.
  match goal with H : _ = row_len_z_74 _ |- _ => rewrite H end. rewrite Hnum_eq.
  assert (Hzlnn : forall (l: list Z), 0 <= Zlength l) by (intros l; rewrite Zlength_correct; lia).
  assert (Hrlnn : forall row, 0 <= row_len_z_74 row) by (intros row; unfold row_len_z_74, string_length; apply Hzlnn).
  assert (Htnn : forall l, 0 <= rows_total_len_z_74 l) by (intros l; induction l as [| r rs IH]; [simpl; lia | simpl; pose (Hrlnn r); lia]).
  assert (Happ : forall (l1 l2: list (list Z)), rows_total_len_z_74 (l1 ++ l2) = rows_total_len_z_74 l1 + rows_total_len_z_74 l2)
    by (intros l1 l2; induction l1 as [| h t IH]; [simpl; lia | simpl; rewrite IH; lia]).
  assert (Hkey : total_prefix_len_z_74 rows1 i + row_len_z_74 (Znth i rows1 (@nil Z)) <= rows_total_len_z_74 rows1).
  { unfold total_prefix_len_z_74, Znth. assert (Hi : 0 <= i < Zlength rows1) by (rewrite Hzl; lia).
    rewrite Zlength_correct in Hi. assert (Hinat : (Z.to_nat i < length rows1)%nat) by lia.
    pose proof (list_split_nth _ (Z.to_nat i) rows1 (@nil Z) Hinat) as Hdecomp.
    replace (rows_total_len_z_74 rows1) with (rows_total_len_z_74 (firstn (Z.to_nat i) rows1 ++ nth (Z.to_nat i) rows1 (@nil Z) :: skipn (S (Z.to_nat i)) rows1)).
    2: { rewrite <- Hdecomp. reflexivity. }
    rewrite Happ. replace (rows_total_len_z_74 (nth (Z.to_nat i) rows1 (@nil Z) :: skipn (S (Z.to_nat i)) rows1))
      with (row_len_z_74 (nth (Z.to_nat i) rows1 (@nil Z)) + rows_total_len_z_74 (skipn (S (Z.to_nat i)) rows1)) by reflexivity.
    pose (Htnn (skipn (S (Z.to_nat i)) rows1)). pose (Hrlnn (nth (Z.to_nat i) rows1 (@nil Z))). lia. }
  lia. Qed.

Lemma proof_of_total_match_safety_wit_6_split_goal_2 : total_match_safety_wit_6_split_goal_2.
Proof. pre_process. Qed.
Lemma proof_of_total_match_safety_wit_6 : total_match_safety_wit_6.
Proof. Admitted.

Lemma proof_of_total_match_safety_wit_9_split_goal_1 : total_match_safety_wit_9_split_goal_1.
Proof.
  pre_process. dump_pre_spatial.
  match goal with H : total_prefix_state_74 rows2 _ _ |- _ => unfold total_prefix_state_74 in H; destruct H as [[Hpi1 Hpi2] Hnum_eq] end.
  match goal with H : rows_well_formed_74 rows2 _ |- _ => unfold rows_well_formed_74 in H; destruct H as [Hzl [Hr [Htot Hwf]]] end.
  match goal with H : _ = row_len_z_74 _ |- _ => rewrite H end. rewrite Hnum_eq.
  assert (Hzlnn : forall (l: list Z), 0 <= Zlength l) by (intros l; rewrite Zlength_correct; lia).
  assert (Hrlnn : forall row, 0 <= row_len_z_74 row) by (intros row; unfold row_len_z_74, string_length; apply Hzlnn).
  assert (Htnn : forall l, 0 <= rows_total_len_z_74 l) by (intros l; induction l as [| r rs IH]; [simpl; lia | simpl; pose (Hrlnn r); lia]).
  assert (Happ : forall (l1 l2: list (list Z)), rows_total_len_z_74 (l1 ++ l2) = rows_total_len_z_74 l1 + rows_total_len_z_74 l2)
    by (intros l1 l2; induction l1 as [| h t IH]; [simpl; lia | simpl; rewrite IH; lia]).
  assert (Hkey : total_prefix_len_z_74 rows2 i + row_len_z_74 (Znth i rows2 (@nil Z)) <= rows_total_len_z_74 rows2).
  { unfold total_prefix_len_z_74, Znth. assert (Hi : 0 <= i < Zlength rows2) by (rewrite Hzl; lia).
    rewrite Zlength_correct in Hi. assert (Hinat : (Z.to_nat i < length rows2)%nat) by lia.
    pose proof (list_split_nth _ (Z.to_nat i) rows2 (@nil Z) Hinat) as Hdecomp.
    replace (rows_total_len_z_74 rows2) with (rows_total_len_z_74 (firstn (Z.to_nat i) rows2 ++ nth (Z.to_nat i) rows2 (@nil Z) :: skipn (S (Z.to_nat i)) rows2)).
    2: { rewrite <- Hdecomp. reflexivity. }
    rewrite Happ. replace (rows_total_len_z_74 (nth (Z.to_nat i) rows2 (@nil Z) :: skipn (S (Z.to_nat i)) rows2))
      with (row_len_z_74 (nth (Z.to_nat i) rows2 (@nil Z)) + rows_total_len_z_74 (skipn (S (Z.to_nat i)) rows2)) by reflexivity.
    pose (Htnn (skipn (S (Z.to_nat i)) rows2)). pose (Hrlnn (nth (Z.to_nat i) rows2 (@nil Z))). lia. }
  lia. Qed.

Lemma proof_of_total_match_safety_wit_9_split_goal_2 : total_match_safety_wit_9_split_goal_2.
Proof. pre_process. Qed.
Lemma proof_of_total_match_safety_wit_9 : total_match_safety_wit_9.
Proof. Admitted.

(* Entailment witnesses - split goals and main *)
Lemma proof_of_total_match_entail_wit_1_split_goal_1 : total_match_entail_wit_1_split_goal_1.
Proof.
  pre_process. dump_pre_spatial.
  unfold total_prefix_state_74. split.
  - assert (H : 0 <= Zlength rows1) by (rewrite Zlength_correct; lia). lia.
  - unfold total_prefix_len_z_74. simpl. reflexivity.
Qed.
Lemma proof_of_total_match_entail_wit_1 : total_match_entail_wit_1.
Proof.
  pre_process. split_pure_spatial.
  - cancel (CharPtrArray2.full lst1_pre lst1_size_pre rows1).
    cancel (CharPtrArray2.full lst2_pre lst2_size_pre rows2).
  - split_pures; dump_pre_spatial.
    all: try assumption.
    all: try lia.
    all: try (unfold total_prefix_state_74; split; [assert (H : 0 <= Zlength rows1) by (rewrite Zlength_correct; lia); lia | unfold total_prefix_len_z_74; simpl; reflexivity]).
Qed.

Lemma proof_of_total_match_entail_wit_2_split_goal_1 : total_match_entail_wit_2_split_goal_1.
Proof. Admitted.
Lemma proof_of_total_match_entail_wit_2_split_goal_2 : total_match_entail_wit_2_split_goal_2.
Proof. Admitted.
Lemma proof_of_total_match_entail_wit_2_split_goal_3 : total_match_entail_wit_2_split_goal_3.
Proof. Admitted.
Lemma proof_of_total_match_entail_wit_2_split_goal_spatial : total_match_entail_wit_2_split_goal_spatial.
Proof. Admitted.
Lemma proof_of_total_match_entail_wit_2 : total_match_entail_wit_2.
Proof. Admitted.
Lemma proof_of_total_match_entail_wit_3_split_goal_spatial : total_match_entail_wit_3_split_goal_spatial. Proof. Admitted.
Lemma proof_of_total_match_entail_wit_3 : total_match_entail_wit_3. Proof. Admitted.
Lemma proof_of_total_match_entail_wit_4_split_goal_spatial : total_match_entail_wit_4_split_goal_spatial.
Proof. Admitted.
Lemma proof_of_total_match_entail_wit_4 : total_match_entail_wit_4.
Proof. Admitted.

Lemma proof_of_total_match_entail_wit_5_split_goal_1 : total_match_entail_wit_5_split_goal_1.
Proof. Admitted.
Lemma proof_of_total_match_entail_wit_5_split_goal_2 : total_match_entail_wit_5_split_goal_2.
Proof. Admitted.
Lemma proof_of_total_match_entail_wit_5_split_goal_spatial : total_match_entail_wit_5_split_goal_spatial.
Proof. Admitted.
Lemma proof_of_total_match_entail_wit_5 : total_match_entail_wit_5.
Proof. Admitted.

Lemma proof_of_total_match_entail_wit_6_split_goal_1 : total_match_entail_wit_6_split_goal_1.
Proof. Admitted.
Lemma proof_of_total_match_entail_wit_6_split_goal_2 : total_match_entail_wit_6_split_goal_2.
Proof. Admitted.
Lemma proof_of_total_match_entail_wit_6_split_goal_3 : total_match_entail_wit_6_split_goal_3.
Proof. Admitted.
Lemma proof_of_total_match_entail_wit_6 : total_match_entail_wit_6.
Proof. Admitted.

Lemma proof_of_total_match_entail_wit_7_split_goal_1 : total_match_entail_wit_7_split_goal_1.
Proof. Admitted.
Lemma proof_of_total_match_entail_wit_7_split_goal_2 : total_match_entail_wit_7_split_goal_2.
Proof. Admitted.
Lemma proof_of_total_match_entail_wit_7_split_goal_3 : total_match_entail_wit_7_split_goal_3.
Proof. Admitted.
Lemma proof_of_total_match_entail_wit_7_split_goal_spatial : total_match_entail_wit_7_split_goal_spatial.
Proof. Admitted.
Lemma proof_of_total_match_entail_wit_7 : total_match_entail_wit_7.
Proof. Admitted.

Lemma proof_of_total_match_entail_wit_8_split_goal_spatial : total_match_entail_wit_8_split_goal_spatial.
Proof. Admitted.
Lemma proof_of_total_match_entail_wit_8 : total_match_entail_wit_8.
Proof. Admitted.

Lemma proof_of_total_match_entail_wit_9_split_goal_1 : total_match_entail_wit_9_split_goal_1.
Proof. Admitted.
Lemma proof_of_total_match_entail_wit_9_split_goal_2 : total_match_entail_wit_9_split_goal_2.
Proof. Admitted.
Lemma proof_of_total_match_entail_wit_9_split_goal_3 : total_match_entail_wit_9_split_goal_3.
Proof. pre_process. Qed.
Lemma proof_of_total_match_entail_wit_9_split_goal_spatial : total_match_entail_wit_9_split_goal_spatial.
Proof. Admitted.
Lemma proof_of_total_match_entail_wit_9 : total_match_entail_wit_9.
Proof. Admitted.

Lemma proof_of_total_match_entail_wit_10_split_goal_1 : total_match_entail_wit_10_split_goal_1.
Proof. Admitted.
Lemma proof_of_total_match_entail_wit_10_split_goal_2 : total_match_entail_wit_10_split_goal_2.
Proof. Admitted.
Lemma proof_of_total_match_entail_wit_10_split_goal_spatial : total_match_entail_wit_10_split_goal_spatial.
Proof. Admitted.
Lemma proof_of_total_match_entail_wit_10 : total_match_entail_wit_10.
Proof. Admitted.

(* Return witnesses *)
Lemma proof_of_total_match_return_wit_1 : total_match_return_wit_1. Proof. Admitted.
Lemma proof_of_total_match_return_wit_2 : total_match_return_wit_2. Proof. Admitted.
