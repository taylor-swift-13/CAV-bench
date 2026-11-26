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
From SimpleC.EE.CAV.verify_20260708_2253121019_p132_is_nested Require Import p132_is_nested_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p132_is_nested.
Local Open Scope sac.

(* Helper lemmas about subseq_step *)
Lemma subseq_step_0_91 : subseq_step 0 91 = 1.
Proof.
  unfold subseq_step.
  rewrite !Z.eqb_refl.
  reflexivity.
Qed.

Lemma subseq_step_0_not91 : forall c, c <> 91 -> subseq_step 0 c = 0.
Proof.
  intros c Hc.
  unfold subseq_step.
  rewrite Z.eqb_refl.
  destruct (Z.eqb_spec c 91) as [H|H]; [congruence | reflexivity].
Qed.

Lemma subseq_step_1_91 : subseq_step 1 91 = 2.
Proof.
  unfold subseq_step.
  rewrite Z.eqb_refl.
  destruct (Z.eqb_spec 1 0) as [H|H]; [lia | ].
  rewrite Z.eqb_refl.
  reflexivity.
Qed.

Lemma subseq_step_1_not91 : forall c, c <> 91 -> subseq_step 1 c = 1.
Proof.
  intros c Hc.
  unfold subseq_step.
  destruct (Z.eqb_spec 1 0) as [H|H]; [lia | ].
  destruct (Z.eqb_spec c 91) as [H'|H']; [congruence | reflexivity].
Qed.

Lemma subseq_step_2_93 : subseq_step 2 93 = 3.
Proof.
  unfold subseq_step.
  destruct (Z.eqb_spec 2 0) as [H|H]; [lia | ].
  destruct (Z.eqb_spec 2 1) as [H'|H']; [lia | ].
  rewrite Z.eqb_refl.
  reflexivity.
Qed.

Lemma subseq_step_2_not93 : forall c, c <> 93 -> subseq_step 2 c = 2.
Proof.
  intros c Hc.
  unfold subseq_step.
  destruct (Z.eqb_spec 2 0) as [H|H]; [lia | ].
  destruct (Z.eqb_spec 2 1) as [H'|H']; [lia | ].
  destruct (Z.eqb_spec c 93) as [H''|H'']; [congruence | reflexivity].
Qed.

Lemma subseq_step_3_93 : subseq_step 3 93 = 4.
Proof.
  unfold subseq_step.
  destruct (Z.eqb_spec 3 0) as [H|H]; [lia | ].
  destruct (Z.eqb_spec 3 1) as [H'|H']; [lia | ].
  destruct (Z.eqb_spec 3 2) as [H''|H'']; [lia | ].
  rewrite Z.eqb_refl.
  reflexivity.
Qed.

Lemma subseq_step_3_not93 : forall c, c <> 93 -> subseq_step 3 c = 3.
Proof.
  intros c Hc.
  unfold subseq_step.
  destruct (Z.eqb_spec 3 0) as [H|H]; [lia | ].
  destruct (Z.eqb_spec 3 1) as [H'|H']; [lia | ].
  destruct (Z.eqb_spec 3 2) as [H''|H'']; [lia | ].
  destruct (Z.eqb_spec c 93) as [H'''|H''']; [congruence | reflexivity].
Qed.

Lemma subseq_step_4 : forall c, subseq_step 4 c = 4.
Proof.
  intros c.
  unfold subseq_step.
  destruct (Z.eqb_spec 4 0) as [H|H]; [lia | ].
  destruct (Z.eqb_spec 4 1) as [H'|H']; [lia | ].
  destruct (Z.eqb_spec 4 2) as [H''|H'']; [lia | ].
  destruct (Z.eqb_spec 4 3) as [H'''|H''']; [lia | ].
  reflexivity.
Qed.

(* Lemma: subseq_state_list s (l1 ++ [x]) = subseq_step (subseq_state_list s l1) x *)
Lemma subseq_state_list_app : forall s (l : list Z) (x : Z),
  subseq_state_list s (l ++ (x :: nil)) = subseq_step (subseq_state_list s l) x.
Proof.
  intros s l x. generalize dependent s. generalize dependent x.
  induction l as [|a l' IHl]; intros s0 x0; simpl.
  - reflexivity.
  - apply IHl.
Qed.

(* Lemma: firstn (S n) l = firstn n l ++ [nth n l d] when n < length l *)
Lemma firstn_S_nth : forall (A : Type) (n : nat) (l : list A) (d : A),
  (n < length l)%nat ->
  firstn (S n) l = firstn n l ++ (nth n l d :: nil).
Proof.
  induction n; intros l d H; destruct l; simpl in *; try lia.
  - reflexivity.
  - f_equal. apply IHn; lia.
Qed.

(* Key lemma: subseq_state_prefix (i+1) l = subseq_step (subseq_state_prefix i l) (Znth i l 0) *)
Lemma subseq_state_prefix_succ : forall i l,
  0 <= i < Zlength l ->
  subseq_state_prefix (i + 1) l = subseq_step (subseq_state_prefix i l) (Znth i l 0).
Proof.
  intros i l Hi.
  unfold subseq_state_prefix.
  rewrite Zlength_correct in Hi.
  destruct Hi as [Hi_le Hi_lt].
  rewrite <- (Z2Nat.id i) in Hi_lt; [| lia].
  assert (Hlen: (Z.to_nat i < length l)%nat) by (apply (proj2 (Nat2Z.inj_lt _ _)); exact Hi_lt).
  assert (Z.to_nat (i + 1) = S (Z.to_nat i))%nat.
  { rewrite Z2Nat.inj_add; lia. }
  rewrite H.
  rewrite (firstn_S_nth Z (Z.to_nat i) l 0 Hlen).
  rewrite subseq_state_list_app.
  reflexivity.
Qed.

Lemma subseq_state_prefix_0 : forall l, subseq_state_prefix 0 l = 0.
Proof.
  intros l.
  unfold subseq_state_prefix.
  simpl. reflexivity.
Qed.

(* Lemma: Znth i (app l (cons 0 nil)) 0 = Znth i l 0 when 0 <= i < Zlength l *)
Lemma Znth_app_nil : forall i l,
  0 <= i < Zlength l ->
  Znth i (app l (cons 0 nil)) 0 = Znth i l 0.
Proof.
  intros i l Hi.
  unfold Znth.
  destruct Hi as [Hi_le Hi_lt].
  rewrite Zlength_correct in Hi_lt.
  assert (Hlen: (Z.to_nat i < length l)%nat).
  { apply Nat2Z.inj_lt. rewrite Z2Nat.id; [exact Hi_lt | lia]. }
  rewrite app_nth1; auto.
Qed.

(* Entailment witness 1: loop entry *)
Lemma proof_of_p132_is_nested_entail_wit_1 : p132_is_nested_entail_wit_1.
Proof.
  unfold p132_is_nested_entail_wit_1.
  pre_process.
  unfold subseq_state_prefix; simpl.
  subst.
  apply coq_prop_andp_right; [| lia].
  apply coq_prop_andp_right; [| lia].
  apply coq_prop_andp_right; [| lia].
  apply coq_prop_andp_right; [| lia].
  apply coq_prop_andp_right; [| reflexivity].
  cancel.
Qed.

(* Entailment witness 2_1: state=0, chr=91 -> state=1 *)
Lemma proof_of_p132_is_nested_entail_wit_2_1 : p132_is_nested_entail_wit_2_1.
Proof.
  unfold p132_is_nested_entail_wit_2_1.
  pre_process.
  apply split_pure_and_spatial_goals.
  entailer!.
  entailer!.
  rewrite subseq_state_prefix_succ; try lia.
  rewrite subseq_step_0_91.
  rewrite Znth_app_nil; try lia.
  reflexivity.
Qed.

(* Entailment witness 2_2: state=0, chr!=91 -> state stays 0 *)
Lemma proof_of_p132_is_nested_entail_wit_2_2 : p132_is_nested_entail_wit_2_2.
Proof.
  unfold p132_is_nested_entail_wit_2_2.
  pre_process.
  apply split_pure_and_spatial_goals.
  entailer!.
  entailer!.
  rewrite subseq_state_prefix_succ; try lia.
  rewrite Znth_app_nil; try lia.
  rewrite subseq_step_0_not91; auto.
  reflexivity.
Qed.

(* Entailment witness 2_3: state=1, chr=91 -> state=2 *)
Lemma proof_of_p132_is_nested_entail_wit_2_3 : p132_is_nested_entail_wit_2_3.
Proof.
  unfold p132_is_nested_entail_wit_2_3.
  pre_process.
  apply split_pure_and_spatial_goals.
  entailer!.
  entailer!.
  rewrite subseq_state_prefix_succ; try lia.
  rewrite subseq_step_1_91.
  rewrite Znth_app_nil; try lia.
  reflexivity.
Qed.

(* Entailment witness 2_4: state=1, chr!=91 -> state stays 1 *)
Lemma proof_of_p132_is_nested_entail_wit_2_4 : p132_is_nested_entail_wit_2_4.
Proof.
  unfold p132_is_nested_entail_wit_2_4.
  pre_process.
  apply split_pure_and_spatial_goals.
  entailer!.
  entailer!.
  rewrite subseq_state_prefix_succ; try lia.
  rewrite Znth_app_nil; try lia.
  rewrite subseq_step_1_not91; auto.
  reflexivity.
Qed.

(* Entailment witness 2_5: state=2, chr=93 -> state=3 *)
Lemma proof_of_p132_is_nested_entail_wit_2_5 : p132_is_nested_entail_wit_2_5.
Proof.
  unfold p132_is_nested_entail_wit_2_5.
  pre_process.
  apply split_pure_and_spatial_goals.
  entailer!.
  entailer!.
  rewrite subseq_state_prefix_succ; try lia.
  rewrite subseq_step_2_93.
  rewrite Znth_app_nil; try lia.
  reflexivity.
Qed.

(* Entailment witness 2_6: state=2, chr!=93 -> state stays 2 *)
Lemma proof_of_p132_is_nested_entail_wit_2_6 : p132_is_nested_entail_wit_2_6.
Proof.
  unfold p132_is_nested_entail_wit_2_6.
  pre_process.
  apply split_pure_and_spatial_goals.
  entailer!.
  entailer!.
  rewrite subseq_state_prefix_succ; try lia.
  rewrite Znth_app_nil; try lia.
  rewrite subseq_step_2_not93; auto.
  reflexivity.
Qed.

(* Entailment witness 2_7: state=3, chr=93 -> state=4 *)
Lemma proof_of_p132_is_nested_entail_wit_2_7 : p132_is_nested_entail_wit_2_7.
Proof.
  unfold p132_is_nested_entail_wit_2_7.
  pre_process.
  apply split_pure_and_spatial_goals.
  entailer!.
  entailer!.
  rewrite subseq_state_prefix_succ; try lia.
  rewrite subseq_step_3_93.
  rewrite Znth_app_nil; try lia.
  reflexivity.
Qed.

(* Entailment witness 2_8: state=3, chr!=93 -> state stays 3 *)
Lemma proof_of_p132_is_nested_entail_wit_2_8 : p132_is_nested_entail_wit_2_8.
Proof.
  unfold p132_is_nested_entail_wit_2_8.
  pre_process.
  apply split_pure_and_spatial_goals.
  entailer!.
  entailer!.
  rewrite subseq_state_prefix_succ; try lia.
  rewrite Znth_app_nil; try lia.
  rewrite subseq_step_3_not93; auto.
  reflexivity.
Qed.

(* Entailment witness 2_9: state=4 -> state stays 4 *)
Lemma proof_of_p132_is_nested_entail_wit_2_9 : p132_is_nested_entail_wit_2_9.
Proof.
  unfold p132_is_nested_entail_wit_2_9.
  pre_process.
  apply split_pure_and_spatial_goals.
  entailer!.
  entailer!.
  rewrite subseq_state_prefix_succ; try lia.
  rewrite subseq_step_4.
  rewrite Znth_app_nil; try lia.
  reflexivity.
Qed.

(* Return witness 1: state != 4, return 0 *)
Lemma proof_of_p132_is_nested_return_wit_1 : p132_is_nested_return_wit_1.
Proof.
  unfold p132_is_nested_return_wit_1.
  pre_process.
  apply split_pure_and_spatial_goals.
  entailer!.
  entailer!.
  unfold problem_132_spec.
  split; intros H.
  - unfold bool_of in H.
    destruct (Z.eqb_spec 0 1); try discriminate.
    rewrite H0 in H. discriminate.
  - exfalso.
    assert (subseq_state_list 0 l = 4) by
      (rewrite <- H0; symmetry; apply H1).
    congruence.
Qed.

(* Return witness 2: state = 4, return 1 *)
Lemma proof_of_p132_is_nested_return_wit_2 : p132_is_nested_return_wit_2.
Proof.
  unfold p132_is_nested_return_wit_2.
  pre_process.
  apply split_pure_and_spatial_goals.
  entailer!.
  entailer!.
  unfold problem_132_spec.
  unfold bool_of.
  rewrite Z.eqb_refl.
  split; intros H; try discriminate.
  rewrite H0 in H1. rewrite H1. reflexivity.
Qed.
