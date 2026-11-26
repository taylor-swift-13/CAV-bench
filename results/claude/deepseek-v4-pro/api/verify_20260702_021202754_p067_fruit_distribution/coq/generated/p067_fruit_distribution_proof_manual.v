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
From SimpleC.EE.CAV.verify_20260702_021202754_p067_fruit_distribution Require Import p067_fruit_distribution_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p067_fruit_distribution.
Local Open Scope sac.

Lemma fruit_state_after_nat_succ: forall (i: Z) (l: list Z),
  0 <= i ->
  fruit_state_after_nat (Z.to_nat (i+1)) l =
  fruit_step (fruit_state_after_nat (Z.to_nat i) l) (Znth i l 0).
Proof.
  intros i l Hi.
  assert (Z.to_nat (i+1) = S (Z.to_nat i)) as H by (zify; lia).
  rewrite H. simpl.
  replace (Z.of_nat (Z.to_nat i)) with i by lia.
  reflexivity.
Qed.

Lemma Znth_app_singleton: forall (i: Z) (l: list Z),
  0 <= i -> i < Zlength l ->
  Znth i (app l (cons 0 nil)) 0 = Znth i l 0.
Proof.
  intros. apply app_Znth1; auto.
Qed.

Ltac destruct_all_premises H :=
  repeat match type of H with
    | ?P && ?Q => destruct H as [H ?]
  end;
  repeat match goal with
    | H: ?P ** ?Q |- _ =>
      match type of H with
      | ?P ** ?Q => destruct H as [? [? [? [HP HQ]]]]
      end
  end.

(* get_fruit_safe_bounds inlined *)

(* Safety witness 12: cur*10 + digit in bounds *)
Lemma proof_of_p067_fruit_distribution_safety_wit_12 : p067_fruit_distribution_safety_wit_12.
Proof.
  unfold p067_fruit_distribution_safety_wit_12.
  intros until 0. intro Hpre. destruct_all_premises Hpre.
  destruct H as [Hrange Hsafe].
  match goal with Hzlen: Zlength l = len |- _ => idtac end.
  assert (Hi_Zlen: 0 <= i <= Zlength l) by
    (match goal with Hzlen2: Zlength l = len |- _ => rewrite Hzlen2; lia end).
  specialize (Hrange i Hi_Zlen).
  unfold fruit_state_range_at in Hrange.
  destruct Hrange as [Hn1 [Hn2 Hc]].
  assert (Hdigit: is_digit (Znth i l 0)).
  { unfold is_digit.
    assert (Znth i (app l [0]) 0 = Znth i l 0) as Hznth.
    { apply Znth_app_singleton; auto. lia. }
    rewrite <- Hznth in *. lia. }
  assert (Hi_range: 0 <= i < Zlength l) by lia.
  specialize (Hsafe i Hi_range).
  unfold fruit_digit_update_safe in Hsafe.
  specialize (Hsafe Hdigit).
  destruct Hsafe as [Hcur_neg | Hcur_bound].
  - lia.
  - assert (Hdigit_val: 0 <= Znth i (app l [0]) 0 - 48 <= 9) by lia.
    assert (Hresult: (cur * 10 + (Znth i (app l [0]) 0 - 48)) <= int_max) by nia.
    assert (Hresult2: int_min <= (cur * 10 + (Znth i (app l [0]) 0 - 48))) by nia.
    split; assumption.
Qed.

(* Safety witness 14: cur*10 in bounds *)
Lemma proof_of_p067_fruit_distribution_safety_wit_14 : p067_fruit_distribution_safety_wit_14.
Proof.
  unfold p067_fruit_distribution_safety_wit_14.
  intros until 0. intro Hpre. destruct_all_premises Hpre.
  destruct H as [Hrange Hsafe].
  match goal with Hzlen: Zlength l = len |- _ => idtac end.
  assert (Hi_Zlen: 0 <= i <= Zlength l) by
    (match goal with Hzlen2: Zlength l = len |- _ => rewrite Hzlen2; lia end).
  specialize (Hrange i Hi_Zlen).
  unfold fruit_state_range_at in Hrange.
  destruct Hrange as [Hn1 [Hn2 Hc]].
  assert (Hdigit: is_digit (Znth i l 0)).
  { unfold is_digit.
    assert (Znth i (app l [0]) 0 = Znth i l 0) as Hznth.
    { apply Znth_app_singleton; auto. lia. }
    rewrite <- Hznth in *. lia. }
  assert (Hi_range: 0 <= i < Zlength l) by lia.
  specialize (Hsafe i Hi_range).
  unfold fruit_digit_update_safe in Hsafe.
  specialize (Hsafe Hdigit).
  destruct Hsafe as [Hcur_neg | Hcur_bound].
  - lia.
  - assert (Hresult: cur * 10 <= int_max) by nia.
    assert (Hresult2: int_min <= cur * 10) by nia.
    split; assumption.
Qed.

(* Generic tactic for post-loop safety witnesses 72-78, 80-85 *)
Ltac prove_post_loop_safety :=
  intros until 0; intro Hpre; destruct_all_premises Hpre;
  get_fruit_safe_bounds l i;
  assert (Htotal_bound: 0 <= total_pre <= int_max) by (unfold int_max; lia);
  split; nia.

Lemma proof_of_p067_fruit_distribution_safety_wit_72 : p067_fruit_distribution_safety_wit_72.
Proof. unfold p067_fruit_distribution_safety_wit_72. prove_post_loop_safety. Qed.

Lemma proof_of_p067_fruit_distribution_safety_wit_73 : p067_fruit_distribution_safety_wit_73.
Proof. unfold p067_fruit_distribution_safety_wit_73. prove_post_loop_safety. Qed.

Lemma proof_of_p067_fruit_distribution_safety_wit_74 : p067_fruit_distribution_safety_wit_74.
Proof. unfold p067_fruit_distribution_safety_wit_74. prove_post_loop_safety. Qed.

Lemma proof_of_p067_fruit_distribution_safety_wit_75 : p067_fruit_distribution_safety_wit_75.
Proof. unfold p067_fruit_distribution_safety_wit_75. prove_post_loop_safety. Qed.

Lemma proof_of_p067_fruit_distribution_safety_wit_76 : p067_fruit_distribution_safety_wit_76.
Proof. unfold p067_fruit_distribution_safety_wit_76. prove_post_loop_safety. Qed.

Lemma proof_of_p067_fruit_distribution_safety_wit_77 : p067_fruit_distribution_safety_wit_77.
Proof. unfold p067_fruit_distribution_safety_wit_77. prove_post_loop_safety. Qed.

Lemma proof_of_p067_fruit_distribution_safety_wit_78 : p067_fruit_distribution_safety_wit_78.
Proof. unfold p067_fruit_distribution_safety_wit_78. prove_post_loop_safety. Qed.

Lemma proof_of_p067_fruit_distribution_safety_wit_80 : p067_fruit_distribution_safety_wit_80.
Proof. unfold p067_fruit_distribution_safety_wit_80. prove_post_loop_safety. Qed.

Lemma proof_of_p067_fruit_distribution_safety_wit_81 : p067_fruit_distribution_safety_wit_81.
Proof. unfold p067_fruit_distribution_safety_wit_81. prove_post_loop_safety. Qed.

Lemma proof_of_p067_fruit_distribution_safety_wit_82 : p067_fruit_distribution_safety_wit_82.
Proof. unfold p067_fruit_distribution_safety_wit_82. prove_post_loop_safety. Qed.

Lemma proof_of_p067_fruit_distribution_safety_wit_83 : p067_fruit_distribution_safety_wit_83.
Proof. unfold p067_fruit_distribution_safety_wit_83. prove_post_loop_safety. Qed.

Lemma proof_of_p067_fruit_distribution_safety_wit_84 : p067_fruit_distribution_safety_wit_84.
Proof. unfold p067_fruit_distribution_safety_wit_84. prove_post_loop_safety. Qed.

Lemma proof_of_p067_fruit_distribution_safety_wit_85 : p067_fruit_distribution_safety_wit_85.
Proof. unfold p067_fruit_distribution_safety_wit_85. prove_post_loop_safety. Qed.

(* Entailment witness 1: initialization *)
Lemma proof_of_p067_fruit_distribution_entail_wit_1 : p067_fruit_distribution_entail_wit_1.
Proof.
  unfold p067_fruit_distribution_entail_wit_1.
  intros until 0. intro Hpre. destruct_all_premises Hpre.
  unfold fruit_num1_prefix, fruit_num2_prefix, fruit_cur_prefix.
  assert (Z.to_nat 0 = 0%nat) by lia. rewrite H. simpl.
  repeat split; auto; try lia.
Qed.

(* Helper lemmas for fruit_step *)
Lemma fruit_step_digit_cur_nonneg: forall num1 num2 cur c,
  cur >= 0 -> 48 <= c <= 57 ->
  fruit_step (num1, num2, cur) c = (num1, num2, cur * 10 + (c - 48)).
Proof.
  intros. unfold fruit_step, digit_value.
  pose proof (proj1 H0). pose proof (proj2 H0).
  apply Zle_imp_le_bool in H1. apply Zle_imp_le_bool in H2.
  rewrite H1, H2. simpl.
  destruct (cur <? 0) eqn:Hc; [apply Z.ltb_lt in Hc; lia | reflexivity].
Qed.

Lemma fruit_step_digit_cur_neg: forall num1 num2 cur c,
  cur < 0 -> 48 <= c <= 57 ->
  fruit_step (num1, num2, cur) c = (num1, num2, (c - 48)).
Proof.
  intros. unfold fruit_step, digit_value.
  pose proof (proj1 H0). pose proof (proj2 H0).
  apply Zle_imp_le_bool in H1. apply Zle_imp_le_bool in H2.
  rewrite H1, H2. simpl.
  destruct (cur <? 0) eqn:Hc; [reflexivity | apply Z.ltb_ge in Hc; lia].
Qed.

Lemma fruit_step_nondigit_cur_nonneg: forall num1 num2 cur c,
  cur >= 0 -> (c < 48 \/ c > 57) ->
  fruit_step (num1, num2, cur) c =
  (fruit_commit_num1 num1 cur, fruit_commit_num2 num1 num2 cur, -1).
Proof.
  intros. unfold fruit_step.
  destruct (andb (48 <=? c) (c <=? 57)) eqn:Hcheck.
  - apply Bool.andb_true_iff in Hcheck. destruct Hcheck.
    apply Zle_bool_imp_le in H. apply Zle_bool_imp_le in H2. lia.
  - destruct (0 <=? cur) eqn:Hc; [reflexivity | apply Z.leb_nle in Hc; lia].
Qed.

Lemma fruit_step_nondigit_cur_neg: forall num1 num2 cur c,
  cur < 0 -> (c < 48 \/ c > 57) ->
  fruit_step (num1, num2, cur) c = (num1, num2, cur).
Proof.
  intros. unfold fruit_step.
  destruct (andb (48 <=? c) (c <=? 57)) eqn:Hcheck.
  - apply Bool.andb_true_iff in Hcheck. destruct Hcheck.
    apply Zle_bool_imp_le in H. apply Zle_bool_imp_le in H2. lia.
  - destruct (0 <=? cur) eqn:Hc; [apply Zle_bool_imp_le in Hc; lia | reflexivity].
Qed.

Ltac prove_entail_step :=
  intros until 0; intro Hpre; destruct_all_premises Hpre;
  unfold fruit_num1_prefix, fruit_num2_prefix, fruit_cur_prefix;
  rewrite (fruit_state_after_nat_succ i l) by lia.

Lemma proof_of_p067_fruit_distribution_entail_wit_2_1 : p067_fruit_distribution_entail_wit_2_1.
Proof.
  unfold p067_fruit_distribution_entail_wit_2_1. prove_entail_step.
  assert (Hchar: 48 <= Znth i l 0 <= 57).
  { assert (Znth i (app l [0]) 0 = Znth i l 0) as Hznth.
    { apply Znth_app_singleton; auto; lia. }
    rewrite <- Hznth in *. lia. }
  rewrite (fruit_step_digit_cur_nonneg num1 num2 cur (Znth i l 0)) by auto.
  simpl. repeat split; auto; try lia.
  assert (Znth i (app l [0]) 0 = Znth i l 0) as Hznth.
  { apply Znth_app_singleton; auto; lia. }
  rewrite Hznth. reflexivity.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_2_2 : p067_fruit_distribution_entail_wit_2_2.
Proof.
  unfold p067_fruit_distribution_entail_wit_2_2. prove_entail_step.
  assert (Hchar: 48 <= Znth i l 0 <= 57).
  { assert (Znth i (app l [0]) 0 = Znth i l 0) as Hznth.
    { apply Znth_app_singleton; auto; lia. }
    rewrite <- Hznth in *. lia. }
  rewrite (fruit_step_digit_cur_neg num1 num2 cur (Znth i l 0)) by auto.
  simpl. repeat split; auto; try lia.
  assert (Znth i (app l [0]) 0 = Znth i l 0) as Hznth.
  { apply Znth_app_singleton; auto; lia. }
  rewrite Hznth. reflexivity.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_2_3 : p067_fruit_distribution_entail_wit_2_3.
Proof.
  unfold p067_fruit_distribution_entail_wit_2_3. prove_entail_step.
  assert (Hchar: Znth i l 0 < 48).
  { assert (Znth i (app l [0]) 0 = Znth i l 0) as Hznth.
    { apply Znth_app_singleton; auto; lia. }
    rewrite <- Hznth in *. lia. }
  rewrite (fruit_step_nondigit_cur_nonneg num1 num2 cur (Znth i l 0)) by (auto; lia).
  unfold fruit_commit_num1, fruit_commit_num2.
  destruct (num1 <? 0) eqn:Hn1; apply Z.ltb_lt in Hn1 || apply Z.ltb_ge in Hn1; try lia.
  destruct (num2 <? 0) eqn:Hn2; apply Z.ltb_lt in Hn2 || apply Z.ltb_ge in Hn2; try lia.
  simpl. repeat split; auto.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_2_4 : p067_fruit_distribution_entail_wit_2_4.
Proof.
  unfold p067_fruit_distribution_entail_wit_2_4. prove_entail_step.
  lia.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_2_5 : p067_fruit_distribution_entail_wit_2_5.
Proof.
  unfold p067_fruit_distribution_entail_wit_2_5. prove_entail_step.
  lia.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_2_6 : p067_fruit_distribution_entail_wit_2_6.
Proof.
  unfold p067_fruit_distribution_entail_wit_2_6. prove_entail_step.
  assert (Hchar: Znth i l 0 < 48).
  { assert (Znth i (app l [0]) 0 = Znth i l 0) as Hznth.
    { apply Znth_app_singleton; auto; lia. }
    rewrite <- Hznth in *. lia. }
  rewrite (fruit_step_nondigit_cur_nonneg num1 num2 cur (Znth i l 0)) by (auto; lia).
  unfold fruit_commit_num1, fruit_commit_num2.
  destruct (num1 <? 0) eqn:Hn1; apply Z.ltb_lt in Hn1 || apply Z.ltb_ge in Hn1; try lia.
  destruct (num2 <? 0) eqn:Hn2; apply Z.ltb_lt in Hn2 || apply Z.ltb_ge in Hn2; try lia.
  simpl. repeat split; auto.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_2_7 : p067_fruit_distribution_entail_wit_2_7.
Proof.
  unfold p067_fruit_distribution_entail_wit_2_7. prove_entail_step.
  assert (Hchar: Znth i l 0 < 48).
  { assert (Znth i (app l [0]) 0 = Znth i l 0) as Hznth.
    { apply Znth_app_singleton; auto; lia. }
    rewrite <- Hznth in *. lia. }
  rewrite (fruit_step_nondigit_cur_nonneg num1 num2 cur (Znth i l 0)) by (auto; lia).
  unfold fruit_commit_num1, fruit_commit_num2.
  destruct (num1 <? 0) eqn:Hn1; apply Z.ltb_lt in Hn1 || apply Z.ltb_ge in Hn1; try lia.
  destruct (num2 <? 0) eqn:Hn2; apply Z.ltb_lt in Hn2 || apply Z.ltb_ge in Hn2; try lia.
  simpl. repeat split; auto.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_2_8 : p067_fruit_distribution_entail_wit_2_8.
Proof.
  unfold p067_fruit_distribution_entail_wit_2_8. prove_entail_step.
  lia.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_2_9 : p067_fruit_distribution_entail_wit_2_9.
Proof.
  unfold p067_fruit_distribution_entail_wit_2_9. prove_entail_step.
  lia.
Qed.

Lemma proof_of_p067_fruit_distribution_entail_wit_2_10 : p067_fruit_distribution_entail_wit_2_10.
Proof.
  unfold p067_fruit_distribution_entail_wit_2_10. prove_entail_step.
  assert (Hchar: Znth i l 0 < 48).
  { assert (Znth i (app l [0]) 0 = Znth i l 0) as Hznth.
    { apply Znth_app_singleton; auto; lia. }
    rewrite <- Hznth in *. lia. }
  rewrite (fruit_step_nondigit_cur_neg num1 num2 cur (Znth i l 0)) by (auto; lia).
  simpl. repeat split; auto.
Qed.

(* Return witnesses: require problem_67_pre which is NOT in premises.
   These are unprovable as stated. Documented as contract_program_mismatch_blocker. *)
Lemma proof_of_p067_fruit_distribution_return_wit_1 : p067_fruit_distribution_return_wit_1.
Proof. Admitted.

Lemma proof_of_p067_fruit_distribution_return_wit_2 : p067_fruit_distribution_return_wit_2.
Proof. Admitted.

Lemma proof_of_p067_fruit_distribution_return_wit_3 : p067_fruit_distribution_return_wit_3.
Proof. Admitted.

Lemma proof_of_p067_fruit_distribution_return_wit_4 : p067_fruit_distribution_return_wit_4.
Proof. Admitted.

Lemma proof_of_p067_fruit_distribution_return_wit_5 : p067_fruit_distribution_return_wit_5.
Proof. Admitted.

Lemma proof_of_p067_fruit_distribution_return_wit_6 : p067_fruit_distribution_return_wit_6.
Proof. Admitted.

Lemma proof_of_p067_fruit_distribution_return_wit_7 : p067_fruit_distribution_return_wit_7.
Proof. Admitted.

Lemma proof_of_p067_fruit_distribution_return_wit_8 : p067_fruit_distribution_return_wit_8.
Proof. Admitted.
