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
From SimpleC.EE.CAV.verify_20260724_0017031817_p107_even_odd_palindrome Require Import p107_even_odd_palindrome_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p107_even_odd_palindrome.
Local Open Scope sac.

(* Helper lemmas proved outside sac scope *)

Lemma pal_rev_safety_3 : forall x0 t r,
  pal_reverse_loop_state x0 t r ->
  r * 10 + t mod 10 <= 2147483647.
Proof.
  intros x0 t r H.
  unfold pal_reverse_loop_state in H.
  destruct H as [Hx [fuel [Ht [Hfuel_case [Htbound Hrev]]]]].
  destruct Hfuel_case as [[Hf Hr]|[[Hf Hr]|[[Hf Hr]|[[Hf Hr]|[Hf Hr]]]]].
  - rewrite Hr.
    assert (Hmod : t mod 10 < 10). { pose proof (Z.mod_pos_bound t 10 ltac:(lia)); lia. }
    lia.
  - assert (Hmod : t mod 10 < 10). { pose proof (Z.mod_pos_bound t 10 ltac:(lia)); lia. }
    assert (r <= 9). { lia. }
    lia.
  - assert (Hmod : t mod 10 < 10). { pose proof (Z.mod_pos_bound t 10 ltac:(lia)); lia. }
    assert (r <= 99). { lia. }
    lia.
  - assert (Hmod : t mod 10 < 10). { pose proof (Z.mod_pos_bound t 10 ltac:(lia)); lia. }
    assert (r <= 999). { lia. }
    lia.
  - assert (Hmod : t mod 10 < 10). { pose proof (Z.mod_pos_bound t 10 ltac:(lia)); lia. }
    assert (r <= 9999). { lia. }
    lia.
Qed.

Lemma pal_rev_safety_3_lower : forall x0 t r,
  pal_reverse_loop_state x0 t r ->
  -2147483648 <= r * 10 + t mod 10.
Proof.
  intros x0 t r H.
  unfold pal_reverse_loop_state in H.
  destruct H as [Hx [fuel [Ht [Hfuel_case [Htbound Hrev]]]]].
  destruct Hfuel_case as [[Hf Hr]|[[Hf Hr]|[[Hf Hr]|[[Hf Hr]|[Hf Hr]]]]].
  - rewrite Hr.
    assert (t mod 10 >= 0). { pose proof (Z.mod_pos_bound t 10 ltac:(lia)); lia. }
    lia.
  - assert (r >= 0). { lia. }
    assert (t mod 10 >= 0). { pose proof (Z.mod_pos_bound t 10 ltac:(lia)); lia. }
    assert (r * 10 + t mod 10 >= 0). { lia. }
    lia.
  - assert (r >= 0). { lia. }
    assert (t mod 10 >= 0). { pose proof (Z.mod_pos_bound t 10 ltac:(lia)); lia. }
    assert (r * 10 + t mod 10 >= 0). { lia. }
    lia.
  - assert (r >= 0). { lia. }
    assert (t mod 10 >= 0). { pose proof (Z.mod_pos_bound t 10 ltac:(lia)); lia. }
    assert (r * 10 + t mod 10 >= 0). { lia. }
    lia.
  - assert (r >= 0). { lia. }
    assert (t mod 10 >= 0). { pose proof (Z.mod_pos_bound t 10 ltac:(lia)); lia. }
    assert (r * 10 + t mod 10 >= 0). { lia. }
    lia.
Qed.

Lemma pal_rev_safety_5 : forall x0 t r,
  pal_reverse_loop_state x0 t r ->
  r * 10 <= 2147483647.
Proof.
  intros x0 t r H.
  unfold pal_reverse_loop_state in H.
  destruct H as [Hx [fuel [Ht [Hfuel_case [Htbound Hrev]]]]].
  destruct Hfuel_case as [[Hf Hr]|[[Hf Hr]|[[Hf Hr]|[[Hf Hr]|[Hf Hr]]]]].
  - rewrite Hr. lia.
  - assert (r <= 9). { lia. } lia.
  - assert (r <= 99). { lia. } lia.
  - assert (r <= 999). { lia. } lia.
  - assert (r <= 9999). { lia. } lia.
Qed.

Lemma pal_rev_safety_5_lower : forall x0 t r,
  pal_reverse_loop_state x0 t r ->
  -2147483648 <= r * 10.
Proof.
  intros x0 t r H.
  unfold pal_reverse_loop_state in H.
  destruct H as [Hx [fuel [Ht [Hfuel_case [Htbound Hrev]]]]].
  destruct Hfuel_case as [[Hf Hr]|[[Hf Hr]|[[Hf Hr]|[[Hf Hr]|[Hf Hr]]]]].
  - rewrite Hr. lia.
  - assert (r >= 0). { lia. } lia.
  - assert (r >= 0). { lia. } lia.
  - assert (r >= 0). { lia. } lia.
  - assert (r >= 0). { lia. } lia.
Qed.

Lemma pal_rev_entail_init : forall x0,
  1 <= x0 <= 1000 -> pal_reverse_loop_state x0 x0 0.
Proof.
  intros x0 Hx.
  unfold pal_reverse_loop_state.
  split. { exact Hx. }
  exists 4%nat.
  split. { lia. }
  split.
  { left. split; reflexivity. }
  split.
  { simpl. assert (1000 < 10^4). { compute; reflexivity. } lia. }
  { reflexivity. }
Qed.

Lemma reverse_digits_loop_unfold : forall fuel t r,
  reverse_digits_loop fuel t r =
  match fuel with
  | O => r
  | S fuel' => if t >? 0 then reverse_digits_loop fuel' (t / 10) (r * 10 + t mod 10) else r
  end.
Proof. destruct fuel; reflexivity. Qed.

Lemma pal_rev_entail_step : forall x0 t r,
  t > 0 -> pal_reverse_loop_state x0 t r ->
  pal_reverse_loop_state x0 (t / 10) (r * 10 + t mod 10).
Proof.
  intros x0 t r Htgt Hstate.
  unfold pal_reverse_loop_state in *.
  destruct Hstate as [Hx [fuel [Htbound [Hfuel_case [Htpow Hrev]]]]].
  split. { exact Hx. }
  destruct Hfuel_case as [[Hf Hr]|[[Hf Hr]|[[Hf Hr]|[[Hf Hr]|[Hf Hr]]]]].
  - (* fuel = 4, r = 0 *)
    subst fuel. subst r. simpl Z.of_nat. simpl.
    exists 3%nat.
    assert (Hdivpos : 0 <= t / 10) by (apply Z.div_pos; lia).
    assert (Hdivle : t / 10 <= x0) by (apply Z.div_le_upper_bound; lia).
    assert (Hnew_bounds : 0 <= 0 * 10 + t mod 10 <= 99).
    { pose proof (Z.mod_pos_bound t 10 ltac:(lia)). lia. }
    assert (Hdivpow : t / 10 < 10 ^ 3) by (apply Z.div_lt_upper_bound; lia).
    assert (Hrev_step : reverse_digits_loop 3 (t / 10) (0 * 10 + t mod 10) = reverse_digits_loop 4 x0 0).
    { transitivity (reverse_digits_loop 4 t 0).
      - simpl reverse_digits_loop. rewrite (Z.gtb_lt t 0). rewrite (Z.gt_lt t 0 Htgt). reflexivity.
      - exact Hrev. }
    split; [split; lia|].
    split; [right; left; split; [reflexivity|]; split; lia|].
    split; [lia|].
    exact Hrev_step.
  - (* fuel = 3, 0 <= r <= 9 *)
    subst fuel. simpl Z.of_nat. simpl.
    exists 2%nat.
    assert (Hdivpos : 0 <= t / 10) by (apply Z.div_pos; lia).
    assert (Hdivle : t / 10 <= x0) by (apply Z.div_le_upper_bound; lia).
    assert (Hnew_bounds : 0 <= r * 10 + t mod 10 <= 99).
    { pose proof (Z.mod_pos_bound t 10 ltac:(lia)). lia. }
    assert (Hdivpow : t / 10 < 10 ^ 2) by (apply Z.div_lt_upper_bound; lia).
    assert (Hrev_step : reverse_digits_loop 2 (t / 10) (r * 10 + t mod 10) = reverse_digits_loop 4 x0 0).
    { transitivity (reverse_digits_loop 3 t r).
      - simpl reverse_digits_loop. rewrite (Z.gtb_lt t 0). rewrite (Z.gt_lt t 0 Htgt). reflexivity.
      - exact Hrev. }
    split; [split; lia|].
    split; [right; right; left; split; [reflexivity|]; split; lia|].
    split; [lia|].
    exact Hrev_step.
  - (* fuel = 2, 0 <= r <= 99 *)
    subst fuel. simpl Z.of_nat. simpl.
    exists 1%nat.
    assert (Hdivpos : 0 <= t / 10) by (apply Z.div_pos; lia).
    assert (Hdivle : t / 10 <= x0) by (apply Z.div_le_upper_bound; lia).
    assert (Hnew_bounds : 0 <= r * 10 + t mod 10 <= 999).
    { pose proof (Z.mod_pos_bound t 10 ltac:(lia)). lia. }
    assert (Hdivpow : t / 10 < 10 ^ 1) by (apply Z.div_lt_upper_bound; lia).
    assert (Hrev_step : reverse_digits_loop 1 (t / 10) (r * 10 + t mod 10) = reverse_digits_loop 4 x0 0).
    { transitivity (reverse_digits_loop 2 t r).
      - simpl reverse_digits_loop. rewrite (Z.gtb_lt t 0). rewrite (Z.gt_lt t 0 Htgt). reflexivity.
      - exact Hrev. }
    split; [split; lia|].
    split; [right; right; right; left; split; [reflexivity|]; split; lia|].
    split; [lia|].
    exact Hrev_step.
  - (* fuel = 1, 0 <= r <= 999 *)
    subst fuel. simpl Z.of_nat. simpl.
    exists 0%nat.
    assert (Hdivpos : 0 <= t / 10) by (apply Z.div_pos; lia).
    assert (Hdivle : t / 10 <= x0) by (apply Z.div_le_upper_bound; lia).
    assert (Hnew_bounds : 0 <= r * 10 + t mod 10 <= 9999).
    { pose proof (Z.mod_pos_bound t 10 ltac:(lia)). lia. }
    assert (Hrev_step : reverse_digits_loop 0 (t / 10) (r * 10 + t mod 10) = reverse_digits_loop 4 x0 0).
    { transitivity (reverse_digits_loop 1 t r).
      - simpl reverse_digits_loop. rewrite (Z.gtb_lt t 0). rewrite (Z.gt_lt t 0 Htgt). reflexivity.
      - exact Hrev. }
    split; [split; lia|].
    split; [right; right; right; right; left; split; [reflexivity|]; split; lia|].
    split; [lia|].
    exact Hrev_step.
  - (* fuel = 0, 0 <= r <= 9999 *)
    subst fuel. simpl Z.of_nat. simpl.
    exists 0%nat.
    assert (Hdivpos : 0 <= t / 10) by (apply Z.div_pos; lia).
    assert (Hdivle : t / 10 <= x0) by (apply Z.div_le_upper_bound; lia).
    assert (Hnew_bounds : 0 <= r * 10 + t mod 10 <= 99999).
    { pose proof (Z.mod_pos_bound t 10 ltac:(lia)). lia. }
    assert (Hrev_step : reverse_digits_loop 0 (t / 10) (r * 10 + t mod 10) = reverse_digits_loop 4 x0 0).
    { transitivity (reverse_digits_loop 0 t r).
      - simpl. reflexivity.
      - exact Hrev. }
    split; [split; lia|].
    split; [right; right; right; right; right; split; [reflexivity|]; split; lia|].
    split; [lia|].
    exact Hrev_step.
Qed.

Lemma pal_rev_return_true : forall x0 t r,
  t <= 0 -> r = x0 -> pal_reverse_loop_state x0 t r ->
  1 = is_pal_model x0.
Proof.
  intros x0 t r Htle Hreq Hstate.
  unfold pal_reverse_loop_state in Hstate.
  destruct Hstate as [Hx [fuel [Htbound [Hfuel_case [Htpow Hrev]]]]].
  destruct Htbound as [Htlow Hthigh].
  assert (t = 0). { lia. }
  subst t.
  unfold is_pal_model, is_palindrome.
  rewrite Hreq.
  simpl in Hrev.
  destruct fuel.
  { simpl in Hrev. rewrite Hreq in Hrev. rewrite Hreq. }
  { simpl in Hrev. }
  rewrite Hreq in Hrev.
  rewrite Z.eqb_refl.
  reflexivity.
Qed.

Lemma pal_rev_return_false : forall x0 t r,
  t <= 0 -> r <> x0 -> pal_reverse_loop_state x0 t r ->
  0 = is_pal_model x0.
Proof.
  intros x0 t r Htle Hrne Hstate.
  unfold pal_reverse_loop_state in Hstate.
  destruct Hstate as [Hx [fuel [Htbound [Hfuel_case [Htpow Hrev]]]]].
  destruct Htbound as [Htlow Hthigh].
  assert (t = 0). { lia. }
  subst t.
  unfold is_pal_model, is_palindrome.
  destruct fuel.
  { simpl in Hrev. }
  { simpl in Hrev. }
  rewrite <- Hrev.
  rewrite Z.eqb_neq.
  intro Heq. apply Hrne. apply Heq.
Qed.

Lemma count_prefix_init : pal_count_prefix 0 0 0 0.
Proof.
  unfold pal_count_prefix.
  split. { lia. }
  split; reflexivity.
Qed.

Lemma count_prefix_entail_init : forall n0,
  1 <= n0 <= 1000 -> pal_count_prefix 0 n0 0 0.
Proof.
  intros n0 Hn.
  unfold pal_count_prefix.
  split. { lia. }
  split; reflexivity.
Qed.

Lemma count_prefix_step_even_pal : forall i n0 num2 num1,
  pal_count_prefix (i - 1) n0 num2 num1 ->
  i mod 2 = 0 ->
  is_pal_model i = 1 ->
  pal_count_prefix i n0 (num2 + 1) num1.
Proof.
  intros i n0 num2 num1 Hprefix Hmod Hpal.
  unfold pal_count_prefix in *.
  destruct Hprefix as [Hk [Hec Hoc]].
  split. { lia. }
  split.
  - subst num2.
    unfold count_even_pal_upto, count_even_pal_upto_nat.
    remember (Z.to_nat (i - 1)) as k.
    remember (Z.to_nat i) as ki.
    assert (ki = S k). {
      subst k ki.
      rewrite <- Z2Nat.inj_succ by lia.
      replace (Z.succ (i - 1)) with i by lia.
      reflexivity.
    }
    subst ki. simpl.
    replace (Z.of_nat (S k)) with i.
    2: { rewrite Nat2Z.inj_succ. subst k. rewrite Z2Nat.id; lia. }
    unfold is_palindrome, is_even, is_pal_model in Hpal.
    destruct (is_palindrome i) eqn:Hpalindrome.
    + simpl in Hpal. rewrite Hpalindrome.
      replace (i mod 2 =? 0) with true.
      2: { rewrite Z.eqb_eq. rewrite Hmod. reflexivity. }
      simpl. lia.
    + simpl in Hpal. rewrite Hpalindrome. simpl. lia.
  - subst num1. reflexivity.
Qed.

Lemma count_prefix_step_not_pal : forall i n0 num2 num1,
  pal_count_prefix (i - 1) n0 num2 num1 ->
  is_pal_model i = 0 ->
  pal_count_prefix i n0 num2 num1.
Proof.
  intros i n0 num2 num1 Hprefix Hpal.
  unfold pal_count_prefix in *.
  destruct Hprefix as [Hk [Hec Hoc]].
  split. { lia. }
  split.
  - subst num2.
    unfold count_even_pal_upto, count_even_pal_upto_nat.
    remember (Z.to_nat (i - 1)) as k.
    remember (Z.to_nat i) as ki.
    assert (ki = S k). {
      subst k ki.
      rewrite <- Z2Nat.inj_succ by lia.
      replace (Z.succ (i - 1)) with i by lia.
      reflexivity.
    }
    subst ki. simpl.
    replace (Z.of_nat (S k)) with i.
    2: { rewrite Nat2Z.inj_succ. subst k. rewrite Z2Nat.id; lia. }
    unfold is_pal_model in Hpal.
    rewrite Hpal. simpl. lia.
  - subst num1.
    unfold count_odd_pal_upto, count_odd_pal_upto_nat.
    remember (Z.to_nat (i - 1)) as k.
    remember (Z.to_nat i) as ki.
    assert (ki = S k). {
      subst k ki.
      rewrite <- Z2Nat.inj_succ by lia.
      replace (Z.succ (i - 1)) with i by lia.
      reflexivity.
    }
    subst ki. simpl.
    replace (Z.of_nat (S k)) with i.
    2: { rewrite Nat2Z.inj_succ. subst k. rewrite Z2Nat.id; lia. }
    unfold is_pal_model in Hpal.
    rewrite Hpal. simpl. lia.
Qed.

Lemma count_prefix_step_odd_pal : forall i n0 num2 num1,
  pal_count_prefix (i - 1) n0 num2 num1 ->
  i mod 2 = 1 ->
  is_pal_model i = 1 ->
  pal_count_prefix i n0 num2 (num1 + 1).
Proof.
  intros i n0 num2 num1 Hprefix Hmod Hpal.
  unfold pal_count_prefix in *.
  destruct Hprefix as [Hk [Hec Hoc]].
  split. { lia. }
  split.
  - subst num2. reflexivity.
  - subst num1.
    unfold count_odd_pal_upto, count_odd_pal_upto_nat.
    remember (Z.to_nat (i - 1)) as k.
    remember (Z.to_nat i) as ki.
    assert (ki = S k). {
      subst k ki.
      rewrite <- Z2Nat.inj_succ by lia.
      replace (Z.succ (i - 1)) with i by lia.
      reflexivity.
    }
    subst ki. simpl.
    replace (Z.of_nat (S k)) with i.
    2: { rewrite Nat2Z.inj_succ. subst k. rewrite Z2Nat.id; lia. }
    unfold is_palindrome, is_even, is_pal_model in Hpal.
    destruct (is_palindrome i) eqn:Hpalindrome.
    + simpl in Hpal. rewrite Hpalindrome.
      replace (i mod 2 =? 0) with false.
      2: { rewrite Z.eqb_neq. intro. rewrite Hmod in H. discriminate. }
      simpl. lia.
    + simpl in Hpal. rewrite Hpalindrome. simpl. lia.
Qed.

Lemma count_prefix_impossible_mod : forall i,
  i mod 2 <> 0 -> i mod 2 <> 1 -> False.
Proof.
  intros i H0 H1.
  assert (i mod 2 = 0 \/ i mod 2 = 1).
  { pose proof (Z.mod_pos_bound i 2 ltac:(lia)). lia. }
  destruct H; contradiction.
Qed.

Lemma p107_return_spec : forall n0 num2 num1,
  pal_count_prefix n0 n0 num2 num1 ->
  problem_107_spec n0 [num2; num1].
Proof.
  intros n0 num2 num1 Hprefix.
  unfold pal_count_prefix in Hprefix.
  destruct Hprefix as [Hk [Hec Hoc]].
  unfold problem_107_spec.
  rewrite Hec, Hoc.
  reflexivity.
Qed.

(* Main proofs in sac scope *)

Lemma proof_of_is_pal_safety_wit_3 : is_pal_safety_wit_3.
Proof.
  pre_process.
  split_pures; dump_pre_spatial.
  - apply pal_rev_safety_3; exact H2.
  - apply pal_rev_safety_3_lower; exact H2.
Qed.

Lemma proof_of_is_pal_safety_wit_5 : is_pal_safety_wit_5.
Proof.
  pre_process.
  split_pures; dump_pre_spatial.
  - apply pal_rev_safety_5; exact H2.
  - apply pal_rev_safety_5_lower; exact H2.
Qed.

Lemma proof_of_is_pal_entail_wit_1 : is_pal_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (((&( "x" )) # Int |-> x0)).
  - split_pures.
    + dump_pre_spatial. subst. exact H1.
    + dump_pre_spatial. subst. exact H2.
    + dump_pre_spatial. subst. apply pal_rev_entail_init. lia.
Qed.

Lemma proof_of_is_pal_entail_wit_2 : is_pal_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. eapply pal_rev_entail_step; eassumption.
Qed.

Lemma proof_of_is_pal_return_wit_1 : is_pal_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial. eapply pal_rev_return_true; eassumption.
Qed.

Lemma proof_of_is_pal_return_wit_2 : is_pal_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial. eapply pal_rev_return_false; eassumption.
Qed.

Lemma proof_of_p107_even_odd_palindrome_safety_wit_7 : p107_even_odd_palindrome_safety_wit_7.
Proof.
  pre_process.
  split_pures; dump_pre_spatial.
  all: unfold pal_count_prefix in H8; destruct H8; destruct H; subst; assert (num1 <= 1000) by lia; lia.
Qed.

Lemma proof_of_p107_even_odd_palindrome_safety_wit_23 : p107_even_odd_palindrome_safety_wit_23.
Proof.
  pre_process.
  split_pures; dump_pre_spatial.
  all: unfold pal_count_prefix in H8; destruct H8; destruct H; subst; assert (num2 <= 1000) by lia; lia.
Qed.

Lemma proof_of_p107_even_odd_palindrome_entail_wit_1 : p107_even_odd_palindrome_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (((&( "n" )) # Int |-> n0)).
    cancel (((&((retval) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> _)).
    cancel (((&((retval) # "<anonymous struct>" ->ₛ "size")) # Int |-> _)).
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. apply count_prefix_entail_init. lia.
Qed.

Lemma proof_of_p107_even_odd_palindrome_entail_wit_3_1 : p107_even_odd_palindrome_entail_wit_3_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> _)).
    cancel (((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> _)).
  - split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. eapply count_prefix_step_even_pal; eassumption.
Qed.

Lemma proof_of_p107_even_odd_palindrome_entail_wit_3_2 : p107_even_odd_palindrome_entail_wit_3_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> _)).
    cancel (((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> _)).
  - split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. eapply count_prefix_step_not_pal; eassumption.
Qed.

Lemma proof_of_p107_even_odd_palindrome_entail_wit_3_3 : p107_even_odd_palindrome_entail_wit_3_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> _)).
    cancel (((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> _)).
  - split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exfalso. eapply count_prefix_impossible_mod; eassumption.
Qed.

Lemma proof_of_p107_even_odd_palindrome_entail_wit_3_4 : p107_even_odd_palindrome_entail_wit_3_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> _)).
    cancel (((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> _)).
  - split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. eapply count_prefix_step_odd_pal; eassumption.
Qed.

Lemma proof_of_p107_even_odd_palindrome_return_wit_1 : p107_even_odd_palindrome_return_wit_1.
Proof.
  pre_process.
  Exists ([num2; num1]).
  Exists 2.
  Exists retval.
  split_pure_spatial.
  - cancel (((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval)).
    cancel (((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 2)).
    cancel (((retval + (0 * sizeof(INT))) # Int |-> num2)).
    cancel (((retval + (1 * sizeof(INT))) # Int |-> num1)).
  - split_pures.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      assert (i = n0 + 1). { lia. }
      subst i.
      simpl (n0 + 1 - 1).
      assert (pal_count_prefix n0 n0 num2 num1). {
        unfold pal_count_prefix in *.
        destruct H7 as [Hk [Hec Hoc]].
        split; [lia|split; assumption].
      }
      apply p107_return_spec in H0.
      exact H0.
Qed.