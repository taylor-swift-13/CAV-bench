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
From SimpleC.EE.CAV.verify_20260621_01532123672_p107_even_odd_palindrome Require Import p107_even_odd_palindrome_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p107_even_odd_palindrome.
Local Open Scope sac.

Lemma proof_of_is_pal_safety_wit_3 : is_pal_safety_wit_3.
Proof.
  pre_process.
  clear H6.
  entailer!.
  - pose proof Z.rem_bound_pos_pos t 10 ltac:(lia) ltac:(lia).
    lia.
  - pose proof Z.rem_bound_pos_pos t 10 ltac:(lia) ltac:(lia).
    lia.
Qed.

Lemma proof_of_is_pal_entail_wit_1 : is_pal_entail_wit_1.
Proof.
  pre_process.
  subst x_pre.
  unfold pal_reverse_loop_state, reverse_digits_loop.
  entailer!.
  exists 4%nat.
  repeat split; try lia.
Qed.

Lemma proof_of_is_pal_entail_wit_2 : is_pal_entail_wit_2.
Proof.
  pre_process.
  unfold pal_reverse_loop_state in *.
  destruct H6 as (Hx & fuel & Ht_range & Hfuel & Ht_bound & Hrev).
  assert (Hr_small : r <= 999).
  {
    destruct Hfuel as
      [(? & ?) | [(? & ?) | [(? & ?) | [(? & ?) | (? & ?)]]]];
      subst fuel; simpl in Ht_bound; try lia.
  }
  entailer!.
  destruct Hfuel as
    [(Hfuel & Hr) | [(Hfuel & Hr) | [(Hfuel & Hr) | [(Hfuel & Hr) | (Hfuel & Hr)]]]];
    subst fuel; simpl in Ht_bound; try lia;
    pose proof Z.rem_bound_pos_pos t 10 ltac:(lia) ltac:(lia) as Hrem;
    rewrite Z.rem_mod_nonneg in Hrem by lia;
    rewrite zdiv_equiv by lia;
    rewrite Z.rem_mod_nonneg by lia.
  - exists 3%nat.
    repeat split; simpl in *; try lia.
    + apply Z.div_pos; lia.
    + transitivity t; [apply Z.div_le_upper_bound; lia | lia].
    + apply Z.div_lt_upper_bound; lia.
    + assert (Htposb : (t >? 0) = true) by (apply Z.gtb_gt; lia).
      rewrite Htposb in Hrev. exact Hrev.
  - exists 2%nat.
    repeat split; simpl in *; try lia.
    + apply Z.div_pos; lia.
    + transitivity t; [apply Z.div_le_upper_bound; lia | lia].
    + apply Z.div_lt_upper_bound; lia.
    + assert (Htposb : (t >? 0) = true) by (apply Z.gtb_gt; lia).
      rewrite Htposb in Hrev. exact Hrev.
  - exists 1%nat.
    repeat split; simpl in *; try lia.
    + apply Z.div_pos; lia.
    + transitivity t; [apply Z.div_le_upper_bound; lia | lia].
    + apply Z.div_lt_upper_bound; lia.
    + assert (Htposb : (t >? 0) = true) by (apply Z.gtb_gt; lia).
      rewrite Htposb in Hrev. exact Hrev.
  - exists 0%nat.
    repeat split; simpl in *; try lia.
    + apply Z.div_pos; lia.
    + transitivity t; [apply Z.div_le_upper_bound; lia | lia].
    + apply Z.div_lt_upper_bound; lia.
    + assert (Htposb : (t >? 0) = true) by (apply Z.gtb_gt; lia).
      rewrite Htposb in Hrev. exact Hrev.
  - pose proof Z.rem_bound_pos_pos t 10 ltac:(lia) ltac:(lia).
    lia.
  - pose proof Z.rem_bound_pos_pos t 10 ltac:(lia) ltac:(lia).
    lia.
  - rewrite zdiv_equiv by lia.
    transitivity t; [apply Z.div_le_upper_bound; lia | lia].
  - rewrite zdiv_equiv by lia.
    apply Z.div_pos; lia.
Qed.

Lemma proof_of_is_pal_return_wit_1 : is_pal_return_wit_1.
Proof.
  pre_process.
  unfold pal_reverse_loop_state in H7.
  destruct H7 as (Hx_range & fuel & Ht_range & Hfuel & Ht_bound & Hrev).
  assert (t = 0) by lia.
  subst t.
  assert (Hrev0 : reverse_digits_loop fuel 0 r = r).
  { destruct fuel; reflexivity. }
  rewrite Hrev0 in Hrev.
  assert (Hmodel : is_pal_model x0 = 1).
  {
    unfold is_pal_model, is_palindrome.
    replace (x0 <=? 0) with false by (symmetry; apply Z.leb_gt; lia).
    destruct (reverse_digits_loop 4 x0 0 =? x0) eqn:Heq; simpl; try reflexivity.
    apply Z.eqb_neq in Heq.
    cbn in Heq.
    cbn in Hrev.
    congruence.
  }
  rewrite <- Hmodel.
  entailer!.
Qed.

Lemma proof_of_is_pal_return_wit_2 : is_pal_return_wit_2.
Proof.
  pre_process.
  unfold pal_reverse_loop_state in H7.
  destruct H7 as (Hx_range & fuel & Ht_range & Hfuel & Ht_bound & Hrev).
  assert (t = 0) by lia.
  subst t.
  assert (Hrev0 : reverse_digits_loop fuel 0 r = r).
  { destruct fuel; reflexivity. }
  rewrite Hrev0 in Hrev.
  assert (Hmodel : is_pal_model x0 = 0).
  {
    unfold is_pal_model, is_palindrome.
    replace (x0 <=? 0) with false by (symmetry; apply Z.leb_gt; lia).
    destruct (reverse_digits_loop 4 x0 0 =? x0) eqn:Heq; simpl; try reflexivity.
    apply Z.eqb_eq in Heq.
    cbn in Heq.
    cbn in Hrev.
    congruence.
  }
  rewrite <- Hmodel.
  entailer!.
Qed.

Lemma proof_of_p107_even_odd_palindrome_entail_wit_1 : p107_even_odd_palindrome_entail_wit_1.
Proof.
  pre_process.
  subst n_pre.
  unfold pal_count_prefix, count_even_pal_upto, count_odd_pal_upto.
  simpl.
  entailer!.
Qed.

Lemma proof_of_p107_even_odd_palindrome_entail_wit_3_1 : p107_even_odd_palindrome_entail_wit_3_1.
Proof.
  pre_process.
  rewrite Z.rem_mod_nonneg in H by lia.
  assert (Hprefix : pal_count_prefix i n0 (num2 + 1) num1).
  {
    unfold pal_count_prefix in *.
    destruct H15 as (Hk & Heven & Hodd).
    repeat split; try lia.
    - unfold count_even_pal_upto in *.
      assert (Z.to_nat i = S (Z.to_nat (i - 1))) as Hi_nat by lia.
      rewrite Hi_nat. simpl. rewrite <- Heven.
      change (Z.pos (Pos.of_succ_nat (Z.to_nat (i - 1)))) with
        (Z.of_nat (S (Z.to_nat (i - 1)))).
      rewrite <- Hi_nat.
      rewrite Z2Nat.id by lia.
      unfold is_pal_model in H1.
      destruct (is_palindrome i) eqn:Hpal; simpl in H1; try lia.
      unfold is_even.
      replace (i mod 2 =? 0) with true by (symmetry; apply Z.eqb_eq; lia).
      simpl. lia.
    - unfold count_odd_pal_upto in *.
      assert (Z.to_nat i = S (Z.to_nat (i - 1))) as Hi_nat by lia.
      rewrite Hi_nat. simpl. rewrite <- Hodd.
      change (Z.pos (Pos.of_succ_nat (Z.to_nat (i - 1)))) with
        (Z.of_nat (S (Z.to_nat (i - 1)))).
      rewrite <- Hi_nat.
      rewrite Z2Nat.id by lia.
      unfold is_pal_model in H1.
      destruct (is_palindrome i) eqn:Hpal; simpl in H1; try lia.
      unfold is_even.
      replace (i mod 2 =? 0) with true by (symmetry; apply Z.eqb_eq; lia).
      simpl. lia.
  }
  entailer!.
  replace (i + 1 - 1) with i by lia.
  exact Hprefix.
Qed.

Lemma proof_of_p107_even_odd_palindrome_entail_wit_3_2 : p107_even_odd_palindrome_entail_wit_3_2.
Proof.
  pre_process.
  assert (Hprefix : pal_count_prefix i n0 num2 num1).
  {
    unfold pal_count_prefix in *.
    match goal with
    | Hpref : 0 <= i - 1 <= n0 /\ _ /\ _ |- _ =>
        destruct Hpref as (Hk & Heven & Hodd)
    end.
    repeat split; try lia.
    - unfold count_even_pal_upto in *.
      assert (Z.to_nat i = S (Z.to_nat (i - 1))) as Hi_nat by lia.
      rewrite Hi_nat. simpl. rewrite <- Heven.
      change (Z.pos (Pos.of_succ_nat (Z.to_nat (i - 1)))) with
        (Z.of_nat (S (Z.to_nat (i - 1)))).
      rewrite <- Hi_nat.
      rewrite Z2Nat.id by lia.
      unfold is_pal_model in H0.
      destruct (is_palindrome i); simpl in *; lia.
    - unfold count_odd_pal_upto in *.
      assert (Z.to_nat i = S (Z.to_nat (i - 1))) as Hi_nat by lia.
      rewrite Hi_nat. simpl. rewrite <- Hodd.
      change (Z.pos (Pos.of_succ_nat (Z.to_nat (i - 1)))) with
        (Z.of_nat (S (Z.to_nat (i - 1)))).
      rewrite <- Hi_nat.
      rewrite Z2Nat.id by lia.
      unfold is_pal_model in H0.
      destruct (is_palindrome i); simpl in *; lia.
  }
  entailer!.
  replace (i + 1 - 1) with i by lia.
  exact Hprefix.
Qed.

Lemma proof_of_p107_even_odd_palindrome_entail_wit_3_3 : p107_even_odd_palindrome_entail_wit_3_3.
Proof.
  pre_process.
  pose proof Z.rem_bound_pos_pos i 2 ltac:(lia) ltac:(lia).
  assert (False) by lia.
  entailer!.
Qed.

Lemma proof_of_p107_even_odd_palindrome_entail_wit_3_4 : p107_even_odd_palindrome_entail_wit_3_4.
Proof.
  pre_process.
  rewrite Z.rem_mod_nonneg in H2 by lia.
  assert (Hprefix : pal_count_prefix i n0 num2 (num1 + 1)).
  {
    unfold pal_count_prefix in *.
    destruct H15 as (Hk & Heven & Hodd).
    repeat split; try lia.
    - unfold count_even_pal_upto in *.
      assert (Z.to_nat i = S (Z.to_nat (i - 1))) as Hi_nat by lia.
      rewrite Hi_nat. simpl. rewrite <- Heven.
      change (Z.pos (Pos.of_succ_nat (Z.to_nat (i - 1)))) with
        (Z.of_nat (S (Z.to_nat (i - 1)))).
      rewrite <- Hi_nat.
      rewrite Z2Nat.id by lia.
      unfold is_pal_model in H1.
      destruct (is_palindrome i) eqn:Hpal; simpl in H1; try lia.
      unfold is_even.
      replace (i mod 2 =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
      simpl. lia.
    - unfold count_odd_pal_upto in *.
      assert (Z.to_nat i = S (Z.to_nat (i - 1))) as Hi_nat by lia.
      rewrite Hi_nat. simpl. rewrite <- Hodd.
      change (Z.pos (Pos.of_succ_nat (Z.to_nat (i - 1)))) with
        (Z.of_nat (S (Z.to_nat (i - 1)))).
      rewrite <- Hi_nat.
      rewrite Z2Nat.id by lia.
      unfold is_pal_model in H1.
      destruct (is_palindrome i) eqn:Hpal; simpl in H1; try lia.
      unfold is_even.
      replace (i mod 2 =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
      simpl. lia.
  }
  entailer!.
  replace (i + 1 - 1) with i by lia.
  exact Hprefix.
Qed.

Lemma proof_of_p107_even_odd_palindrome_entail_wit_4 : p107_even_odd_palindrome_entail_wit_4.
Proof.
  pre_process.
  Exists (num2 :: num1 :: nil).
  unfold pal_count_prefix, problem_107_spec in *.
  destruct H10 as (Hk & Heven & Hodd).
  assert (i = n0 + 1) by lia.
  subst i.
  replace (n0 + 1 - 1) with n0 in Heven by lia.
  replace (n0 + 1 - 1) with n0 in Hodd by lia.
  rewrite <- Heven, <- Hodd.
  rewrite (IntArray.full_unfold retval 2 (num1 :: nil) num2).
  rewrite (IntArray.seg_unfold retval 1 2 nil num1).
  rewrite (IntArray.seg_empty retval 2 2).
  simpl.
  entailer!.
Qed.

Lemma proof_of_p107_even_odd_palindrome_return_wit_1 : p107_even_odd_palindrome_return_wit_1.
Proof.
  pre_process.
  Exists output_l_2 2 data_2.
  subst output_l_2.
  repeat (split_pure_spatial || split_pures); try entailer!; try lia; auto.
Qed.
