Require Import Coq.ZArith.ZArith.
Require Import Coq.ZArith.Zquot.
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
From SimpleC.EE.CAV.verify_20260627_20400427657_p107_even_odd_palindrome Require Import p107_even_odd_palindrome_goal.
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
  assert (Hrem : 0 <= Z.rem t 10 < 10) by (apply Z.rem_bound_pos; lia).
  assert (Hr_bound : r <= 999).
  {
    match goal with
    | H : pal_reverse_loop_state x0 t r |- _ =>
        unfold pal_reverse_loop_state in H;
        destruct H as [_ [fuel [_ [Hfuel [Ht_bound _]]]]];
        destruct Hfuel as [[-> ->] | [[-> Hr] | [[-> Hr] | [[-> Hr] | [-> Hr]]]]];
        simpl in Ht_bound; lia
    end.
  }
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_is_pal_safety_wit_5 : is_pal_safety_wit_5.
Proof.
  pre_process.
  assert (Hr_bound : r <= 999).
  {
    match goal with
    | H : pal_reverse_loop_state x0 t r |- _ =>
        unfold pal_reverse_loop_state in H;
        destruct H as [_ [fuel [_ [Hfuel [Ht_bound _]]]]];
        destruct Hfuel as [[-> ->] | [[-> Hr] | [[-> Hr] | [[-> Hr] | [-> Hr]]]]];
        simpl in Ht_bound; lia
    end.
  }
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_is_pal_entail_wit_1 : is_pal_entail_wit_1.
Proof.
  pre_process.
  subst x_pre.
  split_pure_spatial.
  - cancel (((&( "x" ))) # Int |-> x0).
  - split_pures; dump_pre_spatial; try lia.
    unfold pal_reverse_loop_state.
    repeat split; try lia.
    exists 4%nat.
    simpl.
    repeat split; try lia.
Qed.

Lemma proof_of_is_pal_entail_wit_2 : is_pal_entail_wit_2.
Proof.
  pre_process.
  assert (Hrem_bound : 0 <= Z.rem t 10 < 10) by (apply Z.rem_bound_pos; lia).
  assert (Hquot_nonneg : 0 <= t ÷ 10) by (apply Z.quot_pos; lia).
  assert (Hquot_div : t ÷ 10 = t / 10) by (apply Zquot_Zdiv_pos; lia).
  assert (Hrem_mod : Z.rem t 10 = t mod 10) by (apply Zrem_Zmod_pos; lia).
  assert (Hnext_state : pal_reverse_loop_state x0 (t ÷ 10) (r * 10 + Z.rem t 10)).
  {
    match goal with
    | H : pal_reverse_loop_state x0 t r |- _ =>
        unfold pal_reverse_loop_state in H;
        destruct H as [Hx [fuel [Ht_range [Hfuel [Ht_bound Hrev]]]]];
        destruct Hfuel as [[-> ->] | [[-> Hr] | [[-> Hr] | [[-> Hr] | [-> Hr]]]]]
    end.
    - simpl in Ht_bound, Hrev.
      rewrite Z.gtb_ltb in Hrev.
      replace (0 <? t) with true in Hrev by (symmetry; apply Z.ltb_lt; lia).
      assert (Hq_bound : t / 10 < 1000) by (apply Z.div_lt_upper_bound; lia).
      assert (Hq_le_x : t / 10 <= x0) by (rewrite <- Hquot_div; apply Zquot_le_upper_bound; lia).
      rewrite Hquot_div, Hrem_mod.
      unfold pal_reverse_loop_state.
      repeat split; try lia.
      exists 3%nat.
      simpl.
      repeat split; try lia.
    - simpl in Ht_bound, Hrev.
      rewrite Z.gtb_ltb in Hrev.
      replace (0 <? t) with true in Hrev by (symmetry; apply Z.ltb_lt; lia).
      assert (Hq_bound : t / 10 < 100) by (apply Z.div_lt_upper_bound; lia).
      assert (Hq_le_x : t / 10 <= x0) by (rewrite <- Hquot_div; apply Zquot_le_upper_bound; lia).
      rewrite Hquot_div, Hrem_mod.
      unfold pal_reverse_loop_state.
      repeat split; try lia.
      exists 2%nat.
      simpl.
      repeat split; try lia.
    - simpl in Ht_bound, Hrev.
      rewrite Z.gtb_ltb in Hrev.
      replace (0 <? t) with true in Hrev by (symmetry; apply Z.ltb_lt; lia).
      assert (Hq_bound : t / 10 < 10) by (apply Z.div_lt_upper_bound; lia).
      assert (Hq_le_x : t / 10 <= x0) by (rewrite <- Hquot_div; apply Zquot_le_upper_bound; lia).
      rewrite Hquot_div, Hrem_mod.
      unfold pal_reverse_loop_state.
      repeat split; try lia.
      exists 1%nat.
      simpl.
      repeat split; try lia.
    - simpl in Ht_bound, Hrev.
      rewrite Z.gtb_ltb in Hrev.
      replace (0 <? t) with true in Hrev by (symmetry; apply Z.ltb_lt; lia).
      assert (Hq_bound : t / 10 < 1) by (apply Z.div_lt_upper_bound; lia).
      assert (Hq_le_x : t / 10 <= x0) by (rewrite <- Hquot_div; apply Zquot_le_upper_bound; lia).
      rewrite Hquot_div, Hrem_mod.
      unfold pal_reverse_loop_state.
      repeat split; try lia.
      exists 0%nat.
      simpl.
      repeat split; try lia.
    - simpl in Ht_bound.
      lia.
  }
  assert (Hquot_le_x : t ÷ 10 <= x0) by (apply Zquot_le_upper_bound; lia).
  assert (Hr_bound : r <= 999).
  {
    match goal with
    | H : pal_reverse_loop_state x0 t r |- _ =>
        unfold pal_reverse_loop_state in H;
        destruct H as [_ [fuel [_ [Hfuel [Ht_bound _]]]]];
        destruct Hfuel as [[-> ->] | [[-> Hr] | [[-> Hr] | [[-> Hr] | [-> Hr]]]]];
        simpl in Ht_bound; lia
    end.
  }
  split_pure_spatial.
  - cancel emp.
  - split_pures; dump_pre_spatial; try lia; exact Hnext_state.
Qed.

Lemma proof_of_is_pal_return_wit_1 : is_pal_return_wit_1.
Proof.
  pre_process.
  assert (Ht0 : t = 0) by lia.
  subst t.
  assert (Hrevx : reverse_digits_loop 4 x0 0 = x0).
  {
    match goal with
    | H : pal_reverse_loop_state _ 0 _ |- _ =>
        unfold pal_reverse_loop_state in H;
        destruct H as [_ [fuel [_ [_ [_ Hrev]]]]];
        assert (Hzero : reverse_digits_loop fuel 0 r = r)
          by (destruct fuel; simpl; try rewrite Z.gtb_ltb; try change (0 <? 0) with false; reflexivity);
        rewrite Hzero in Hrev;
        lia
    end.
  }
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold is_pal_model, is_palindrome.
    replace (x0 <=? 0) with false by (symmetry; apply Z.leb_gt; lia).
    replace (reverse_digits_loop 4 x0 0 =? x0) with true by (symmetry; apply Z.eqb_eq; exact Hrevx).
    reflexivity.
Qed.

Lemma proof_of_is_pal_return_wit_2 : is_pal_return_wit_2.
Proof.
  pre_process.
  assert (Ht0 : t = 0) by lia.
  subst t.
  assert (Hrevx : reverse_digits_loop 4 x0 0 = r).
  {
    match goal with
    | H : pal_reverse_loop_state _ 0 _ |- _ =>
        unfold pal_reverse_loop_state in H;
        destruct H as [_ [fuel [_ [_ [_ Hrev]]]]];
        assert (Hzero : reverse_digits_loop fuel 0 r = r)
          by (destruct fuel; simpl; try rewrite Z.gtb_ltb; try change (0 <? 0) with false; reflexivity);
        rewrite Hzero in Hrev;
        lia
    end.
  }
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold is_pal_model, is_palindrome.
    replace (x0 <=? 0) with false by (symmetry; apply Z.leb_gt; lia).
    replace (reverse_digits_loop 4 x0 0 =? x0) with false.
    + reflexivity.
    + symmetry. apply Z.eqb_neq. lia.
Qed.

Lemma proof_of_p107_even_odd_palindrome_entail_wit_1 : p107_even_odd_palindrome_entail_wit_1.
Proof.
  pre_process.
  subst n_pre.
  split_pure_spatial.
  - cancel (((&( "n" ))) # Int |-> n0).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "data")) # Ptr |->_).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "size")) # Int |->_).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold pal_count_prefix, count_even_pal_upto, count_odd_pal_upto.
    simpl.
    repeat split; lia.
Qed.

Lemma proof_of_p107_even_odd_palindrome_entail_wit_3_1 : p107_even_odd_palindrome_entail_wit_3_1.
Proof.
  pre_process.
  assert (Hpal : is_palindrome i = true).
  {
    match goal with
    | Hnz : retval_2 <> 0, Heq : retval_2 = is_pal_model i |- _ =>
        unfold is_pal_model in Heq;
        destruct (is_palindrome i); simpl in Heq; lia
    end.
  }
  assert (Heven : is_even i = true).
  {
    unfold is_even.
    match goal with
    | H : Z.rem i 2 = 0 |- _ =>
        rewrite <- Zrem_Zmod_pos by lia;
        rewrite H; reflexivity
    end.
  }
  assert (Hcount_even : count_even_pal_upto i = count_even_pal_upto (i - 1) + 1).
  {
    unfold count_even_pal_upto.
    replace i with (Z.succ (i - 1)) by lia.
    rewrite Z2Nat.inj_succ by lia.
    simpl.
    assert (Hsucc_i : Z.pos (Pos.of_succ_nat (Z.to_nat (i - 1))) = i)
      by (change (Z.of_nat (S (Z.to_nat (i - 1))) = i);
          rewrite Nat2Z.inj_succ; rewrite Z2Nat.id by lia; lia).
    rewrite Hsucc_i.
    replace (Z.succ (i - 1) - 1) with (i - 1) by lia.
    rewrite Hpal, Heven.
    reflexivity.
  }
  assert (Hcount_odd : count_odd_pal_upto i = count_odd_pal_upto (i - 1)).
  {
    unfold count_odd_pal_upto.
    replace i with (Z.succ (i - 1)) by lia.
    rewrite Z2Nat.inj_succ by lia.
    simpl.
    assert (Hsucc_i : Z.pos (Pos.of_succ_nat (Z.to_nat (i - 1))) = i)
      by (change (Z.of_nat (S (Z.to_nat (i - 1))) = i);
          rewrite Nat2Z.inj_succ; rewrite Z2Nat.id by lia; lia).
    rewrite Hsucc_i.
    replace (Z.succ (i - 1) - 1) with (i - 1) by lia.
    rewrite Hpal, Heven.
    rewrite Z.add_0_r.
    reflexivity.
  }
  match goal with
  | H : pal_count_prefix (i - 1) n0 num2 num1 |- _ =>
      unfold pal_count_prefix in H;
      destruct H as [Hk [Heq_even Heq_odd]]
  end.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |->_).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |->_).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    replace (i + 1 - 1) with i by lia.
    unfold pal_count_prefix.
    repeat split; try lia.
Qed.

Lemma proof_of_p107_even_odd_palindrome_entail_wit_3_2 : p107_even_odd_palindrome_entail_wit_3_2.
Proof.
  pre_process.
  assert (Hnot_pal : is_palindrome i = false).
  {
    match goal with
    | Hz : retval_2 = 0, Heq : retval_2 = is_pal_model i |- _ =>
        unfold is_pal_model in Heq;
        destruct (is_palindrome i); simpl in Heq; lia
    end.
  }
  assert (Hcount_even : count_even_pal_upto i = count_even_pal_upto (i - 1)).
  {
    unfold count_even_pal_upto.
    replace i with (Z.succ (i - 1)) by lia.
    rewrite Z2Nat.inj_succ by lia.
    simpl.
    assert (Hsucc_i : Z.pos (Pos.of_succ_nat (Z.to_nat (i - 1))) = i)
      by (change (Z.of_nat (S (Z.to_nat (i - 1))) = i);
          rewrite Nat2Z.inj_succ; rewrite Z2Nat.id by lia; lia).
    rewrite Hsucc_i.
    replace (Z.succ (i - 1) - 1) with (i - 1) by lia.
    rewrite Hnot_pal.
    rewrite Z.add_0_r.
    reflexivity.
  }
  assert (Hcount_odd : count_odd_pal_upto i = count_odd_pal_upto (i - 1)).
  {
    unfold count_odd_pal_upto.
    replace i with (Z.succ (i - 1)) by lia.
    rewrite Z2Nat.inj_succ by lia.
    simpl.
    assert (Hsucc_i : Z.pos (Pos.of_succ_nat (Z.to_nat (i - 1))) = i)
      by (change (Z.of_nat (S (Z.to_nat (i - 1))) = i);
          rewrite Nat2Z.inj_succ; rewrite Z2Nat.id by lia; lia).
    rewrite Hsucc_i.
    replace (Z.succ (i - 1) - 1) with (i - 1) by lia.
    rewrite Hnot_pal.
    rewrite Z.add_0_r.
    reflexivity.
  }
  match goal with
  | H : pal_count_prefix (i - 1) n0 num2 num1 |- _ =>
      unfold pal_count_prefix in H;
      destruct H as [Hk [Heq_even Heq_odd]]
  end.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |->_).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |->_).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    replace (i + 1 - 1) with i by lia.
    unfold pal_count_prefix.
    repeat split; try lia.
Qed.

Lemma proof_of_p107_even_odd_palindrome_entail_wit_3_3 : p107_even_odd_palindrome_entail_wit_3_3.
Proof.
  pre_process.
  assert (Hrem_bound : 0 <= Z.rem i 2 < 2) by (apply Z.rem_bound_pos; lia).
  assert (False) by lia.
  contradiction.
Qed.

Lemma proof_of_p107_even_odd_palindrome_entail_wit_3_4 : p107_even_odd_palindrome_entail_wit_3_4.
Proof.
  pre_process.
  assert (Hpal : is_palindrome i = true).
  {
    match goal with
    | Hnz : retval_2 <> 0, Heq : retval_2 = is_pal_model i |- _ =>
        unfold is_pal_model in Heq;
        destruct (is_palindrome i); simpl in Heq; lia
    end.
  }
  assert (Heven : is_even i = false).
  {
    unfold is_even.
    match goal with
    | H : Z.rem i 2 = 1 |- _ =>
        rewrite <- Zrem_Zmod_pos by lia;
        rewrite H; reflexivity
    end.
  }
  assert (Hcount_even : count_even_pal_upto i = count_even_pal_upto (i - 1)).
  {
    unfold count_even_pal_upto.
    replace i with (Z.succ (i - 1)) by lia.
    rewrite Z2Nat.inj_succ by lia.
    simpl.
    assert (Hsucc_i : Z.pos (Pos.of_succ_nat (Z.to_nat (i - 1))) = i)
      by (change (Z.of_nat (S (Z.to_nat (i - 1))) = i);
          rewrite Nat2Z.inj_succ; rewrite Z2Nat.id by lia; lia).
    rewrite Hsucc_i.
    replace (Z.succ (i - 1) - 1) with (i - 1) by lia.
    rewrite Hpal, Heven.
    rewrite Z.add_0_r.
    reflexivity.
  }
  assert (Hcount_odd : count_odd_pal_upto i = count_odd_pal_upto (i - 1) + 1).
  {
    unfold count_odd_pal_upto.
    replace i with (Z.succ (i - 1)) by lia.
    rewrite Z2Nat.inj_succ by lia.
    simpl.
    assert (Hsucc_i : Z.pos (Pos.of_succ_nat (Z.to_nat (i - 1))) = i)
      by (change (Z.of_nat (S (Z.to_nat (i - 1))) = i);
          rewrite Nat2Z.inj_succ; rewrite Z2Nat.id by lia; lia).
    rewrite Hsucc_i.
    replace (Z.succ (i - 1) - 1) with (i - 1) by lia.
    rewrite Hpal, Heven.
    reflexivity.
  }
  match goal with
  | H : pal_count_prefix (i - 1) n0 num2 num1 |- _ =>
      unfold pal_count_prefix in H;
      destruct H as [Hk [Heq_even Heq_odd]]
  end.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |->_).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |->_).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    replace (i + 1 - 1) with i by lia.
    unfold pal_count_prefix.
    repeat split; try lia.
Qed.

Lemma proof_of_p107_even_odd_palindrome_entail_wit_4 : p107_even_odd_palindrome_entail_wit_4.
Proof.
  pre_process.
  assert (Hi : i = n0 + 1) by lia.
  subst i.
  replace (n0 + 1 - 1) with n0 in * by lia.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |->_).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |->_).
  - split_pures; dump_pre_spatial; try lia; try assumption.
Qed.

Lemma proof_of_p107_even_odd_palindrome_entail_wit_6 : p107_even_odd_palindrome_entail_wit_6.
Proof.
  pre_process.
  replace (0 + 1) with 1 by lia.
  sep_apply (IntArray.seg_single data 0 num2).
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 2).
    cancel (IntArray.seg data 0 1 (num2 :: nil)).
    cancel (IntArray.undef_seg data 1 2).
  - split_pures; dump_pre_spatial; try lia; try assumption.
Qed.

Lemma proof_of_p107_even_odd_palindrome_entail_wit_7 : p107_even_odd_palindrome_entail_wit_7.
Proof.
  pre_process.
  Exists (num2 :: num1 :: nil).
  simpl.
  sep_apply_l_atomic (IntArray.seg_to_full data 0 2 (num2 :: num1 :: nil)).
  replace (data + 0 * sizeof ( INT )) with data by lia.
  replace (2 - 0) with 2 by lia.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 2).
    cancel (IntArray.full data 2 (num2 :: num1 :: nil)).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + reflexivity.
    + rewrite Znth0_cons.
      rewrite Znth_cons by lia.
      rewrite Znth0_cons.
      reflexivity.
    + match goal with
      | H : pal_count_prefix n0 n0 num2 num1 |- _ =>
          unfold pal_count_prefix in H;
          destruct H as [_ [Heq_even Heq_odd]]
      end.
      unfold problem_107_spec.
      rewrite Heq_even, Heq_odd.
      reflexivity.
Qed.

Lemma proof_of_p107_even_odd_palindrome_return_wit_1 : p107_even_odd_palindrome_return_wit_1.
Proof.
  pre_process.
  Exists output_l_2 2 data_2.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data_2).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 2).
    cancel (IntArray.full data_2 2 output_l_2).
  - split_pures; dump_pre_spatial; try lia; try assumption.
Qed.
