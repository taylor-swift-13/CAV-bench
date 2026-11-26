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
From SimpleC.EE.CAV.verify_20260615_23523721369_p107_even_odd_palindrome Require Import p107_even_odd_palindrome_goal.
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
  unfold pal_reverse_loop_state in H2.
  destruct H2 as [_ [fuel [Ht [Hcase [Hpow _]]]]].
  assert (fuel <> 0%nat).
  { destruct fuel; simpl in Hpow; lia. }
  assert (0 <= r <= 999).
  { destruct Hcase as [[Hfuel Hr]|Hcase].
    - subst fuel. lia.
    - destruct Hcase as [[Hfuel Hr]|Hcase].
      + subst fuel. lia.
      + destruct Hcase as [[Hfuel Hr]|Hcase].
        * subst fuel. lia.
        * destruct Hcase as [[Hfuel Hr]|[Hfuel Hr]].
          -- subst fuel. lia.
          -- subst fuel. contradiction.
  }
  assert (0 <= t mod 10 < 10) by (apply Z.mod_pos_bound; lia).
  destruct H3 as [Hrlo Hrhi].
  destruct H4 as [Hmodlo Hmodhi].
  entailer!.
  - apply Z.le_trans with (r * 10); nia.
  - apply Z.le_trans with (r * 10 + 9); nia.
Qed.

Lemma proof_of_is_pal_safety_wit_5 : is_pal_safety_wit_5.
Proof.
  pre_process.
  unfold pal_reverse_loop_state in H2.
  destruct H2 as [_ [fuel [_ [Hcase [Hpow _]]]]].
  assert (fuel <> 0%nat).
  { destruct fuel; simpl in Hpow; lia. }
  assert (0 <= r <= 999).
  { destruct Hcase as [[Hfuel Hr]|Hcase].
    - subst fuel. lia.
    - destruct Hcase as [[Hfuel Hr]|Hcase].
      + subst fuel. lia.
      + destruct Hcase as [[Hfuel Hr]|Hcase].
        * subst fuel. lia.
        * destruct Hcase as [[Hfuel Hr]|[Hfuel Hr]].
          -- subst fuel. lia.
          -- subst fuel. contradiction.
  }
  destruct H3 as [Hrlo Hrhi].
  entailer!.
  - nia.
  - nia.
Qed.

Lemma proof_of_is_pal_entail_wit_1 : is_pal_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (((&( "x"))) # Int |-> x_pre).
  - repeat split; try lia.
    unfold pal_reverse_loop_state.
    split; [lia|].
    exists 4%nat.
    split; [lia|].
    split.
    + left. split; reflexivity.
    + split; simpl; lia.
Qed.

Lemma proof_of_is_pal_entail_wit_2 : is_pal_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial; [cancel emp|].
  repeat split; try lia.
  unfold pal_reverse_loop_state in H2 |- *.
  destruct H2 as [_ [fuel [[Ht0 Htx] [Hcase [Hpow Heq]]]]].
  destruct Hcase as [[Hfuel Hr]|[[Hfuel Hr]|[[Hfuel Hr]|[[Hfuel Hr]|[Hfuel Hr]]]]];
    subst fuel; simpl in *.
  - exists 3%nat. repeat split; try lia.
    + right; left. split; [reflexivity|].
      assert (0 <= t mod 10 < 10) by (apply Z.mod_pos_bound; lia).
      lia.
    + lia.
    + rewrite Heq. reflexivity.
  - exists 2%nat. repeat split; try lia.
    + right; right; left. split; [reflexivity|].
      assert (0 <= t mod 10 < 10) by (apply Z.mod_pos_bound; lia).
      lia.
    + lia.
    + rewrite Heq. reflexivity.
  - exists 1%nat. repeat split; try lia.
    + right; right; right; left. split; [reflexivity|].
      assert (0 <= t mod 10 < 10) by (apply Z.mod_pos_bound; lia).
      lia.
    + lia.
    + rewrite Heq. reflexivity.
  - exists 0%nat. repeat split; try lia.
    + right; right; right; right. split; [reflexivity|].
      assert (0 <= t mod 10 < 10) by (apply Z.mod_pos_bound; lia).
      lia.
    + simpl. lia.
    + rewrite Heq. reflexivity.
  - lia.
Qed.

Lemma proof_of_is_pal_return_wit_1 : is_pal_return_wit_1.
Proof.
  pre_process.
  unfold is_pal_model, is_palindrome.
  rewrite Z.leb_gt by lia.
  unfold pal_reverse_loop_state in H4.
  destruct H4 as [_ [fuel [[Ht0 Htx] [_ [_ Heq]]]]].
  assert (Hrev: reverse_digits_loop fuel t r = r).
  { destruct fuel; simpl; [reflexivity|].
    rewrite Z.gtb_ltb.
    destruct (t <? 0); lia. }
  split_pure_spatial; [cancel emp|].
  rewrite <- Heq in Hrev.
  rewrite H0 in Hrev.
  rewrite Hrev.
  rewrite Z.eqb_refl.
  auto.
Qed.

Lemma proof_of_is_pal_return_wit_2 : is_pal_return_wit_2.
Proof.
  pre_process.
  unfold is_pal_model, is_palindrome.
  rewrite Z.leb_gt by lia.
  unfold pal_reverse_loop_state in H4.
  destruct H4 as [_ [fuel [[Ht0 Htx] [_ [_ Heq]]]]].
  assert (Hrev: reverse_digits_loop fuel t r = r).
  { destruct fuel; simpl; [reflexivity|].
    rewrite Z.gtb_ltb.
    destruct (t <? 0); lia. }
  split_pure_spatial; [cancel emp|].
  rewrite <- Heq in Hrev.
  rewrite H0 in Hrev.
  rewrite Hrev.
  rewrite Z.eqb_neq by lia.
  auto.
Qed.

Lemma proof_of_p107_even_odd_palindrome_safety_wit_7 : p107_even_odd_palindrome_safety_wit_7.
Proof.
  pre_process.
  unfold pal_count_prefix in H8.
  destruct H8 as [_ [_ Hodd]].
  assert (forall k : nat, 0 <= count_odd_pal_upto_nat k <= Z.of_nat k) as Hbound.
  { intro k. induction k; simpl.
    - lia.
    - destruct IHk as [IHlo IHhi].
      destruct (andb (is_palindrome (Z.of_nat (S k))) (negb (is_even (Z.of_nat (S k))))) eqn:?; lia. }
  entailer!.
  unfold count_odd_pal_upto in Hodd.
    specialize (Hbound (Z.to_nat (i - 1))).
    rewrite <- Hodd in Hbound.
    assert (0 <= i - 1) by lia.
    rewrite Z2Nat.id in Hbound by lia.
    lia.
Qed.

Lemma proof_of_p107_even_odd_palindrome_safety_wit_23 : p107_even_odd_palindrome_safety_wit_23.
Proof.
  pre_process.
  unfold pal_count_prefix in H11.
  destruct H11 as [_ [Heven _]].
  assert (forall k : nat, 0 <= count_even_pal_upto_nat k <= Z.of_nat k) as Hbound.
  { intro k. induction k; simpl.
    - lia.
    - destruct IHk as [IHlo IHhi].
      destruct (andb (is_palindrome (Z.of_nat (S k))) (is_even (Z.of_nat (S k)))) eqn:?; lia. }
  entailer!.
  unfold count_even_pal_upto in Heven.
    specialize (Hbound (Z.to_nat (i - 1))).
    rewrite <- Heven in Hbound.
    assert (0 <= i - 1) by lia.
    rewrite Z2Nat.id in Hbound by lia.
    lia.
Qed.

Lemma proof_of_p107_even_odd_palindrome_entail_wit_1 : p107_even_odd_palindrome_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (((&( "n"))) # Int |-> n_pre).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "data")) # Ptr |->_).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "size")) # Int |->_).
  - repeat split; try lia.
    unfold pal_count_prefix, count_even_pal_upto, count_odd_pal_upto.
    split; [lia|split]; reflexivity.
Qed.

Lemma proof_of_p107_even_odd_palindrome_entail_wit_3_1 : p107_even_odd_palindrome_entail_wit_3_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel ((&((out_addr_v) # "<anonymous struct>" ->ₛ "data")) # Ptr |->_).
    cancel ((&((out_addr_v) # "<anonymous struct>" ->ₛ "size")) # Int |->_).
  - repeat split; try lia.
    unfold pal_count_prefix in H11 |- *.
    destruct H11 as [Hrange [Heven Hodd]].
    split; [lia|split].
    + unfold count_even_pal_upto.
      rewrite Z2Nat.inj_add by lia.
      simpl.
      unfold count_even_pal_upto in Heven.
      replace (i + 1 - 1) with i by lia.
      rewrite Heven.
      destruct (andb (is_palindrome i) (is_even i)) eqn:Hi; [|lia].
      apply andb_true_iff in Hi as [_ He].
      apply Z.eqb_eq in He.
      lia.
    + replace (i + 1 - 1) with i by lia.
      unfold count_odd_pal_upto.
      rewrite Z2Nat.inj_add by lia.
      simpl.
      rewrite Hodd.
      destruct (andb (is_palindrome i) (negb (is_even i))) eqn:Hi; lia.
Qed.

Lemma proof_of_p107_even_odd_palindrome_entail_wit_3_2 : p107_even_odd_palindrome_entail_wit_3_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel ((&((out_addr_v) # "<anonymous struct>" ->ₛ "data")) # Ptr |->_).
    cancel ((&((out_addr_v) # "<anonymous struct>" ->ₛ "size")) # Int |->_).
  - repeat split; try lia.
    unfold pal_count_prefix in H9 |- *.
    destruct H9 as [Hrange [Heven Hodd]].
    split; [lia|split].
    + replace (i + 1 - 1) with i by lia.
      unfold count_even_pal_upto.
      rewrite Z2Nat.inj_add by lia.
      simpl.
      rewrite Heven.
      rewrite H1.
      reflexivity.
    + replace (i + 1 - 1) with i by lia.
      unfold count_odd_pal_upto.
      rewrite Z2Nat.inj_add by lia.
      simpl.
      rewrite Hodd.
      rewrite H1.
      reflexivity.
Qed.

Lemma proof_of_p107_even_odd_palindrome_entail_wit_3_3 : p107_even_odd_palindrome_entail_wit_3_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel ((&((out_addr_v) # "<anonymous struct>" ->ₛ "data")) # Ptr |->_).
    cancel ((&((out_addr_v) # "<anonymous struct>" ->ₛ "size")) # Int |->_).
  - repeat split; try lia.
    unfold pal_count_prefix in H11 |- *.
    destruct H11 as [Hrange [Heven Hodd]].
    split; [lia|split].
    + replace (i + 1 - 1) with i by lia.
      unfold count_even_pal_upto.
      rewrite Z2Nat.inj_add by lia.
      simpl.
      rewrite Heven.
      rewrite H1.
      reflexivity.
    + replace (i + 1 - 1) with i by lia.
      unfold count_odd_pal_upto.
      rewrite Z2Nat.inj_add by lia.
      simpl.
      rewrite Hodd.
      destruct (andb (is_palindrome i) (negb (is_even i))) eqn:Hi; [|reflexivity].
      apply andb_true_iff in Hi as [_ Hoddcase].
      apply negb_true_iff in Hoddcase.
      apply Z.eqb_neq in Hoddcase.
      lia.
Qed.

Lemma proof_of_p107_even_odd_palindrome_entail_wit_3_4 : p107_even_odd_palindrome_entail_wit_3_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel ((&((out_addr_v) # "<anonymous struct>" ->ₛ "data")) # Ptr |->_).
    cancel ((&((out_addr_v) # "<anonymous struct>" ->ₛ "size")) # Int |->_).
  - repeat split; try lia.
    unfold pal_count_prefix in H11 |- *.
    destruct H11 as [Hrange [Heven Hodd]].
    split; [lia|split].
    + replace (i + 1 - 1) with i by lia.
      unfold count_even_pal_upto.
      rewrite Z2Nat.inj_add by lia.
      simpl.
      rewrite Heven.
      rewrite H4.
      reflexivity.
    + replace (i + 1 - 1) with i by lia.
      unfold count_odd_pal_upto.
      rewrite Z2Nat.inj_add by lia.
      simpl.
      rewrite Hodd.
      destruct (andb (is_palindrome i) (negb (is_even i))) eqn:Hi; [|lia].
      reflexivity.
Qed.

Lemma proof_of_p107_even_odd_palindrome_return_wit_1 : p107_even_odd_palindrome_return_wit_1.
Proof.
  pre_process.
  Exists (cons num2 (cons num1 nil)), 2, retval.
  split_pure_spatial.
  - cancel (((retval + (1 * sizeof(INT)))) # Int |-> num1).
    cancel (((retval + (0 * sizeof(INT)))) # Int |-> num2).
    cancel ((&((out_addr_v) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval).
    cancel ((&((out_addr_v) # "<anonymous struct>" ->ₛ "size")) # Int |-> 2).
  - repeat split; try lia.
    + reflexivity.
    + unfold problem_107_spec.
      unfold pal_count_prefix in H6.
      destruct H6 as [_ [Heven Hodd]].
      replace (i - 1) with n0 in * by lia.
      subst.
      reflexivity.
Qed.

Lemma proof_of_p107_even_odd_palindrome_partial_solve_wit_2_aux : p107_even_odd_palindrome_partial_solve_wit_2_aux.
Proof.
  pre_process.
  split_pure_spatial; [cancel ((&((out_addr_v) # "<anonymous struct>" ->ₛ "data")) # Ptr |->_); cancel ((&((out_addr_v) # "<anonymous struct>" ->ₛ "size")) # Int |->_)|].
  repeat split; try lia.
Qed.

Lemma proof_of_p107_even_odd_palindrome_partial_solve_wit_3_aux : p107_even_odd_palindrome_partial_solve_wit_3_aux.
Proof.
  pre_process.
  split_pure_spatial; [cancel ((&((out_addr_v) # "<anonymous struct>" ->ₛ "data")) # Ptr |->_); cancel ((&((out_addr_v) # "<anonymous struct>" ->ₛ "size")) # Int |->_)|].
  repeat split; try lia.
Qed.

Lemma proof_of_p107_even_odd_palindrome_partial_solve_wit_4_aux : p107_even_odd_palindrome_partial_solve_wit_4_aux.
Proof.
  pre_process.
  split_pure_spatial; [cancel ((&((out_addr_v) # "<anonymous struct>" ->ₛ "data")) # Ptr |->_); cancel ((&((out_addr_v) # "<anonymous struct>" ->ₛ "size")) # Int |->_)|].
  repeat split; try lia.
Qed.

Lemma proof_of_p107_even_odd_palindrome_partial_solve_wit_5_aux : p107_even_odd_palindrome_partial_solve_wit_5_aux.
Proof.
  pre_process.
  split_pure_spatial; [cancel ((&((out_addr_v) # "<anonymous struct>" ->ₛ "data")) # Ptr |->_); cancel ((&((out_addr_v) # "<anonymous struct>" ->ₛ "size")) # Int |->_)|].
  repeat split; try lia.
Qed.

Lemma proof_of_p107_even_odd_palindrome_partial_solve_wit_6_aux : p107_even_odd_palindrome_partial_solve_wit_6_aux.
Proof.
  pre_process.
  split_pure_spatial; [cancel ((&((out_addr_v) # "<anonymous struct>" ->ₛ "data")) # Ptr |->_); cancel ((&((out_addr_v) # "<anonymous struct>" ->ₛ "size")) # Int |->_)|].
  repeat split; try lia.
Qed.
