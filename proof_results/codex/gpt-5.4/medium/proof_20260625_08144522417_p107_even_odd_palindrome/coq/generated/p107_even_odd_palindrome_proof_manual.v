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
From SimpleC.EE.CAV.proof_20260625_08144522417_p107_even_odd_palindrome Require Import p107_even_odd_palindrome_goal.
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
  destruct H2 as [[Hxlo Hxhi] [fuel [[Htlo Htx] [Hfuel [Htbound Hrev]]]]].
  destruct Hfuel as [[Hfuel Hr] | [[Hfuel Hr] | [[Hfuel Hr] | [[Hfuel Hr] | [Hfuel Hr]]]]].
  - subst fuel r.
    entailer!.
    + assert (Hmod : 0 <= t mod 10 < 10) by (apply Z.mod_pos_bound; lia).
      assert (0 <= 0 * 10 + t mod 10) by nia.
      lia.
    + assert (Hmod : 0 <= t mod 10 < 10) by (apply Z.mod_pos_bound; lia).
      assert (0 * 10 + t mod 10 < 10) by nia.
      lia.
  - subst fuel.
    entailer!.
    + assert (Hmod : 0 <= t mod 10 < 10) by (apply Z.mod_pos_bound; lia).
      assert (0 <= r * 10 + t mod 10) by nia.
      lia.
    + assert (Hmod : 0 <= t mod 10 < 10) by (apply Z.mod_pos_bound; lia).
      assert (r * 10 + t mod 10 <= 99) by nia.
      lia.
  - subst fuel.
    entailer!.
    + assert (Hmod : 0 <= t mod 10 < 10) by (apply Z.mod_pos_bound; lia).
      assert (0 <= r * 10 + t mod 10) by nia.
      lia.
    + assert (Hmod : 0 <= t mod 10 < 10) by (apply Z.mod_pos_bound; lia).
      assert (r * 10 + t mod 10 <= 999) by nia.
      lia.
  - subst fuel.
    entailer!.
    + assert (Hmod : 0 <= t mod 10 < 10) by (apply Z.mod_pos_bound; lia).
      assert (0 <= r * 10 + t mod 10) by nia.
      lia.
    + assert (Hmod : 0 <= t mod 10 < 10) by (apply Z.mod_pos_bound; lia).
      assert (r * 10 + t mod 10 <= 9999) by nia.
      lia.
  - subst fuel.
    entailer!.
    + lia.
    + lia.
Qed.

Lemma proof_of_is_pal_safety_wit_5 : is_pal_safety_wit_5.
Proof.
  pre_process.
  unfold pal_reverse_loop_state in H2.
  destruct H2 as [[Hxlo Hxhi] [fuel [[Htlo Htx] [Hfuel [Htbound Hrev]]]]].
  destruct Hfuel as [[Hfuel Hr] | [[Hfuel Hr] | [[Hfuel Hr] | [[Hfuel Hr] | [Hfuel Hr]]]]].
  - subst fuel r.
    entailer!; lia.
  - subst fuel.
    entailer!; lia.
  - subst fuel.
    entailer!; lia.
  - subst fuel.
    entailer!; lia.
  - subst fuel.
    entailer!; lia.
Qed.

Lemma proof_of_is_pal_entail_wit_1 : is_pal_entail_wit_1.
Proof.
  pre_process.
  subst x_pre.
  unfold pal_reverse_loop_state.
  entailer!.
  exists 4%nat.
  split; [lia|].
  split.
  - left. split; reflexivity.
  - split.
    + change (10 ^ Z.of_nat 4) with 10000.
      lia.
    + simpl.
      rewrite Z.gtb_lt by lia.
      reflexivity.
Qed.

Lemma proof_of_is_pal_entail_wit_2 : is_pal_entail_wit_2.
Proof.
  pre_process.
  unfold pal_reverse_loop_state in H2.
  destruct H2 as [[Hxlo Hxhi] [fuel [[Htlo Htx] [Hfuel [Htbound Hrev]]]]].
  unfold pal_reverse_loop_state.
  entailer!.
  destruct Hfuel as [[Hf Hr] | [[Hf Hr] | [[Hf Hr] | [[Hf Hr] | [Hf Hr]]]]; subst fuel.
  - exists 3%nat.
    split; [split; [lia|lia]|].
    split.
    + right; left; split; [reflexivity|lia].
    + split.
      * change (10 ^ Z.of_nat 3) with 1000.
        nia.
      * simpl in Hrev.
        rewrite Z.gtb_lt in Hrev by lia.
        exact Hrev.
  - exists 2%nat.
    split; [split; [lia|lia]|].
    split.
    + right; right; left; split; [reflexivity|lia].
    + split.
      * change (10 ^ Z.of_nat 2) with 100.
        nia.
      * simpl in Hrev.
        rewrite Z.gtb_lt in Hrev by lia.
        exact Hrev.
  - exists 1%nat.
    split; [split; [lia|lia]|].
    split.
    + right; right; right; left; split; [reflexivity|lia].
    + split.
      * change (10 ^ Z.of_nat 1) with 10.
        nia.
      * simpl in Hrev.
        rewrite Z.gtb_lt in Hrev by lia.
        exact Hrev.
  - exists 0%nat.
    split; [split; [lia|lia]|].
    split.
    + right; right; right; right; split; [reflexivity|lia].
    + split.
      * change (10 ^ Z.of_nat 0) with 1.
        nia.
      * simpl in Hrev.
        rewrite Z.gtb_lt in Hrev by lia.
        exact Hrev.
  - change (10 ^ Z.of_nat 0) with 1 in Htbound.
    lia.
Qed.

Lemma proof_of_is_pal_return_wit_1 : is_pal_return_wit_1.
Proof.
  pre_process.
  unfold is_pal_model, is_palindrome.
  rewrite Z.leb_gt by lia.
  unfold pal_reverse_loop_state in H3.
  destruct H3 as [_ [fuel [[Htlo Htx] [_ [Htbound Hrev]]]]].
  assert (t = 0) by lia; subst t.
  destruct fuel; simpl in Hrev; rewrite Z.gtb_lt in Hrev by lia.
  rewrite Hrev.
  rewrite Z.eqb_eq.
  auto.
Qed.

Lemma proof_of_is_pal_return_wit_2 : is_pal_return_wit_2.
Proof.
  pre_process.
  unfold is_pal_model, is_palindrome.
  rewrite Z.leb_gt by lia.
  unfold pal_reverse_loop_state in H3.
  destruct H3 as [_ [fuel [[Htlo Htx] [_ [Htbound Hrev]]]]].
  assert (t = 0) by lia; subst t.
  destruct fuel; simpl in Hrev; rewrite Z.gtb_lt in Hrev by lia.
  rewrite Hrev.
  rewrite Z.eqb_neq.
  auto.
Qed.

Lemma proof_of_p107_even_odd_palindrome_safety_wit_7 : p107_even_odd_palindrome_safety_wit_7.
Proof.
  pre_process.
  unfold pal_count_prefix in H10.
  destruct H10 as [_ [_ Hnum1]].
  subst num1.
  unfold count_odd_pal_upto.
  split_pures.
  induction (Z.to_nat (i - 1)); simpl; lia.
Qed.

Lemma proof_of_p107_even_odd_palindrome_safety_wit_23 : p107_even_odd_palindrome_safety_wit_23.
Proof.
  pre_process.
  unfold pal_count_prefix in H13.
  destruct H13 as [_ [Hnum2 _]].
  subst num2.
  unfold count_even_pal_upto.
  split_pures.
  induction (Z.to_nat (i - 1)); simpl; lia.
Qed.

Lemma proof_of_p107_even_odd_palindrome_entail_wit_1 : p107_even_odd_palindrome_entail_wit_1.
Proof.
  pre_process.
  unfold pal_count_prefix, count_even_pal_upto, count_odd_pal_upto.
  split_pure_spatial.
  - cancel ((( &( "n" ) )) # Int  |-> n0).
    cancel ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_).
    cancel ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_).
  - split_pures; simpl; lia.
Qed.

Lemma proof_of_p107_even_odd_palindrome_entail_wit_3_1 : p107_even_odd_palindrome_entail_wit_3_1.
Proof.
  pre_process.
  unfold pal_count_prefix in H13.
  destruct H13 as [[Hklo Hkhi] [Hnum2 Hnum1]].
  split_pure_spatial.
  - cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_).
  - split_pures.
    + exact H8.
    + exact H9.
    + exact H10.
    + lia.
    + lia.
    + subst num1 num2.
      unfold count_even_pal_upto, count_odd_pal_upto.
      assert (Hi_nat : Z.to_nat i = S (Z.to_nat (i - 1))).
      { rewrite <- Z2Nat.inj_add by lia. simpl. lia. }
      rewrite Hi_nat; simpl.
      unfold is_pal_model in H2.
      destruct (is_palindrome i) eqn:Hpal; simpl in H2; try lia.
      unfold is_even.
      rewrite Z.eqb_eq by lia.
      split; [lia|reflexivity].
Qed.

Lemma proof_of_p107_even_odd_palindrome_entail_wit_3_2 : p107_even_odd_palindrome_entail_wit_3_2.
Proof.
  pre_process.
  unfold pal_count_prefix in H11.
  destruct H11 as [[Hklo Hkhi] [Hnum2 Hnum1]].
  split_pure_spatial.
  - cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_).
  - split_pures.
    + exact H6.
    + exact H7.
    + exact H8.
    + lia.
    + lia.
    + subst num1 num2.
      unfold count_even_pal_upto, count_odd_pal_upto.
      assert (Hi_nat : Z.to_nat i = S (Z.to_nat (i - 1))).
      { rewrite <- Z2Nat.inj_add by lia. simpl. lia. }
      rewrite Hi_nat; simpl.
      unfold is_pal_model in H1, H3.
      destruct (is_palindrome i) eqn:Hpal; simpl in H1, H3; try lia; reflexivity.
Qed.

Lemma proof_of_p107_even_odd_palindrome_entail_wit_3_3 : p107_even_odd_palindrome_entail_wit_3_3.
Proof.
  pre_process.
  assert (0 <= i mod 2 < 2) by (apply Z_mod_lt; lia).
  lia.
Qed.

Lemma proof_of_p107_even_odd_palindrome_entail_wit_3_4 : p107_even_odd_palindrome_entail_wit_3_4.
Proof.
  pre_process.
  unfold pal_count_prefix in H13.
  destruct H13 as [[Hklo Hkhi] [Hnum2 Hnum1]].
  split_pure_spatial.
  - cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |->_).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |->_).
  - split_pures.
    + exact H8.
    + exact H9.
    + exact H10.
    + lia.
    + lia.
    + subst num1 num2.
      unfold count_even_pal_upto, count_odd_pal_upto.
      assert (Hi_nat : Z.to_nat i = S (Z.to_nat (i - 1))).
      { rewrite <- Z2Nat.inj_add by lia. simpl. lia. }
      rewrite Hi_nat; simpl.
      unfold is_pal_model in H2.
      destruct (is_palindrome i) eqn:Hpal; simpl in H2; try lia.
      unfold is_even.
      rewrite Z.eqb_neq by lia.
      split; [reflexivity|lia].
Qed.

Lemma proof_of_p107_even_odd_palindrome_return_wit_1 : p107_even_odd_palindrome_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = n0 + 1) by lia.
  subst i.
  unfold pal_count_prefix in H8.
  destruct H8 as [[_ Hkhi] [Hnum2 Hnum1]].
  Exists (num2 :: num1 :: nil).
  Exists 2.
  Exists retval.
  split_pure_spatial.
  - rewrite (IntArray.full_split_to_full retval 1 2 (num2 :: nil) (num1 :: nil)) by lia.
    simpl.
    cancel (((retval + (1 * sizeof(INT) ) )) # Int  |-> num1).
    cancel (((retval + (0 * sizeof(INT) ) )) # Int  |-> num2).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2).
  - subst num1 num2.
    split_pures.
    + exact H2.
    + lia.
    + reflexivity.
    + reflexivity.
    + unfold problem_107_spec, count_even_pal_upto, count_odd_pal_upto.
      replace (n0 + 1 - 1) with n0 in Hkhi by lia.
      rewrite Hkhi.
      reflexivity.
Qed.
