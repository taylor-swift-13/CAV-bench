Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260709_15390319243_p107_even_odd_palindrome Require Import p107_even_odd_palindrome_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
From SimpleC.EE.CAV.verify_20260709_15390319243_p107_even_odd_palindrome Require Import p107_even_odd_palindrome_spec.
Local Open Scope sac.

Lemma proof_of_is_pal_safety_wit_3 : is_pal_safety_wit_3.
Proof.
  pre_process.
  split_pures.
  all: dump_pre_spatial;
    unfold pal_reverse_loop_state in H2;
    destruct H2 as [_ [fuel [[Ht0 Htx] [Hcase [Hpow Heq]]]]];
    assert (Hrem : 0 <= t % 10 < 10) by
      (rewrite Z.rem_mod_nonneg by lia; apply Z.mod_pos_bound; lia);
    destruct Hcase as [[Hfuel Hr] | [[Hfuel Hr] | [[Hfuel Hr] | [[Hfuel Hr] | [Hfuel Hr]]]]];
    subst fuel; simpl in Hpow, Heq; lia.
Qed.

Lemma proof_of_is_pal_safety_wit_5 : is_pal_safety_wit_5.
Proof.
  pre_process.
  split_pures.
  all: dump_pre_spatial;
    unfold pal_reverse_loop_state in H2;
    destruct H2 as [_ [fuel [[Ht0 Htx] [Hcase [Hpow Heq]]]]];
    destruct Hcase as [[Hfuel Hr] | [[Hfuel Hr] | [[Hfuel Hr] | [[Hfuel Hr] | [Hfuel Hr]]]]];
    subst fuel; simpl in Hpow, Heq; lia.
Qed.

Lemma proof_of_is_pal_entail_wit_1 : is_pal_entail_wit_1.
Proof.
  pre_process.
  subst.
  split_pure_spatial.
  - cancel ((( &( "x" ) )) # Int |-> x0).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold pal_reverse_loop_state.
      split; [lia |].
      exists 4%nat.
      split.
      * lia.
      * split.
        -- left. split; reflexivity.
        -- split.
           ++ lia.
           ++ reflexivity.
Qed.

Lemma proof_of_is_pal_entail_wit_2 : is_pal_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold pal_reverse_loop_state in *.
      destruct H2 as [Hx [fuel [[Ht0 Htx] [Hcase [Hpow Heq]]]]].
      assert (Hrem : 0 <= t % 10 < 10) by
        (rewrite Z.rem_mod_nonneg by lia; apply Z.mod_pos_bound; lia).
      destruct Hcase as [[Hfuel Hr] | [[Hfuel Hr] | [[Hfuel Hr] | [[Hfuel Hr] | [Hfuel Hr]]]]].
      * subst fuel. simpl in Hpow, Heq.
        assert (Htgtb : (t >? 0) = true) by (apply Z.gtb_lt; lia).
        rewrite Htgtb in Heq.
        split; [exact Hx |].
        exists 3%nat.
        split.
        -- split.
           ++ apply Z.quot_pos; lia.
           ++ assert (Htq_le : t ÷ 10 <= t) by (apply Z.quot_le_upper_bound; lia).
              lia.
        -- split.
           ++ right; left. split; [reflexivity | lia].
           ++ split.
              ** apply Z.quot_lt_upper_bound; lia.
              ** rewrite Z.quot_div_nonneg by lia.
                 rewrite Z.rem_mod_nonneg by lia.
                 exact Heq.
      * subst fuel. simpl in Hpow, Heq.
        assert (Htgtb : (t >? 0) = true) by (apply Z.gtb_lt; lia).
        rewrite Htgtb in Heq.
        split; [exact Hx |].
        exists 2%nat.
        split.
        -- split.
           ++ apply Z.quot_pos; lia.
           ++ assert (Htq_le : t ÷ 10 <= t) by (apply Z.quot_le_upper_bound; lia).
              lia.
        -- split.
           ++ right; right; left. split; [reflexivity | lia].
           ++ split.
              ** apply Z.quot_lt_upper_bound; lia.
              ** rewrite Z.quot_div_nonneg by lia.
                 rewrite Z.rem_mod_nonneg by lia.
                 exact Heq.
      * subst fuel. simpl in Hpow, Heq.
        assert (Htgtb : (t >? 0) = true) by (apply Z.gtb_lt; lia).
        rewrite Htgtb in Heq.
        split; [exact Hx |].
        exists 1%nat.
        split.
        -- split.
           ++ apply Z.quot_pos; lia.
           ++ assert (Htq_le : t ÷ 10 <= t) by (apply Z.quot_le_upper_bound; lia).
              lia.
        -- split.
           ++ right; right; right; left. split; [reflexivity | lia].
           ++ split.
              ** apply Z.quot_lt_upper_bound; lia.
              ** rewrite Z.quot_div_nonneg by lia.
                 rewrite Z.rem_mod_nonneg by lia.
                 exact Heq.
      * subst fuel. simpl in Hpow, Heq.
        assert (Htgtb : (t >? 0) = true) by (apply Z.gtb_lt; lia).
        rewrite Htgtb in Heq.
        split; [exact Hx |].
        exists 0%nat.
        split.
        -- split.
           ++ apply Z.quot_pos; lia.
           ++ assert (Htq_le : t ÷ 10 <= t) by (apply Z.quot_le_upper_bound; lia).
              lia.
        -- split.
           ++ right; right; right; right. split; [reflexivity | lia].
           ++ split.
              ** apply Z.quot_lt_upper_bound; lia.
              ** rewrite Z.quot_div_nonneg by lia.
                 rewrite Z.rem_mod_nonneg by lia.
                 exact Heq.
      * subst fuel. simpl in Hpow. lia.
Qed.

Lemma proof_of_is_pal_entail_wit_3 : is_pal_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold pal_reverse_loop_state in *.
      repeat match goal with
      | H : _ /\ _ |- _ => destruct H
      | H : exists _, _ |- _ => destruct H
      end.
      lia.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_is_pal_return_wit_1 : is_pal_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold is_pal_model, is_palindrome in *.
    repeat match goal with
    | H : pal_reverse_loop_state _ _ _ |- _ =>
        unfold pal_reverse_loop_state in H;
        destruct H as [_ [fuel [[Ht0 Htx] [Hcase [Hpow Heq]]]]]
    end.
    subst t.
    assert (Hxpos : (x0 <=? 0) = false) by (apply Z.leb_gt; lia).
    destruct fuel; simpl in Heq.
    all: rewrite Hxpos.
    all: match goal with
         | Hreq : ?rv = x0 |- _ =>
             rewrite Hreq in Heq;
             rewrite Heq
         end.
    all: rewrite Z.eqb_refl.
    all: reflexivity.
Qed.

Lemma proof_of_is_pal_return_wit_2 : is_pal_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold is_pal_model, is_palindrome in *.
    repeat match goal with
    | H : pal_reverse_loop_state _ _ _ |- _ =>
        unfold pal_reverse_loop_state in H;
        destruct H as [_ [fuel [[Ht0 Htx] [Hcase [Hpow Heq]]]]]
    end.
    subst t.
    assert (Hxpos : (x0 <=? 0) = false) by (apply Z.leb_gt; lia).
    destruct fuel; simpl in Heq.
    all: rewrite Hxpos.
    all: match goal with
         | Hneq : ?rv <> x0 |- _ =>
             rewrite Heq in Hneq;
             apply Z.eqb_neq in Hneq;
             rewrite Hneq
         end.
    all: reflexivity.
Qed.

Lemma proof_of_p107_even_odd_palindrome_entail_wit_1 : p107_even_odd_palindrome_entail_wit_1.
Proof.
  pre_process.
  subst.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold pal_count_prefix, count_even_pal_upto, count_odd_pal_upto.
    simpl.
    repeat split; try lia; reflexivity.
Qed.

Lemma proof_of_p107_even_odd_palindrome_entail_wit_3_1 : p107_even_odd_palindrome_entail_wit_3_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    repeat match goal with
    | H : pal_count_prefix _ _ _ _ |- _ =>
        unfold pal_count_prefix in H;
        destruct H as [Hprefix [Heven_count Hodd_count]]
    end.
    assert (Hnat_i : Z.to_nat i = S (Z.to_nat (i - 1))).
    {
      replace i with ((i - 1) + 1) by lia.
      rewrite Z2Nat.inj_add by lia.
      simpl.
      lia.
    }
    assert (Heven_step :
      count_even_pal_upto i =
      count_even_pal_upto (i - 1) +
      if andb (is_palindrome i) (is_even i) then 1 else 0).
    {
      unfold count_even_pal_upto.
      rewrite Hnat_i.
      simpl.
      replace (Z.of_nat (S (Z.to_nat (i - 1)))) with i.
      - reflexivity.
      - rewrite Nat2Z.inj_succ.
        rewrite Z2Nat.id by lia.
        lia.
    }
    assert (Hodd_step :
      count_odd_pal_upto i =
      count_odd_pal_upto (i - 1) +
      if andb (is_palindrome i) (negb (is_even i)) then 1 else 0).
    {
      unfold count_odd_pal_upto.
      rewrite Hnat_i.
      simpl.
      replace (Z.of_nat (S (Z.to_nat (i - 1)))) with i.
      - reflexivity.
      - rewrite Nat2Z.inj_succ.
        rewrite Z2Nat.id by lia.
        lia.
    }
    assert (Hpal : is_palindrome i = true).
    {
      match goal with
      | Hnz : ?ret <> 0, Heq : ?ret = is_pal_model i |- _ =>
          unfold is_pal_model in Heq;
          destruct (is_palindrome i) eqn:Hpal_bool; simpl in Heq;
            [exact Hpal_bool | lia]
      end
    }
    assert (Heven : is_even i = true).
    {
      unfold is_even.
      apply Z.eqb_eq.
      match goal with
      | Hmod : i % 2 = 0 |- _ =>
          rewrite Z.rem_mod_nonneg in Hmod by lia;
          exact Hmod
      end
    }
    unfold pal_count_prefix.
    repeat split; try lia.
    + rewrite Heven_step, Heven_count, Hpal, Heven.
      simpl.
      lia.
    + rewrite Hodd_step, Hodd_count, Hpal, Heven.
      simpl.
      lia.
Qed.

Lemma proof_of_p107_even_odd_palindrome_entail_wit_3_2 : p107_even_odd_palindrome_entail_wit_3_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    repeat match goal with
    | H : pal_count_prefix _ _ _ _ |- _ =>
        unfold pal_count_prefix in H;
        destruct H as [Hprefix [Heven_count Hodd_count]]
    end.
    assert (Hnat_i : Z.to_nat i = S (Z.to_nat (i - 1))).
    {
      replace i with ((i - 1) + 1) by lia.
      rewrite Z2Nat.inj_add by lia.
      simpl.
      lia.
    }
    assert (Heven_step :
      count_even_pal_upto i =
      count_even_pal_upto (i - 1) +
      if andb (is_palindrome i) (is_even i) then 1 else 0).
    {
      unfold count_even_pal_upto.
      rewrite Hnat_i.
      simpl.
      replace (Z.of_nat (S (Z.to_nat (i - 1)))) with i.
      - reflexivity.
      - rewrite Nat2Z.inj_succ.
        rewrite Z2Nat.id by lia.
        lia.
    }
    assert (Hodd_step :
      count_odd_pal_upto i =
      count_odd_pal_upto (i - 1) +
      if andb (is_palindrome i) (negb (is_even i)) then 1 else 0).
    {
      unfold count_odd_pal_upto.
      rewrite Hnat_i.
      simpl.
      replace (Z.of_nat (S (Z.to_nat (i - 1)))) with i.
      - reflexivity.
      - rewrite Nat2Z.inj_succ.
        rewrite Z2Nat.id by lia.
        lia.
    }
    assert (Hpal : is_palindrome i = false).
    {
      match goal with
      | Hzero : ?ret = 0, Heq : ?ret = is_pal_model i |- _ =>
          unfold is_pal_model in Heq;
          destruct (is_palindrome i) eqn:Hpal_bool; simpl in Heq;
            [lia | exact Hpal_bool]
      end
    }
    unfold pal_count_prefix.
    repeat split; try lia.
    + rewrite Heven_step, Heven_count, Hpal.
      simpl.
      lia.
    + rewrite Hodd_step, Hodd_count, Hpal.
      simpl.
      lia.
Qed.

Lemma proof_of_p107_even_odd_palindrome_entail_wit_3_3 : p107_even_odd_palindrome_entail_wit_3_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    exfalso.
    assert (Hrange : 0 <= i % 2 < 2).
    {
      rewrite Z.rem_mod_nonneg by lia.
      apply Z.mod_pos_bound.
      lia.
    }
    lia.
Qed.

Lemma proof_of_p107_even_odd_palindrome_entail_wit_3_4 : p107_even_odd_palindrome_entail_wit_3_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    repeat match goal with
    | H : pal_count_prefix _ _ _ _ |- _ =>
        unfold pal_count_prefix in H;
        destruct H as [Hprefix [Heven_count Hodd_count]]
    end.
    assert (Hnat_i : Z.to_nat i = S (Z.to_nat (i - 1))).
    {
      replace i with ((i - 1) + 1) by lia.
      rewrite Z2Nat.inj_add by lia.
      simpl.
      lia.
    }
    assert (Heven_step :
      count_even_pal_upto i =
      count_even_pal_upto (i - 1) +
      if andb (is_palindrome i) (is_even i) then 1 else 0).
    {
      unfold count_even_pal_upto.
      rewrite Hnat_i.
      simpl.
      replace (Z.of_nat (S (Z.to_nat (i - 1)))) with i.
      - reflexivity.
      - rewrite Nat2Z.inj_succ.
        rewrite Z2Nat.id by lia.
        lia.
    }
    assert (Hodd_step :
      count_odd_pal_upto i =
      count_odd_pal_upto (i - 1) +
      if andb (is_palindrome i) (negb (is_even i)) then 1 else 0).
    {
      unfold count_odd_pal_upto.
      rewrite Hnat_i.
      simpl.
      replace (Z.of_nat (S (Z.to_nat (i - 1)))) with i.
      - reflexivity.
      - rewrite Nat2Z.inj_succ.
        rewrite Z2Nat.id by lia.
        lia.
    }
    assert (Hpal : is_palindrome i = true).
    {
      match goal with
      | Hnz : ?ret <> 0, Heq : ?ret = is_pal_model i |- _ =>
          unfold is_pal_model in Heq;
          destruct (is_palindrome i) eqn:Hpal_bool; simpl in Heq;
            [exact Hpal_bool | lia]
      end
    }
    assert (Hodd : is_even i = false).
    {
      unfold is_even.
      apply Z.eqb_neq.
      match goal with
      | Hmod : i % 2 = 1 |- _ =>
          rewrite Z.rem_mod_nonneg in Hmod by lia;
          lia
      end
    }
    unfold pal_count_prefix.
    repeat split; try lia.
    + rewrite Heven_step, Heven_count, Hpal, Hodd.
      simpl.
      lia.
    + rewrite Hodd_step, Hodd_count, Hpal, Hodd.
      simpl.
      lia.
Qed.

Lemma proof_of_p107_even_odd_palindrome_entail_wit_4 : p107_even_odd_palindrome_entail_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    repeat match goal with
    | H : pal_count_prefix _ _ _ _ |- _ =>
        unfold pal_count_prefix in H;
        destruct H as [Hprefix [Heven_count Hodd_count]]
    end.
    assert (Hi : i = n0 + 1) by lia.
    subst i.
    unfold pal_count_prefix.
    repeat split; try lia; assumption.
Qed.

Lemma proof_of_p107_even_odd_palindrome_return_wit_1 : p107_even_odd_palindrome_return_wit_1.
Proof.
  pre_process.
  Exists [num2; num1].
  Exists 2.
  Exists retval.
  split_pure_spatial.
  - cancel (IntArray.full retval 2 [num2; num1]).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> 2).
  - dump_pre_spatial.
    repeat match goal with
    | H : pal_count_prefix _ _ _ _ |- _ =>
        unfold pal_count_prefix in H;
        destruct H as [Hprefix [Heven_count Hodd_count]]
    end.
    unfold problem_107_spec.
    repeat split; try lia.
    + simpl. reflexivity.
    + rewrite Heven_count, Hodd_count.
      reflexivity.
Qed.
