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
From SimpleC.EE.CAV.verify_20260710_1206502935_p146_specialFilter Require Import p146_specialFilter_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p146_specialFilter.
Local Open Scope sac.

Lemma proof_of_p146_specialFilter_entail_wit_1 : p146_specialFilter_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full nums_pre nums_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold special_filter_prefix.
      simpl.
      split; [lia | reflexivity].
Qed.

Lemma proof_of_p146_specialFilter_entail_wit_2 : p146_specialFilter_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full nums_pre nums_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold first_digit_state, first_digit_value.
      exists (Z.to_nat (Znth i input_l 0)).
      split.
      * lia.
      * split.
        -- replace (Z.of_nat (Z.to_nat (Znth i input_l 0))) with (Znth i input_l 0) by lia.
           apply Z.pow_gt_lin_r; lia.
        -- reflexivity.
Qed.

Lemma proof_of_p146_specialFilter_entail_wit_3 : p146_specialFilter_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full nums_pre nums_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      apply Z.quot_pos; lia.
    + dump_pre_spatial.
      apply Z.quot_le_upper_bound; lia.
    + dump_pre_spatial.
      match goal with
      | Hstate: first_digit_state ?orig first |- _ =>
          unfold first_digit_state, first_digit_value in Hstate |- *;
          destruct Hstate as [fuel [[Hfirst_lo Hfirst_hi] [Hpow Heq]]];
          destruct fuel as [|fuel]
      end.
      * simpl in Hpow. lia.
      * exists fuel.
        split.
        -- split.
           ++ apply Z.quot_pos; lia.
           ++ apply Z.quot_le_upper_bound; lia.
        -- split.
           ++ rewrite Nat2Z.inj_succ in Hpow.
              rewrite Z.pow_succ_r in Hpow by lia.
              apply Z.quot_lt_upper_bound; lia.
           ++ simpl in Heq.
              destruct (Z_lt_dec first 10); [lia |].
              replace (first ÷ 10) with (first / 10).
              ** exact Heq.
              ** symmetry. apply Z.quot_div_nonneg; lia.
Qed.

Lemma proof_of_p146_specialFilter_entail_wit_5_1 : p146_specialFilter_entail_wit_5_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full nums_pre nums_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. auto.
    + dump_pre_spatial.
      match goal with
      | Hprefix: special_filter_prefix i input_l num |- _ =>
          unfold special_filter_prefix in Hprefix |- *;
          destruct Hprefix as [Hprefix_bound Hprefix_count]
      end.
      split.
      * lia.
      * rewrite (sublist_split 0 (i + 1) i input_l) by lia.
        rewrite filter_app.
        rewrite (sublist_single 0 i input_l) by lia.
        simpl.
        assert (Hfd : first_digit_value (Znth i input_l 0) = first).
        {
          match goal with
          | Hstate: first_digit_state (Znth i input_l 0) first |- _ =>
              unfold first_digit_state in Hstate;
              unfold first_digit_value;
              destruct Hstate as [fuel [[Hlo Hhi] [Hpow Heq]]];
              destruct fuel as [|fuel]
          end.
          - simpl in Heq.
            rewrite Z.mod_small in Heq by lia.
            exact Heq.
          - simpl in Heq.
            destruct (Z_lt_dec first 10); [exact Heq | lia].
        }
        assert (Hfirst_mod : first mod 2 = 1).
        {
          rewrite <- (Z.rem_mod_nonneg first 2) by lia.
          auto.
        }
        assert (Hlast_nonneg : 0 <= last).
        {
          rewrite H12.
          apply Z.rem_nonneg; lia.
        }
        assert (Hlast_mod : last mod 2 = 1).
        {
          rewrite <- (Z.rem_mod_nonneg last 2) by lia.
          auto.
        }
        assert (Hodd_first : Z.odd first = true).
        {
          assert (Hfirst_eqb : Zeq_bool (first mod 2) 1 = true).
          {
            destruct (Zeq_is_eq_bool (first mod 2) 1) as [Heq _].
            apply Heq.
            exact Hfirst_mod.
          }
          rewrite Zodd_mod.
          exact Hfirst_eqb.
        }
        assert (Hodd_last : Z.odd last = true).
        {
          assert (Hlast_eqb : Zeq_bool (last mod 2) 1 = true).
          {
            destruct (Zeq_is_eq_bool (last mod 2) 1) as [Heq _].
            apply Heq.
            exact Hlast_mod.
          }
          rewrite Zodd_mod.
          exact Hlast_eqb.
        }
        assert (Hspecial : special_number_b (Znth i input_l 0) = true).
        {
          unfold special_number_b.
          rewrite Z.abs_eq by lia.
          assert (Hltb : (10 <? Znth i input_l 0) = true) by (apply Z.ltb_lt; lia).
          rewrite Hltb.
          unfold last_digit.
          assert (0 <= Znth i input_l 0 mod 10 < 10) by (apply Z.mod_pos_bound; lia).
          rewrite Z.abs_eq by lia.
          unfold first_digit_value in Hfd.
          rewrite Hfd.
          assert (Hlast_eq_mod : last = Znth i input_l 0 mod 10).
          {
            rewrite <- Z.rem_mod_nonneg by lia.
            exact H12.
          }
          rewrite <- Hlast_eq_mod.
          rewrite Hodd_first, Hodd_last.
          reflexivity.
        }
        rewrite Hspecial.
        simpl.
        rewrite length_app.
        simpl.
        rewrite Nat2Z.inj_add.
        simpl.
        rewrite Hprefix_count.
        lia.
Qed.

Lemma proof_of_p146_specialFilter_entail_wit_5_2 : p146_specialFilter_entail_wit_5_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full nums_pre nums_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. auto.
    + dump_pre_spatial.
      match goal with
      | Hprefix: special_filter_prefix i input_l num |- _ =>
          unfold special_filter_prefix in Hprefix |- *;
          destruct Hprefix as [Hprefix_bound Hprefix_count]
      end.
      split.
      * lia.
      * rewrite (sublist_split 0 (i + 1) i input_l) by lia.
        rewrite filter_app.
        rewrite (sublist_single 0 i input_l) by lia.
        simpl.
        assert (Hfd : first_digit_value (Znth i input_l 0) = first).
        {
          match goal with
          | Hstate: first_digit_state (Znth i input_l 0) first |- _ =>
              unfold first_digit_state in Hstate;
              unfold first_digit_value;
              destruct Hstate as [fuel [[Hlo Hhi] [Hpow Heq]]];
              destruct fuel as [|fuel]
          end.
          - simpl in Heq.
            rewrite Z.mod_small in Heq by lia.
            exact Heq.
          - simpl in Heq.
            destruct (Z_lt_dec first 10); [exact Heq | lia].
        }
        assert (Hfirst_not_mod : first mod 2 <> 1).
        {
          intro Hcontra.
          match goal with
          | Hrem: first % 2 <> 1 |- _ =>
              apply Hrem;
              rewrite Z.rem_mod_nonneg by lia;
              exact Hcontra
          end.
        }
        assert (Hodd_first_false : Z.odd first = false).
        {
          assert (Hfirst_eqb : Zeq_bool (first mod 2) 1 = false).
          {
            destruct (Zeq_bool (first mod 2) 1) eqn:Heq.
            - exfalso.
              apply Hfirst_not_mod.
              apply Zeq_bool_eq.
              exact Heq.
            - reflexivity.
          }
          rewrite Zodd_mod.
          exact Hfirst_eqb.
        }
        assert (Hspecial : special_number_b (Znth i input_l 0) = false).
        {
          unfold special_number_b.
          rewrite Z.abs_eq by lia.
          assert (Hltb : (10 <? Znth i input_l 0) = true) by (apply Z.ltb_lt; lia).
          rewrite Hltb.
          unfold last_digit.
          assert (0 <= Znth i input_l 0 mod 10 < 10) by (apply Z.mod_pos_bound; lia).
          rewrite Z.abs_eq by lia.
          unfold first_digit_value in Hfd.
          rewrite Hfd.
          rewrite Hodd_first_false.
          reflexivity.
        }
        rewrite Hspecial.
        simpl.
        rewrite length_app.
        simpl.
        rewrite Nat2Z.inj_add.
        simpl.
        rewrite Hprefix_count.
        lia.
Qed.

Lemma proof_of_p146_specialFilter_entail_wit_5_3 : p146_specialFilter_entail_wit_5_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full nums_pre nums_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. auto.
    + dump_pre_spatial.
      match goal with
      | Hprefix: special_filter_prefix i input_l num |- _ =>
          unfold special_filter_prefix in Hprefix |- *;
          destruct Hprefix as [Hprefix_bound Hprefix_count]
      end.
      split.
      * lia.
      * rewrite (sublist_split 0 (i + 1) i input_l) by lia.
        rewrite filter_app.
        rewrite (sublist_single 0 i input_l) by lia.
        simpl.
        assert (Hlast_nonneg : 0 <= last).
        {
          rewrite H12.
          apply Z.rem_nonneg; lia.
        }
        assert (Hlast_not_mod : last mod 2 <> 1).
        {
          intro Hcontra.
          match goal with
          | Hrem: last % 2 <> 1 |- _ =>
              apply Hrem;
              rewrite Z.rem_mod_nonneg by lia;
              exact Hcontra
          end.
        }
        assert (Hodd_last_false : Z.odd last = false).
        {
          assert (Hlast_eqb : Zeq_bool (last mod 2) 1 = false).
          {
            destruct (Zeq_bool (last mod 2) 1) eqn:Heq.
            - exfalso.
              apply Hlast_not_mod.
              apply Zeq_bool_eq.
              exact Heq.
            - reflexivity.
          }
          rewrite Zodd_mod.
          exact Hlast_eqb.
        }
        assert (Hspecial : special_number_b (Znth i input_l 0) = false).
        {
          unfold special_number_b.
          rewrite Z.abs_eq by lia.
          assert (Hltb : (10 <? Znth i input_l 0) = true) by (apply Z.ltb_lt; lia).
          rewrite Hltb.
          unfold last_digit.
          assert (0 <= Znth i input_l 0 mod 10 < 10) by (apply Z.mod_pos_bound; lia).
          rewrite Z.abs_eq by lia.
          assert (Hlast_eq_mod : last = Znth i input_l 0 mod 10).
          {
            rewrite <- Z.rem_mod_nonneg by lia.
            exact H12.
          }
          rewrite <- Hlast_eq_mod.
          rewrite Hodd_last_false.
          destruct (Z.odd (msd_fuel (Z.to_nat (Znth i input_l 0)) (Znth i input_l 0)));
            reflexivity.
        }
        rewrite Hspecial.
        simpl.
        rewrite length_app.
        simpl.
        rewrite Nat2Z.inj_add.
        simpl.
        rewrite Hprefix_count.
        lia.
Qed.

Lemma proof_of_p146_specialFilter_entail_wit_6_2 : p146_specialFilter_entail_wit_6_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full nums_pre nums_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      match goal with
      | Hprefix: special_filter_prefix i input_l num |- _ =>
          unfold special_filter_prefix in Hprefix |- *;
          destruct Hprefix as [Hprefix_bound Hprefix_count]
      end.
      split.
      * lia.
      * rewrite (sublist_split 0 (i + 1) i input_l) by lia.
        rewrite filter_app.
        rewrite (sublist_single 0 i input_l) by lia.
        simpl.
        assert (Hspecial : special_number_b (Znth i input_l 0) = false).
        {
          unfold special_number_b.
          assert (Hltb : (10 <? Znth i input_l 0) = false) by (apply Z.ltb_ge; lia).
          rewrite Hltb.
          reflexivity.
        }
        rewrite Hspecial.
        simpl.
        rewrite length_app.
        simpl.
        rewrite Nat2Z.inj_add.
        simpl.
        rewrite Hprefix_count.
        lia.
Qed.

Lemma proof_of_p146_specialFilter_return_wit_1 : p146_specialFilter_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full nums_pre nums_size_pre input_l).
  - dump_pre_spatial.
    assert (Hi : i = nums_size_pre) by lia.
    subst i.
    unfold problem_146_spec.
    assert (Hprefix : special_filter_prefix nums_size_pre input_l num) by auto.
    unfold special_filter_prefix in Hprefix.
    destruct Hprefix as [_ Hprefix_count].
    assert (Hlen : nums_size_pre = Zlength input_l) by auto.
    rewrite Hlen in Hprefix_count.
    rewrite Hprefix_count.
    rewrite (sublist_self input_l (Zlength input_l)) by reflexivity.
    assert (Hcount_special_all :
      forall l, count_special_numbers l =
                Z.of_nat (length (filter special_number_b l))).
    {
      intro l.
      induction l as [| x xs IH]; simpl.
      - reflexivity.
      - destruct (special_number_b x) eqn:Hx; simpl; rewrite IH.
        1: (
          change (1 + Z.of_nat (length (filter special_number_b xs)) =
                  Z.of_nat (S (length (filter special_number_b xs))));
          rewrite Nat2Z.inj_succ;
          lia
        ).
        reflexivity.
    }
    pose proof (Hcount_special_all input_l) as Hcount_special.
    symmetry.
    exact Hcount_special.
Qed.
