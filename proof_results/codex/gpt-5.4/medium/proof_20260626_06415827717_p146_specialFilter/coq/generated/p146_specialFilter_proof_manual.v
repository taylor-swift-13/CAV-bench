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
From SimpleC.EE.CAV.proof_20260626_06415827717_p146_specialFilter Require Import p146_specialFilter_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p146_specialFilter.
Local Open Scope sac.

Lemma proof_of_p146_specialFilter_safety_wit_15 : p146_specialFilter_safety_wit_15.
Proof.
  pre_process.
  match goal with
  | Hprefix : special_filter_prefix _ _ _ |- _ =>
      unfold special_filter_prefix in Hprefix;
      destruct Hprefix as [[Hi_lo Hi_hi] Hcount]
  end.
  assert (Hnum_nonneg : 0 <= num).
  { rewrite Hcount. lia. }
  assert (Hnum_le_i : num <= i).
  {
    rewrite Hcount.
    assert (Hlen_filter :
      (length (filter special_number_b (sublist 0 i input_l)) <=
       length (sublist 0 i input_l))%nat) by apply filter_length_le.
    apply Nat2Z.inj_le in Hlen_filter.
    rewrite sublist_length in Hlen_filter by lia.
    lia.
  }
  split_pures; dump_pre_spatial; lia.
Qed. 

Lemma proof_of_p146_specialFilter_entail_wit_1 : p146_specialFilter_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full nums_pre nums_size_pre input_l).
  - split_pures; try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    unfold special_filter_prefix.
    split.
    + lia.
    + unfold sublist.
      simpl.
      reflexivity.
Qed. 

Lemma proof_of_p146_specialFilter_entail_wit_2 : p146_specialFilter_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full nums_pre nums_size_pre input_l).
  - split_pures; try (dump_pre_spatial; auto; lia).
    1: {
      dump_pre_spatial.
      assert (0 <= Znth i input_l 0) by lia.
      apply Z.rem_nonneg; lia.
    }
    1: {
      dump_pre_spatial.
      assert (Hrem_bounds : 0 <= Z.rem (Znth i input_l 0) 10 < 10).
      { apply Z.rem_bound_pos; lia. }
      destruct Hrem_bounds as [_ Hrem_hi].
      lia.
    }
    dump_pre_spatial.
    unfold first_digit_state, first_digit_value.
    exists (Z.to_nat (Znth i input_l 0)).
    split.
    + lia.
    + split.
      * assert (Hpow_nat :
           let n := Z.to_nat (Znth i input_l 0) in (n < Nat.pow 10%nat n)%nat).
        {
          apply Nat.pow_gt_lin_r.
          lia.
        }
        cbv zeta in Hpow_nat.
        apply Nat2Z.inj_lt in Hpow_nat.
        rewrite Nat2Z.inj_pow in Hpow_nat by lia.
        rewrite Z2Nat.id in Hpow_nat by lia.
        replace (10 ^ Z.of_nat (Z.to_nat (Znth i input_l 0)))
          with (Z.of_nat 10 ^ Znth i input_l 0).
        2: { rewrite Z2Nat.id by lia. reflexivity. }
        exact Hpow_nat.
      * reflexivity.
Qed. 

Lemma proof_of_p146_specialFilter_entail_wit_3 : p146_specialFilter_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full nums_pre nums_size_pre input_l).
  - split_pures; try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    match goal with
    | Hstate : first_digit_state _ _ |- _ =>
        unfold first_digit_state in Hstate |- *;
        destruct Hstate as [fuel [[Hfirst_lo Hfirst_hi] [Hpow Heq]]]
    end.
    destruct fuel as [|fuel'].
    + simpl in Hpow. lia.
    + exists fuel'.
      split.
      * split.
        -- apply Z.quot_pos; lia.
        -- eapply Z.le_trans.
           2: exact Hfirst_hi.
           apply Z.quot_le_upper_bound; lia.
      * split.
        -- assert (Hpow' : first < 10 * 10 ^ Z.of_nat fuel').
           {
             assert (Hexpo : 10 ^ Z.of_nat (S fuel') = 10 * 10 ^ Z.of_nat fuel').
             {
               replace (Z.of_nat (S fuel')) with (Z.of_nat fuel' + 1) by lia.
               rewrite Z.pow_add_r by lia.
               rewrite Z.pow_1_r by lia.
               ring.
             }
             rewrite Hexpo in Hpow.
             exact Hpow.
           }
           apply Z.quot_lt_upper_bound; lia.
        -- simpl in Heq.
           rewrite Z.quot_div_nonneg by lia.
           destruct (Z_lt_dec first 10); [lia|exact Heq].
Qed. 

Lemma proof_of_p146_specialFilter_entail_wit_4 : p146_specialFilter_entail_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full nums_pre nums_size_pre input_l).
  - split_pures; try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    unfold special_number_c, special_number_b, last_digit, first_digit_value.
    match goal with
    | Hstate : first_digit_state _ _ |- _ =>
        destruct Hstate as [fuel [[Hfirst_lo Hfirst_hi] [Hpow Heq]]]
    end.
    assert (Hfirst_eq : msd_fuel fuel first = first).
    {
      destruct fuel as [|fuel'].
      - simpl. rewrite Z.mod_small; lia.
      - simpl. destruct (Z_lt_dec first 10); lia.
    }
    rewrite Hfirst_eq in Heq.
    assert (Hodd_first : Z.odd first = true).
    {
      rewrite Zodd_mod.
      rewrite <- Z.rem_mod_nonneg by lia.
      rewrite H0.
      reflexivity.
    }
    assert (Hodd_last : Z.odd last = true).
    {
      rewrite Zodd_mod.
      rewrite <- Z.rem_mod_nonneg by lia.
      rewrite H.
      reflexivity.
    }
    assert (Habs : Z.abs (Znth i input_l 0) = Znth i input_l 0) by lia.
    rewrite Habs.
    replace (10 <? Znth i input_l 0) with true.
    2: { symmetry. apply Z.ltb_lt. lia. }
    unfold first_digit_value in Heq.
    rewrite Heq.
    rewrite Hodd_first.
    rewrite <- Z.rem_mod_nonneg by lia.
    rewrite <- H13.
    rewrite Z.abs_eq by lia.
    rewrite Hodd_last.
    reflexivity.
Qed. 

Lemma proof_of_p146_specialFilter_entail_wit_5_1 : p146_specialFilter_entail_wit_5_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full nums_pre nums_size_pre input_l).
  - split_pures; try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    match goal with
    | Hprefix : special_filter_prefix _ _ _ |- _ =>
        unfold special_filter_prefix in Hprefix |- *;
        destruct Hprefix as [[Hi_lo Hi_hi] Hcount]
    end.
    split.
    + lia.
    + rewrite Hcount.
      rewrite (sublist_split 0 (i + 1) i input_l) by lia.
      rewrite filter_app.
      rewrite (sublist_single 0 i input_l) by lia.
      match goal with
      | Hspec : special_number_c _ |- _ => unfold special_number_c in Hspec
      end.
      simpl.
      match goal with
      | Hspec : special_number_b _ = true |- _ => rewrite Hspec
      end.
      simpl.
      rewrite app_length.
      simpl.
      rewrite Nat2Z.inj_add.
      simpl.
      lia.
Qed. 

Lemma proof_of_p146_specialFilter_entail_wit_5_2 : p146_specialFilter_entail_wit_5_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full nums_pre nums_size_pre input_l).
  - split_pures; try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    match goal with
    | Hprefix : special_filter_prefix _ _ _ |- _ =>
        unfold special_filter_prefix in Hprefix |- *;
        destruct Hprefix as [[Hi_lo Hi_hi] Hcount]
    end.
    split.
    + lia.
    + rewrite Hcount.
      rewrite (sublist_split 0 (i + 1) i input_l) by lia.
      rewrite filter_app.
      rewrite (sublist_single 0 i input_l) by lia.
      match goal with
      | Hstate : first_digit_state _ _ |- _ =>
          destruct Hstate as [fuel [[Hfirst_lo Hfirst_hi] [Hpow Heq]]]
      end.
      assert (Hfirst_eq : first_digit_value (Znth i input_l 0) = first).
      {
        unfold first_digit_value in Heq.
        destruct fuel as [|fuel'].
        - simpl in Heq. rewrite Z.mod_small in Heq by lia. exact Heq.
        - simpl in Heq. destruct (Z_lt_dec first 10); [exact Heq|lia].
      }
      assert (Hodd_first_false : Z.odd first = false).
      {
        rewrite Zodd_mod.
        rewrite <- Z.rem_mod_nonneg by lia.
        destruct (Zeq_bool (first mod 2) 1) eqn:Heqb.
        - apply Zeq_bool_eq in Heqb.
          exfalso.
          match goal with
          | Hneq : _ <> 1 |- _ => apply Hneq
          end.
          rewrite <- Z.rem_mod_nonneg in Heqb by lia.
          exact Heqb.
        - rewrite <- Z.rem_mod_nonneg in Heqb by lia.
          exact Heqb.
      }
      assert (Hspec_false : special_number_b (Znth i input_l 0) = false).
      {
        unfold special_number_b, last_digit.
        assert (Habs : Z.abs (Znth i input_l 0) = Znth i input_l 0) by lia.
        rewrite Habs.
        replace (10 <? Znth i input_l 0) with true.
        2: { symmetry. apply Z.ltb_lt. lia. }
        unfold first_digit_value in Hfirst_eq.
        rewrite Hfirst_eq.
        rewrite Hodd_first_false.
        reflexivity.
      }
      simpl.
      rewrite Hspec_false.
      simpl.
      rewrite app_length.
      simpl.
      rewrite Nat2Z.inj_add.
      simpl.
      lia.
Qed. 

Lemma proof_of_p146_specialFilter_entail_wit_5_3 : p146_specialFilter_entail_wit_5_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full nums_pre nums_size_pre input_l).
  - split_pures; try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    match goal with
    | Hprefix : special_filter_prefix _ _ _ |- _ =>
        unfold special_filter_prefix in Hprefix |- *;
        destruct Hprefix as [[Hi_lo Hi_hi] Hcount]
    end.
    split.
    + lia.
    + rewrite Hcount.
      rewrite (sublist_split 0 (i + 1) i input_l) by lia.
      rewrite filter_app.
      rewrite (sublist_single 0 i input_l) by lia.
      assert (Hodd_last_false : Z.odd last = false).
      {
        rewrite Zodd_mod.
        rewrite <- Z.rem_mod_nonneg by lia.
        destruct (Zeq_bool (last mod 2) 1) eqn:Heqb.
        - apply Zeq_bool_eq in Heqb.
          exfalso.
          match goal with
          | Hneq : _ <> 1 |- _ => apply Hneq
          end.
          rewrite <- Z.rem_mod_nonneg in Heqb by lia.
          exact Heqb.
        - rewrite <- Z.rem_mod_nonneg in Heqb by lia.
          exact Heqb.
      }
      assert (Hspec_false : special_number_b (Znth i input_l 0) = false).
        {
          unfold special_number_b, last_digit.
          assert (Habs : Z.abs (Znth i input_l 0) = Znth i input_l 0) by lia.
          rewrite Habs.
          replace (10 <? Znth i input_l 0) with true.
          2: { symmetry. apply Z.ltb_lt. lia. }
          rewrite <- Z.rem_mod_nonneg by lia.
          match goal with
          | Hlast : last = _ |- _ => rewrite <- Hlast
          end.
          rewrite Z.abs_eq by lia.
          rewrite Hodd_last_false.
          destruct (Z.odd (msd_fuel (Z.to_nat (Znth i input_l 0)) (Znth i input_l 0)));
            reflexivity.
        }
      simpl.
      rewrite Hspec_false.
      simpl.
      rewrite app_length.
      simpl.
      rewrite Nat2Z.inj_add.
      simpl.
      lia.
Qed. 

Lemma proof_of_p146_specialFilter_entail_wit_6_2 : p146_specialFilter_entail_wit_6_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full nums_pre nums_size_pre input_l).
  - split_pures; try (dump_pre_spatial; auto; lia).
    dump_pre_spatial.
    match goal with
    | Hprefix : special_filter_prefix _ _ _ |- _ =>
        unfold special_filter_prefix in Hprefix |- *;
        destruct Hprefix as [[Hi_lo Hi_hi] Hcount]
    end.
    split.
    + lia.
    + rewrite Hcount.
      rewrite (sublist_split 0 (i + 1) i input_l) by lia.
      rewrite filter_app.
      rewrite (sublist_single 0 i input_l) by lia.
      assert (Hspec_false : special_number_b (Znth i input_l 0) = false).
      {
        unfold special_number_b.
        replace (10 <? Znth i input_l 0) with false.
        2: { symmetry. apply Z.ltb_ge. lia. }
        reflexivity.
      }
      simpl.
      rewrite Hspec_false.
      simpl.
      rewrite app_length.
      simpl.
      rewrite Nat2Z.inj_add.
      simpl.
      lia.
Qed. 

Lemma proof_of_p146_specialFilter_return_wit_1 : p146_specialFilter_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full nums_pre nums_size_pre input_l).
  - dump_pre_spatial.
      unfold problem_146_spec.
    match goal with
    | Hprefix : special_filter_prefix _ _ _ |- _ =>
        unfold special_filter_prefix in Hprefix;
        destruct Hprefix as [[Hi_lo Hi_hi] Hcount]
    end.
    assert (Hi_eq : i = nums_size_pre) by lia.
    match goal with
    | Hlen : nums_size_pre = Zlength input_l |- _ => rewrite Hlen in Hi_eq
    end.
    subst i.
    rewrite Hcount.
    rewrite sublist_self by lia.
    assert (Hcount_eq_gen :
      forall ys,
        count_special_numbers ys =
        Z.of_nat (length (filter special_number_b ys))).
    {
      intro ys.
      induction ys as [|x xs IH].
      - reflexivity.
      - simpl.
        destruct (special_number_b x) eqn:Hx; simpl.
        2: exact IH.
        rewrite IH.
        remember (length (filter special_number_b xs)) as n eqn:Hn.
        destruct n as [|n].
        { reflexivity. }
        { simpl.
          destruct (Pos.of_succ_nat n); reflexivity. }
    }
    assert (Hcount_eq :
      count_special_numbers input_l =
      Z.of_nat (length (filter special_number_b input_l)))
      by apply Hcount_eq_gen.
    symmetry.
    exact Hcount_eq.
Qed. 
