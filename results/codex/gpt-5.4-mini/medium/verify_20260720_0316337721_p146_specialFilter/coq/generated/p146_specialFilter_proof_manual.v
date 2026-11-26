Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.ZArith.Zquot.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260720_0316337721_p146_specialFilter Require Import p146_specialFilter_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p146_specialFilter.
Local Open Scope sac.

Lemma proof_of_p146_specialFilter_safety_wit_1 : p146_specialFilter_safety_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p146_specialFilter_safety_wit_2 : p146_specialFilter_safety_wit_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_p146_specialFilter_safety_wit_3 : p146_specialFilter_safety_wit_3.
Proof.
  pre_process.
Qed.

Lemma proof_of_p146_specialFilter_safety_wit_4 : p146_specialFilter_safety_wit_4.
Proof.
  pre_process.
Qed.

Lemma proof_of_p146_specialFilter_safety_wit_5 : p146_specialFilter_safety_wit_5.
Proof.
  pre_process.
Qed.

Lemma proof_of_p146_specialFilter_safety_wit_6 : p146_specialFilter_safety_wit_6.
Proof.
  pre_process.
Qed.

Lemma proof_of_p146_specialFilter_safety_wit_7 : p146_specialFilter_safety_wit_7.
Proof.
  pre_process.
Qed.

Lemma proof_of_p146_specialFilter_safety_wit_8 : p146_specialFilter_safety_wit_8.
Proof.
  pre_process.
Qed.

Lemma proof_of_p146_specialFilter_safety_wit_9 : p146_specialFilter_safety_wit_9.
Proof.
  pre_process.
Qed.

Lemma proof_of_p146_specialFilter_safety_wit_10 : p146_specialFilter_safety_wit_10.
Proof.
  pre_process.
Qed.

Lemma proof_of_p146_specialFilter_safety_wit_11 : p146_specialFilter_safety_wit_11.
Proof.
  pre_process.
Qed.

Lemma proof_of_p146_specialFilter_safety_wit_12 : p146_specialFilter_safety_wit_12.
Proof.
  pre_process.
Qed.

Lemma proof_of_p146_specialFilter_safety_wit_13 : p146_specialFilter_safety_wit_13.
Proof.
  pre_process.
Qed.

Lemma proof_of_p146_specialFilter_safety_wit_14 : p146_specialFilter_safety_wit_14.
Proof.
  pre_process.
Qed.

Lemma proof_of_p146_specialFilter_safety_wit_15 : p146_specialFilter_safety_wit_15.
Proof.
  pre_process.
Qed.

Lemma proof_of_p146_specialFilter_safety_wit_16 : p146_specialFilter_safety_wit_16.
Proof.
  pre_process.
Qed.

Lemma proof_of_p146_specialFilter_safety_wit_17 : p146_specialFilter_safety_wit_17.
Proof.
  pre_process.
Qed.

Lemma proof_of_p146_specialFilter_safety_wit_18 : p146_specialFilter_safety_wit_18.
Proof.
  pre_process.
Qed.

Lemma proof_of_p146_specialFilter_safety_wit_19 : p146_specialFilter_safety_wit_19.
Proof.
  pre_process.
Qed.

Lemma proof_of_p146_specialFilter_safety_wit_20 : p146_specialFilter_safety_wit_20.
Proof.
  pre_process.
Qed.

Lemma proof_of_p146_specialFilter_entail_wit_1 : p146_specialFilter_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full nums_pre nums_size_pre input_l).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial.
      assumption.
    + dump_pre_spatial.
      assumption.
    + dump_pre_spatial.
      unfold special_filter_prefix.
      split.
      * lia.
      * cbv [sublist].
        simpl.
        reflexivity.
Qed.

Lemma proof_of_p146_specialFilter_entail_wit_2 : p146_specialFilter_entail_wit_2.
Proof.
  pre_process.
  assert (Hfd : first_digit_state (Znth i input_l 0) (Znth i input_l 0)).
  { unfold first_digit_state, first_digit_value.
    exists (Z.to_nat (Znth i input_l 0)).
    split.
    - split.
      + pose proof (H7 i ltac:(lia)) as Hri.
        destruct Hri as [Hri_lo Hri_hi].
        lia.
      + lia.
    - split.
      + replace (Z.of_nat (Z.to_nat (Znth i input_l 0))) with (Znth i input_l 0) by (symmetry; apply Z2Nat.id; lia).
        apply Z.pow_gt_lin_r; lia.
      + reflexivity.
  }
  split_pure_spatial.
  - cancel (IntArray.full nums_pre nums_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      pose proof (H7 i ltac:(lia)) as Hri.
      destruct Hri as [Hri_lo Hri_hi].
      assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      pose proof (H7 i ltac:(lia)) as Hri.
      destruct Hri as [Hri_lo Hri_hi].
      lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact Hfd.
    + dump_pre_spatial. reflexivity.
Qed.

Lemma proof_of_p146_specialFilter_entail_wit_3 : p146_specialFilter_entail_wit_3.
Proof.
  pre_process.
  destruct H11 as [fuel [Hrange [Hpow Hmsd]]].
  destruct fuel as [| fuel'].
  - simpl in Hpow. lia.
  - assert (Hstep : first_digit_state (Znth i input_l 0) (first ÷ 10)).
    { unfold first_digit_state, first_digit_value.
      exists fuel'.
      split.
      - split.
        + apply Z.quot_pos; lia.
        + apply Z.quot_le_upper_bound; lia.
      - split.
        + replace (Z.of_nat (S fuel')) with (Z.succ (Z.of_nat fuel')) in Hpow by lia.
          rewrite Z.pow_succ_r in Hpow by lia.
          apply Z.quot_lt_upper_bound; lia.
        + simpl in Hmsd.
          assert (Hdiv : first / 10 = first ÷ 10) by (symmetry; apply Z.quot_div_nonneg; lia).
          rewrite Hdiv in Hmsd.
          destruct (Z_lt_dec first 10); [lia|].
          exact Hmsd.
    }
    split_pure_spatial.
    + cancel (IntArray.full nums_pre nums_size_pre input_l).
    + split_pures.
      * dump_pre_spatial. lia.
      * dump_pre_spatial. lia.
      * dump_pre_spatial. lia.
      * dump_pre_spatial. lia.
      * dump_pre_spatial. lia.
      * dump_pre_spatial. exact H6.
      * dump_pre_spatial. exact H7.
      * dump_pre_spatial. exact H8.
      * dump_pre_spatial. apply Z.quot_pos; lia.
      * dump_pre_spatial. apply Z.quot_le_upper_bound; lia.
      * dump_pre_spatial. exact Hstep.
      * dump_pre_spatial. exact H12.
Qed.

Lemma proof_of_p146_specialFilter_entail_wit_4_1 : p146_specialFilter_entail_wit_4_1.
Proof.
  pre_process.
  assert (Horig_nonneg : 0 <= Znth i input_l 0).
  { lia. }
  assert (Hfdigit : first_digit_value (Znth i input_l 0) = first).
  { unfold first_digit_state in H13.
    destruct H13 as [fuel [Hcur [Hpow Hmsd]]].
    destruct fuel as [| fuel'].
    - simpl in Hmsd.
      rewrite Z.mod_small in Hmsd by lia.
      exact Hmsd.
    - simpl in Hmsd.
      destruct (Z_lt_dec first 10).
      + exact Hmsd.
      + lia.
  }
  assert (Hspec : special_number_b (Znth i input_l 0) = true).
  { unfold special_number_b, last_digit.
    rewrite Z.abs_eq by lia.
    unfold first_digit_value in Hfdigit.
    rewrite Hfdigit.
    rewrite <- (Zrem_Zmod_pos (Znth i input_l 0) 10) by lia.
    replace (Znth i input_l 0 % 10) with last by exact H14.
    assert (Hlast_nonneg : 0 <= last).
    { rewrite H14.
      destruct (Zrem_lt_pos_pos (Znth i input_l 0) 10 ltac:(lia) ltac:(lia)) as [Hlo _].
      exact Hlo.
    }
    rewrite Z.abs_eq by exact Hlast_nonneg.
    rewrite (Zrem_Zmod_pos first 2) in H0 by lia.
    rewrite (Zrem_Zmod_pos last 2) in H by lia.
    repeat rewrite Zodd_mod.
    replace (first mod 2) with 1 by (symmetry; exact H0).
    replace (last mod 2) with 1 by (symmetry; exact H).
    destruct (10 <? Znth i input_l 0) eqn:Hlt.
    - reflexivity.
    - apply Z.ltb_ge in Hlt; lia.
  }
  split_pure_spatial.
  - cancel (IntArray.full nums_pre nums_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold special_filter_prefix in H13 |- *.
      destruct H13 as [Hrange Hcount].
      split.
      * lia.
      * rewrite (sublist_split 0 (i + 1) i input_l) by lia.
        rewrite filter_app.
        rewrite Hspec.
        simpl.
        rewrite Hcount.
        lia.
Qed.

Lemma proof_of_p146_specialFilter_entail_wit_4_2 : p146_specialFilter_entail_wit_4_2.
Proof.
  pre_process.
  assert (Horig_nonneg : 0 <= Znth i input_l 0).
  { lia. }
  assert (Hfdigit : first_digit_value (Znth i input_l 0) = first).
  { unfold first_digit_state in H13.
    destruct H13 as [fuel [Hcur [Hpow Hmsd]]].
    destruct fuel as [| fuel'].
    - simpl in Hmsd.
      rewrite Z.mod_small in Hmsd by lia.
      exact Hmsd.
    - simpl in Hmsd.
      destruct (Z_lt_dec first 10).
      + exact Hmsd.
      + lia.
  }
  assert (Hspec : special_number_b (Znth i input_l 0) = false).
  { unfold special_number_b, last_digit.
    rewrite Z.abs_eq by lia.
    unfold first_digit_value in Hfdigit.
    rewrite Hfdigit.
    rewrite <- (Zrem_Zmod_pos (Znth i input_l 0) 10) by lia.
    replace (Znth i input_l 0 % 10) with last by exact H14.
    assert (Hlast_nonneg : 0 <= last).
    { rewrite H14.
      destruct (Zrem_lt_pos_pos (Znth i input_l 0) 10 ltac:(lia) ltac:(lia)) as [Hlo _].
      exact Hlo.
    }
    rewrite Z.abs_eq by exact Hlast_nonneg.
    rewrite (Zrem_Zmod_pos first 2) in H0 by lia.
    rewrite (Zrem_Zmod_pos last 2) in H by lia.
    repeat rewrite Zodd_mod.
    replace (first mod 2) with 1 by (symmetry; exact H0).
    replace (last mod 2) with 1 by (symmetry; exact H).
    destruct (10 <? Znth i input_l 0) eqn:Hlt.
    - simpl. reflexivity.
    - apply Z.ltb_ge in Hlt; lia.
  }
  split_pure_spatial.
  - cancel (IntArray.full nums_pre nums_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold special_filter_prefix in H13 |- *.
      destruct H13 as [Hrange Hcount].
      split.
      * lia.
      * rewrite (sublist_split 0 (i + 1) i input_l) by lia.
        rewrite filter_app.
        rewrite Hspec.
        simpl.
        rewrite Hcount.
        lia.
Qed.

Lemma proof_of_p146_specialFilter_entail_wit_4_3 : p146_specialFilter_entail_wit_4_3.
Proof.
  pre_process.
  assert (Horig_nonneg : 0 <= Znth i input_l 0).
  { lia. }
  assert (Hfdigit : first_digit_value (Znth i input_l 0) = first).
  { unfold first_digit_state in H13.
    destruct H13 as [fuel [Hcur [Hpow Hmsd]]].
    destruct fuel as [| fuel'].
    - simpl in Hmsd.
      rewrite Z.mod_small in Hmsd by lia.
      exact Hmsd.
    - simpl in Hmsd.
      destruct (Z_lt_dec first 10).
      + exact Hmsd.
      + lia.
  }
  assert (Hspec : special_number_b (Znth i input_l 0) = false).
  { unfold special_number_b, last_digit.
    rewrite Z.abs_eq by lia.
    unfold first_digit_value in Hfdigit.
    rewrite Hfdigit.
    rewrite <- (Zrem_Zmod_pos (Znth i input_l 0) 10) by lia.
    replace (Znth i input_l 0 % 10) with last by exact H14.
    assert (Hlast_nonneg : 0 <= last).
    { rewrite H14.
      destruct (Zrem_lt_pos_pos (Znth i input_l 0) 10 ltac:(lia) ltac:(lia)) as [Hlo _].
      exact Hlo.
    }
    rewrite Z.abs_eq by exact Hlast_nonneg.
    rewrite (Zrem_Zmod_pos first 2) in H0 by lia.
    rewrite (Zrem_Zmod_pos last 2) in H by lia.
    repeat rewrite Zodd_mod.
    replace (first mod 2) with 1 by (symmetry; exact H0).
    replace (last mod 2) with 1 by (symmetry; exact H).
    destruct (10 <? Znth i input_l 0) eqn:Hlt.
    - simpl. reflexivity.
    - apply Z.ltb_ge in Hlt; lia.
  }
  split_pure_spatial.
  - cancel (IntArray.full nums_pre nums_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold special_filter_prefix in H13 |- *.
      destruct H13 as [Hrange Hcount].
      split.
      * lia.
      * rewrite (sublist_split 0 (i + 1) i input_l) by lia.
        rewrite filter_app.
        rewrite Hspec.
        simpl.
        rewrite Hcount.
        lia.
Qed.

Lemma proof_of_p146_specialFilter_entail_wit_4_4 : p146_specialFilter_entail_wit_4_4.
Proof.
  pre_process.
  assert (Hspec : special_number_b (Znth i input_l 0) = false).
  { unfold special_number_b.
    rewrite Z.abs_eq by lia.
    rewrite Z.ltb_lt.
    - reflexivity.
    - match goal with
      | H : special_filter_int_range input_l |- _ => apply H; lia
      end.
  }
  split_pure_spatial.
  - cancel (IntArray.full nums_pre nums_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold special_filter_prefix in H12 |- *.
      destruct H12 as [Hrange Hcount].
      split.
      * lia.
      * rewrite (sublist_split 0 (i + 1) i input_l) by lia.
        rewrite filter_app.
        rewrite Hspec.
        simpl.
        rewrite Hcount.
        lia.
Qed.

Lemma proof_of_p146_specialFilter_return_wit_1 : p146_specialFilter_return_wit_1.
Proof.
  pre_process.
  assert (Hcount :
            count_special_numbers input_l =
            Z.of_nat (length (filter special_number_b input_l))).
  { induction input_l as [| x xs IH].
    - simpl. reflexivity.
    - simpl.
      destruct (special_number_b x) eqn:Hsx; simpl in *; lia.
  }
  split_pure_spatial.
  - cancel (IntArray.full nums_pre nums_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold special_filter_prefix in H12 |- *.
      destruct H12 as [Hrange Hpref].
      split.
      * lia.
      * rewrite <- Hcount.
        rewrite Hpref.
        rewrite sublist_self by lia.
        reflexivity.
Qed.

Lemma proof_of_p146_specialFilter_partial_solve_wit_1 : p146_specialFilter_partial_solve_wit_1.
Proof.
  pre_process.
  sep_apply_l_atomic (IntArray.full_split_to_missing_i nums_pre i nums_size_pre input_l 0).
  - dump_pre_spatial. lia.
  - cancel (IntArray.missing_i nums_pre i 0 nums_size_pre input_l).
    Intros_r v.
    apply_sepcon_adjoint.
    Intros_p H1.
    subst v.
    cancel.
Qed.

Lemma proof_of_p146_specialFilter_partial_solve_wit_2 : p146_specialFilter_partial_solve_wit_2.
Proof.
  pre_process.
  sep_apply_l_atomic (IntArray.full_split_to_missing_i nums_pre i nums_size_pre input_l 0).
  - dump_pre_spatial. lia.
  - cancel (IntArray.missing_i nums_pre i 0 nums_size_pre input_l).
    Intros_r v.
    apply_sepcon_adjoint.
    Intros_p H1.
    subst v.
    cancel.
Qed.

Lemma proof_of_p146_specialFilter_partial_solve_wit_3 : p146_specialFilter_partial_solve_wit_3.
Proof.
  pre_process.
  sep_apply_l_atomic (IntArray.full_split_to_missing_i nums_pre i nums_size_pre input_l 0).
  - dump_pre_spatial. lia.
  - cancel (IntArray.missing_i nums_pre i 0 nums_size_pre input_l).
    Intros_r v.
    apply_sepcon_adjoint.
    Intros_p H1.
    subst v.
    cancel.
Qed.
