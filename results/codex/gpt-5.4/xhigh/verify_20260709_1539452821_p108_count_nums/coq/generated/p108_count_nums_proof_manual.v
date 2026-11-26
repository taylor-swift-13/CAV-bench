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
From SimpleC.EE.CAV.verify_20260709_1539452821_p108_count_nums Require Import p108_count_nums_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p108_count_nums.
Local Open Scope sac.

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof.
  pre_process.
Qed. 

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof.
  pre_process.
Qed. 

Lemma proof_of_p108_count_nums_safety_wit_4 : p108_count_nums_safety_wit_4.
Proof.
  pre_process.
  prop_apply_p (valid_store_int (&("n_size")) n_size_pre).
  Intros_p Hnsize_range.
  destruct Hnsize_range as [Hnsize_range _].
  change Int.max_signed with 2147483647%Z in Hnsize_range.
  change Int.min_signed with (-2147483648)%Z in Hnsize_range.
  split_pures.
  - dump_pre_spatial.
    match goal with
    | Hprefix : count_nums_prefix _ _ _ |- _ =>
        unfold count_nums_prefix in Hprefix;
        destruct Hprefix as [Hi Hnum];
        subst num
    end.
    unfold count_nums_impl.
    assert (Hfilter :
      (length
        (filter (fun z : Z => Z.gtb (sum_digits z) 0)
          (sublist 0 i input_l))
      <= length (sublist 0 i input_l))%nat).
    {
      remember (sublist 0 i input_l) as xs.
      clear Heqxs.
      induction xs as [|x xs IH]; simpl.
      - lia.
      - destruct (sum_digits x >? 0); simpl; lia.
    }
    assert (Hsublen : i = Z.of_nat (length (sublist 0 i input_l)))
      by (rewrite sublist_length; lia).
    apply Nat2Z.inj_le in Hfilter.
    rewrite <- Hsublen in Hfilter.
    change INT_MAX with Int.max_signed.
    change Int.max_signed with 2147483647%Z.
    lia.
  - dump_pre_spatial.
    match goal with
    | Hprefix : count_nums_prefix _ _ _ |- _ =>
        unfold count_nums_prefix in Hprefix;
        destruct Hprefix as [_ Hnum]
    end.
    subst num.
    unfold count_nums_impl.
    assert (0 <=
      Z.of_nat
        (length
          (filter (fun z : Z => Z.gtb (sum_digits z) 0)
            (sublist 0 i input_l)))) by apply Nat2Z.is_nonneg.
    change INT_MIN with Int.min_signed.
    change Int.min_signed with (-2147483648)%Z.
    lia.
Qed. 

Lemma proof_of_p108_count_nums_safety_wit_8 : p108_count_nums_safety_wit_8.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    match goal with
    | Hscan : digit_scan_state _ _ _ |- _ =>
        unfold digit_scan_state in Hscan;
        destruct Hscan as [Horig [fuel [Hcur [_ [Hsum [Hbound _]]]]]]
    end.
    assert (Hmod : 0 <= w % 10 < 10) by (apply Z.rem_bound_pos; lia).
    assert (Hmod_le : w % 10 <= w) by (apply Z.rem_le; lia).
    match goal with
    | |- context [INT_MAX] =>
        change INT_MAX with Int.max_signed;
        change Int.max_signed with 2147483647%Z
    | |- _ => idtac
    end.
    match goal with
    | |- context [INT_MIN] =>
        change INT_MIN with Int.min_signed;
        change Int.min_signed with (-2147483648)%Z
    | |- _ => idtac
    end.
    eapply Z.le_trans.
    + apply Z.add_le_mono_l.
      exact Hmod_le.
    + exact Hbound.
  - dump_pre_spatial.
    match goal with
    | Hscan : digit_scan_state _ _ _ |- _ =>
        unfold digit_scan_state in Hscan;
        destruct Hscan as [Horig [fuel [Hcur [_ [Hsum [Hbound _]]]]]]
    end.
    assert (Hmod : 0 <= w % 10 < 10) by (apply Z.rem_bound_pos; lia).
    match goal with
    | |- context [INT_MAX] =>
        change INT_MAX with Int.max_signed;
        change Int.max_signed with 2147483647%Z
    | |- _ => idtac
    end.
    match goal with
    | |- context [INT_MIN] =>
        change INT_MIN with Int.min_signed;
        change Int.min_signed with (-2147483648)%Z
    | |- _ => idtac
    end.
    assert (0 <= sum + w % 10) by lia.
    lia.
Qed. 

Lemma proof_of_p108_count_nums_safety_wit_13 : p108_count_nums_safety_wit_13.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    match goal with
    | Hscan : digit_scan_state _ _ _ |- _ =>
        unfold digit_scan_state in Hscan;
        destruct Hscan as [Horig [fuel [Hcur [_ [Hsum [Hbound _]]]]]]
    end.
    match goal with
    | |- context [INT_MAX] =>
        change INT_MAX with Int.max_signed;
        change Int.max_signed with 2147483647%Z
    | |- _ => idtac
    end.
    match goal with
    | |- context [INT_MIN] =>
        change INT_MIN with Int.min_signed;
        change Int.min_signed with (-2147483648)%Z
    | |- _ => idtac
    end.
    destruct Hcur as [Hw_nonneg _].
    assert (Hsum_bound : sum <= 2147483647).
    {
      assert (sum <= sum + w) by lia.
      eapply Z.le_trans; [exact H6 | exact Hbound].
    }
    eapply Z.le_trans with (m := sum).
    + lia.
    + exact Hsum_bound.
  - dump_pre_spatial.
    match goal with
    | Hscan : digit_scan_state _ _ _ |- _ =>
        unfold digit_scan_state in Hscan;
        destruct Hscan as [Horig [fuel [Hcur [_ [Hsum [Hbound _]]]]]]
    end.
    match goal with
    | |- context [INT_MAX] =>
        change INT_MAX with Int.max_signed;
        change Int.max_signed with 2147483647%Z
    | |- _ => idtac
    end.
    match goal with
    | |- context [INT_MIN] =>
        change INT_MIN with Int.min_signed;
        change Int.min_signed with (-2147483648)%Z
    | |- _ => idtac
    end.
    assert (Hwub : w <= 2147483647).
    { destruct Horig as [_ Horig]. destruct Hcur as [_ Hwub]. lia. }
    assert (Hnegw : -2147483648 <= - w) by lia.
    eapply Z.le_trans.
    + exact Hnegw.
    + lia.
Qed. 

Lemma proof_of_p108_count_nums_safety_wit_15 : p108_count_nums_safety_wit_15.
Proof.
  pre_process.
  prop_apply_p (valid_store_int (&("n_size")) n_size_pre).
  Intros_p Hnsize_range.
  destruct Hnsize_range as [Hnsize_range _].
  change Int.max_signed with 2147483647%Z in Hnsize_range.
  change Int.min_signed with (-2147483648)%Z in Hnsize_range.
  split_pures.
  - dump_pre_spatial.
    match goal with
    | Hprefix : count_nums_prefix _ _ _ |- _ =>
        unfold count_nums_prefix in Hprefix;
        destruct Hprefix as [Hi Hnum];
        subst num
    end.
    unfold count_nums_impl.
    assert (Hfilter :
      (length
        (filter (fun z : Z => Z.gtb (sum_digits z) 0)
          (sublist 0 i input_l))
      <= length (sublist 0 i input_l))%nat).
    {
      remember (sublist 0 i input_l) as xs.
      clear Heqxs.
      induction xs as [|x xs IH]; simpl.
      - lia.
      - destruct (sum_digits x >? 0); simpl; lia.
    }
    assert (Hsublen : i = Z.of_nat (length (sublist 0 i input_l)))
      by (rewrite sublist_length; lia).
    apply Nat2Z.inj_le in Hfilter.
    rewrite <- Hsublen in Hfilter.
    change INT_MAX with Int.max_signed.
    change Int.max_signed with 2147483647%Z.
    lia.
  - dump_pre_spatial.
    match goal with
    | Hprefix : count_nums_prefix _ _ _ |- _ =>
        unfold count_nums_prefix in Hprefix;
        destruct Hprefix as [_ Hnum]
    end.
    subst num.
    unfold count_nums_impl.
    assert (0 <=
      Z.of_nat
        (length
          (filter (fun z : Z => Z.gtb (sum_digits z) 0)
            (sublist 0 i input_l)))) by apply Nat2Z.is_nonneg.
    change INT_MIN with Int.min_signed.
    change Int.min_signed with (-2147483648)%Z.
    lia.
Qed. 

Lemma proof_of_p108_count_nums_entail_wit_1 : p108_count_nums_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold count_nums_prefix, count_nums_impl.
      split.
      * lia.
      * reflexivity.
Qed. 

Lemma proof_of_p108_count_nums_entail_wit_2 : p108_count_nums_entail_wit_2.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold count_nums_prefix in *.
      destruct H5 as [Hi Hnum].
      split.
      * rewrite Hlen. lia.
      * subst num.
        unfold count_nums_impl.
        rewrite (sublist_split 0 (i + 1) i input_l) by lia.
        rewrite filter_app.
        rewrite length_app.
        rewrite (sublist_single 0 i input_l) by lia.
        simpl.
        unfold sum_digits.
        assert (Hposb : (Znth i input_l 0 >? 0) = true) by (apply Z.gtb_lt; lia).
        rewrite Hposb.
        rewrite Nat2Z.inj_add.
        simpl.
        lia.
Qed. 

Lemma proof_of_p108_count_nums_entail_wit_3 : p108_count_nums_entail_wit_3.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold digit_scan_state.
      subst retval.
      assert (Hval : INT_MIN < Znth i input_l 0 <= INT_MAX).
      {
        match goal with
        | Hrange : count_nums_int_range input_l |- _ =>
            unfold count_nums_int_range in Hrange;
            rewrite Hlen in Hrange;
            apply Hrange;
            lia
        end.
      }
      assert (Hab : 0 <= Z.abs (Znth i input_l 0) <= INT_MAX).
      {
        split.
        - apply Z.abs_nonneg.
        - rewrite Z.abs_neq by lia.
          change INT_MAX with Int.max_signed in *.
          change Int.max_signed with 2147483647%Z in *.
          change INT_MIN with Int.min_signed in *.
          change Int.min_signed with (-2147483648)%Z in *.
          lia.
      }
      split.
      * destruct Hab. lia.
      * exists 11%nat.
        repeat split.
        -- destruct Hab. lia.
        -- replace (10 ^ Z.of_nat 11) with 100000000000%Z by reflexivity.
           destruct Hab. lia.
        -- lia.
        -- destruct Hab. lia.
        -- destruct Hab. lia.
Qed. 

Lemma proof_of_p108_count_nums_entail_wit_4 : p108_count_nums_entail_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold digit_scan_state in H6.
      destruct H6 as [Horig [fuel [Hcur [Hfuel [Hsum [Hbound Heq]]]]]].
      destruct fuel as [|fuel'].
      * replace (10 ^ Z.of_nat 0) with 1 in Hfuel by reflexivity.
        lia.
      * assert (Hwltb : (w <? 10) = false) by (apply Z.ltb_ge; lia).
        simpl in Heq.
        rewrite Hwltb in Heq.
        unfold digit_scan_state.
        split; [assumption|].
        exists fuel'.
        repeat split.
        -- apply Z.quot_pos; lia.
        -- assert (Hdecomp : w = 10 * (w ÷ 10) + w % 10) by (apply Z.quot_rem; lia).
           assert (Hqnonneg : 0 <= w ÷ 10) by (apply Z.quot_pos; lia).
           assert (Hrem : 0 <= w % 10 < 10) by (apply Z.rem_bound_pos; lia).
           lia.
        --
           rewrite Nat2Z.inj_succ in Hfuel.
           rewrite Z.pow_succ_r in Hfuel by lia.
           apply Z.quot_lt_upper_bound; lia.
        -- assert (Hrem : 0 <= w % 10 < 10) by (apply Z.rem_bound_pos; lia).
           lia.
        -- assert (Hdecomp : w = 10 * (w ÷ 10) + w % 10) by (apply Z.quot_rem; lia).
           assert (Hqnonneg : 0 <= w ÷ 10) by (apply Z.quot_pos; lia).
           assert (Hrem : 0 <= w % 10 < 10) by (apply Z.rem_bound_pos; lia).
           lia.
        -- rewrite Z.quot_div_nonneg by lia.
           rewrite Z.rem_mod_nonneg by lia.
           exact Heq.
Qed. 

Lemma proof_of_p108_count_nums_entail_wit_6 : p108_count_nums_entail_wit_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold digit_scan_state in H6.
      destruct H6 as [_ [fuel [Hcur _]]].
      lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold digit_scan_state in H6.
      destruct H6 as [_ [fuel [Hcur [_ [_ [_ Heq]]]]]].
      assert (Hwltb : (w <? 10) = true) by (apply Z.ltb_lt; lia).
      assert (Hnotpos : ((Znth i input_l 0) >? 0) = false).
      {
        destruct (Z.gtb_spec (Znth i input_l 0) 0); lia.
      }
      destruct fuel; simpl in Heq; rewrite ?Hwltb in Heq;
        unfold sum_digits; rewrite Hnotpos; exact Heq.
    + dump_pre_spatial. assumption.
Qed. 

Lemma proof_of_p108_count_nums_entail_wit_7_1 : p108_count_nums_entail_wit_7_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold count_nums_prefix in *.
      destruct H8 as [Hi Hnum].
      split.
      * rewrite Hlen. lia.
      * subst num.
        unfold count_nums_impl.
        rewrite (sublist_split 0 (i + 1) i input_l) by lia.
        rewrite filter_app.
        rewrite length_app.
        rewrite (sublist_single 0 i input_l) by lia.
        simpl.
        rewrite <- H7.
        assert (Hgtb : (sum >? 0) = true) by (apply Z.gtb_lt; lia).
        rewrite Hgtb.
        rewrite Nat2Z.inj_add.
        simpl.
        lia.
Qed. 

Lemma proof_of_p108_count_nums_entail_wit_7_2 : p108_count_nums_entail_wit_7_2.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold count_nums_prefix in *.
      destruct H8 as [Hi Hnum].
      split.
      * rewrite Hlen. lia.
      * subst num.
        unfold count_nums_impl.
        rewrite (sublist_split 0 (i + 1) i input_l) by lia.
        rewrite filter_app.
        rewrite length_app.
        rewrite (sublist_single 0 i input_l) by lia.
        simpl.
        rewrite <- H7.
        assert (Hgtb : (sum >? 0) = false).
        {
          destruct (Z.gtb_spec sum 0); lia.
        }
        rewrite Hgtb.
        rewrite Nat2Z.inj_add.
        simpl.
        lia.
Qed. 

Lemma proof_of_p108_count_nums_return_wit_1 : p108_count_nums_return_wit_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  split_pure_spatial.
  - cancel (IntArray.full n_pre n_size_pre input_l).
  - dump_pre_spatial.
    unfold problem_108_spec.
    match goal with
    | Hprefix : count_nums_prefix _ _ _ |- _ =>
        unfold count_nums_prefix in Hprefix;
        destruct Hprefix as [_ Hnum]
    end.
    assert (Hi : i = Zlength input_l) by (rewrite Hlen in *; lia).
    rewrite Hnum.
    subst i.
    replace (sublist 0 (Zlength input_l) input_l) with input_l.
    + reflexivity.
    + unfold sublist.
      simpl.
      rewrite firstn_all2 by (rewrite Zlength_correct; lia).
      reflexivity.
Qed. 

Lemma proof_of_p108_count_nums_partial_solve_wit_3_pure : p108_count_nums_partial_solve_wit_3_pure.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  split_pures.
  - dump_pre_spatial.
    match goal with
    | Hrange : count_nums_int_range input_l |- _ =>
        unfold count_nums_int_range in Hrange;
        pose proof (Hrange i) as Hval;
        rewrite Hlen in Hval;
        specialize (Hval ltac:(lia));
        lia
    end.
  - dump_pre_spatial.
    match goal with
    | Hrange : count_nums_int_range input_l |- _ =>
        unfold count_nums_int_range in Hrange;
        pose proof (Hrange i) as Hval;
        rewrite Hlen in Hval;
        specialize (Hval ltac:(lia));
        lia
    end.
Qed. 
