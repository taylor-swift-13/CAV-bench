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
From SimpleC.EE.CAV.verify_20260701_055039163_p155_even_odd_count Require Import p155_even_odd_count_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p155_even_odd_count.
Local Open Scope sac.

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof.
  pre_process.
Qed. 

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof.
  pre_process.
Qed. 

Lemma proof_of_p155_even_odd_count_entail_wit_1_1 : p155_even_odd_count_entail_wit_1_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; lia).
    dump_pre_spatial.
    subst retval.
    unfold Zabs in *.
    unfold digit_count_state.
    repeat split; try lia.
    exists (Z.to_nat (Z.abs num_pre) + 1)%nat.
    split.
    + right.
      rewrite Nat2Z.inj_add.
      simpl.
      rewrite Z2Nat.id by apply Z.abs_nonneg.
      lia.
    + split.
      * unfold count_result_c, c_digits.
        destruct (Z.abs num_pre =? 0) eqn:Habs.
        -- apply Z.eqb_eq in Habs.
           lia.
        -- reflexivity.
      * assert (Hlen: forall fuel n, Zlength (c_digits_fuel fuel n) <= Z.of_nat fuel).
        { induction fuel as [| fuel IH]; intros n; simpl.
          - rewrite Zlength_nil.
            lia.
          - destruct (Z.abs n =? 0) eqn:Hzero.
            + rewrite Zlength_nil.
              lia.
            + rewrite Zlength_cons.
              specialize (IH (Z.quot (Z.abs n) 10)).
              lia. }
        eapply Z.le_trans.
        -- apply Hlen.
        -- rewrite Nat2Z.inj_add.
           simpl.
           rewrite Z2Nat.id by apply Z.abs_nonneg.
           lia.
Qed. 

Lemma proof_of_p155_even_odd_count_entail_wit_1_2 : p155_even_odd_count_entail_wit_1_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; lia).
    dump_pre_spatial.
    subst retval.
    unfold Zabs in *.
    unfold digit_count_state.
    repeat split; try lia.
    exists O.
    split.
    + left.
      reflexivity.
    + split.
      * unfold count_result_c, c_digits.
        simpl.
        destruct (Z.abs num_pre =? 0) eqn:Habs.
        -- reflexivity.
        -- apply Z.eqb_neq in Habs.
           lia.
      * simpl.
        lia.
Qed. 

Lemma proof_of_p155_even_odd_count_entail_wit_2 : p155_even_odd_count_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; lia); try (dump_pre_spatial; assumption).
    + dump_pre_spatial.
      pose proof (Z.rem_bound_pos w 10 ltac:(lia) ltac:(lia)).
      lia.
    + dump_pre_spatial.
      pose proof (Z.rem_bound_pos w 10 ltac:(lia) ltac:(lia)).
      lia.
Qed. 

Lemma proof_of_p155_even_odd_count_entail_wit_3_1 : p155_even_odd_count_entail_wit_3_1.
Proof.
  pre_process.
  unfold Zabs in *.
  assert (Hquot_nonneg: 0 <= w ÷ 10).
  { apply Z.quot_pos; lia. }
  assert (Hquot_abs: w ÷ 10 <= Z.abs num_pre).
  { apply Z.quot_le_upper_bound; lia. }
  assert (Hstep: digit_count_state num_pre (w ÷ 10) n2 (n1 + 1)).
  { unfold digit_count_state in H12.
    destruct H12 as [Hw_nonneg [Heven_nonneg [Hodd_nonneg [fuel [Hfuel [Hcount Hlen]]]]]].
    destruct Hfuel as [Hw_zero | Hfuel].
    - lia.
    - destruct fuel as [| fuel'].
      + simpl in Hfuel.
        lia.
      + assert (Habsw: Z.abs w = w) by lia.
        assert (Hwneq: (w =? 0) = false) by (apply Z.eqb_neq; lia).
        simpl in Hcount, Hlen.
        rewrite Habsw in Hcount, Hlen.
        rewrite Hwneq in Hcount, Hlen.
        simpl in Hcount.
        rewrite <- H7 in Hcount.
        rewrite H in Hcount.
        simpl in Hcount.
        unfold digit_count_state.
        repeat split; try lia.
        exists fuel'.
        split.
        * destruct (Z.eq_dec (w ÷ 10) 0) as [Hzero | Hnonzero].
          -- left; exact Hzero.
          -- right.
             assert (0 < Z.of_nat fuel').
             { rewrite Nat2Z.inj_succ in Hfuel.
               lia. }
             apply Z.quot_lt_upper_bound; lia.
        * split.
          -- exact Hcount.
          -- rewrite Zlength_cons in Hlen.
             lia. }
  assert (Hodd_bound: n1 + 1 <= Z.abs num_pre + 1).
  { pose proof Hstep as Hstep_copy.
    unfold digit_count_state in Hstep_copy.
    destruct Hstep_copy as [_ [Heven_nonneg [_ [fuel [_ [_ Hlen]]]]]].
    pose proof (Zlength_nonneg (c_digits_fuel fuel (w ÷ 10))).
    lia. }
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; lia); try (dump_pre_spatial; assumption).
Qed. 

Lemma proof_of_p155_even_odd_count_entail_wit_3_2 : p155_even_odd_count_entail_wit_3_2.
Proof.
  pre_process.
  unfold Zabs in *.
  assert (Hquot_nonneg: 0 <= w ÷ 10).
  { apply Z.quot_pos; lia. }
  assert (Hquot_abs: w ÷ 10 <= Z.abs num_pre).
  { apply Z.quot_le_upper_bound; lia. }
  assert (Hstep: digit_count_state num_pre (w ÷ 10) (n2 + 1) n1).
  { unfold digit_count_state in H12.
    destruct H12 as [Hw_nonneg [Heven_nonneg [Hodd_nonneg [fuel [Hfuel [Hcount Hlen]]]]]].
    destruct Hfuel as [Hw_zero | Hfuel].
    - lia.
    - destruct fuel as [| fuel'].
      + simpl in Hfuel.
        lia.
      + assert (Habsw: Z.abs w = w) by lia.
        assert (Hwneq: (w =? 0) = false) by (apply Z.eqb_neq; lia).
        simpl in Hcount, Hlen.
        rewrite Habsw in Hcount, Hlen.
        rewrite Hwneq in Hcount, Hlen.
        simpl in Hcount.
        rewrite <- H7 in Hcount.
        assert (Hbranch: (d % 2 =? 1) = false).
        { apply Z.eqb_neq.
          exact H. }
        rewrite Hbranch in Hcount.
        unfold digit_count_state.
        repeat split; try lia.
        exists fuel'.
        split.
        * destruct (Z.eq_dec (w ÷ 10) 0) as [Hzero | Hnonzero].
          -- left; exact Hzero.
          -- right.
             assert (0 < Z.of_nat fuel').
             { rewrite Nat2Z.inj_succ in Hfuel.
               lia. }
             apply Z.quot_lt_upper_bound; lia.
        * split.
          -- exact Hcount.
          -- rewrite Zlength_cons in Hlen.
             lia. }
  assert (Heven_bound: n2 + 1 <= Z.abs num_pre + 1).
  { pose proof Hstep as Hstep_copy.
    unfold digit_count_state in Hstep_copy.
    destruct Hstep_copy as [_ [_ [Hodd_nonneg [fuel [_ [_ Hlen]]]]]].
    pose proof (Zlength_nonneg (c_digits_fuel fuel (w ÷ 10))).
    lia. }
  split_pure_spatial.
  - cancel.
  - split_pures; try (dump_pre_spatial; lia); try (dump_pre_spatial; assumption).
Qed. 

Lemma proof_of_p155_even_odd_count_entail_wit_4 : p155_even_odd_count_entail_wit_4.
Proof.
  pre_process.
  assert (Hw_zero: w = 0) by lia.
  subst w.
  split_pure_spatial.
  - cancel (IntArray.undef_full retval_2 2).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval_2).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "size")) # Int |-> 2).
  - split_pures; try (dump_pre_spatial; lia); try (dump_pre_spatial; assumption).
Qed. 

Lemma proof_of_p155_even_odd_count_entail_wit_5 : p155_even_odd_count_entail_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - sep_apply_l_atomic (IntArray.seg_single data 0 n2).
    replace (0 + 1) with 1 by lia.
    cancel (IntArray.seg data 0 1 (n2 :: nil)).
    cancel (IntArray.undef_seg data 1 2).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 2).
  - split_pures; try (dump_pre_spatial; lia); try (dump_pre_spatial; assumption).
Qed. 

Lemma proof_of_p155_even_odd_count_entail_wit_6 : p155_even_odd_count_entail_wit_6.
Proof.
  pre_process.
  assert (Hdigits_eq: forall fuel n,
             c_digits_fuel fuel (Z.abs n) = to_digits_fuel_nonzero fuel n).
  { induction fuel as [| fuel IH]; intros n; simpl.
    - reflexivity.
    - remember (Z.abs n) as p.
      assert (Hp_nonneg: 0 <= p) by (subst p; apply Z.abs_nonneg).
      rewrite Z.abs_eq by exact Hp_nonneg.
      destruct (p =? 0) eqn:Hzero.
      + reflexivity.
      + rewrite Z.rem_mod_nonneg by lia.
        rewrite Z.quot_div_nonneg by lia.
        f_equal.
        rewrite <- (IH (p / 10)).
        replace (Z.abs (p / 10)) with (p / 10).
        * reflexivity.
        * rewrite Z.abs_eq.
          -- reflexivity.
          -- apply Z.div_pos; lia. }
  assert (Hdigits_nonneg: forall fuel n,
             0 <= n ->
             Forall (fun d => 0 <= d) (c_digits_fuel fuel n)).
  { induction fuel as [| fuel IH]; intros n Hn; simpl.
    - constructor.
    - destruct (Z.abs n =? 0) eqn:Hzero.
      + constructor.
      + constructor.
        * pose proof (Z.rem_bound_pos (Z.abs n) 10 ltac:(apply Z.abs_nonneg) ltac:(lia)).
          lia.
        * apply IH.
          apply Z.quot_pos; [apply Z.abs_nonneg | lia]. }
  assert (Hcount_acc: forall l e o,
             Forall (fun d => 0 <= d) l ->
             count_digits_c l (Z.of_nat e) (Z.of_nat o) =
             let '(e', o') := count_digits_acc l (e, o) in
             (Z.of_nat e', Z.of_nat o')).
  { induction l as [| h t IH]; intros e o Hall; simpl.
    - reflexivity.
    - inversion Hall as [| ? ? Hh Ht]; subst.
      rewrite Z.rem_mod_nonneg by lia.
      rewrite Zmod_even.
      destruct (Z.even h) eqn:Heven; simpl.
      + replace (Z.of_nat e + 1) with (Z.of_nat (S e)) by lia.
        apply IH.
        exact Ht.
      + replace (Z.of_nat o + 1) with (Z.of_nat (S o)) by lia.
        apply IH.
        exact Ht. }
  assert (Hcount_result: forall num,
             count_result_c num =
             let '(even, odd) := even_odd_count_impl num in
             (Z.of_nat even, Z.of_nat odd)).
  { intro num.
    unfold count_result_c, even_odd_count_impl.
    assert (Hdigits: c_digits num = to_digits num).
    { unfold c_digits, to_digits.
      destruct (Z.abs num =? 0) eqn:Hzero.
      - reflexivity.
      - apply Hdigits_eq. }
    rewrite Hdigits.
    change (count_digits_c (to_digits num) 0 0) with
      (count_digits_c (to_digits num) (Z.of_nat O) (Z.of_nat O)).
    apply Hcount_acc.
    rewrite <- Hdigits.
    unfold c_digits.
    destruct (Z.abs num =? 0) eqn:Hzero.
    - repeat constructor; lia.
    - apply Hdigits_nonneg.
      apply Z.abs_nonneg. }
  assert (Hspec: problem_155_spec num_pre (n2 :: n1 :: nil)).
  { unfold digit_count_state in H8.
    destruct H8 as [_ [_ [_ [fuel [_ [Hcount _]]]]]].
    assert (Hfuel_zero: c_digits_fuel fuel 0 = nil).
    { destruct fuel; reflexivity. }
    rewrite Hfuel_zero in Hcount.
    simpl in Hcount.
    specialize (Hcount_result num_pre).
    rewrite <- Hcount in Hcount_result.
    destruct (even_odd_count_impl num_pre) as [even odd] eqn:Himpl.
    simpl in Hcount_result.
    inversion Hcount_result; subst.
    unfold problem_155_spec.
    exists even, odd.
    split; [reflexivity | symmetry; exact Himpl]. }
  split_pure_spatial.
  - replace (1 + 1) with 2 by lia.
    change (n2 :: nil ++ n1 :: nil) with (n2 :: n1 :: nil).
    sep_apply_l_atomic (IntArray.seg_to_full data 0 2 (n2 :: n1 :: nil)).
    replace (data + 0 * sizeof ( INT )) with data by lia.
    replace (2 - 0) with 2 by lia.
    cancel (IntArray.full data 2 (n2 :: n1 :: nil)).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 2).
  - split_pures; try (dump_pre_spatial; lia); try (dump_pre_spatial; assumption).
Qed. 

Lemma proof_of_p155_even_odd_count_return_wit_1 : p155_even_odd_count_return_wit_1.
Proof.
  pre_process.
  Exists (n2 :: n1 :: nil) 2 data_2.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data_2).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 2).
    cancel (IntArray.full data_2 2 (n2 :: n1 :: nil)).
  - split_pures; try (dump_pre_spatial; lia); try (dump_pre_spatial; assumption).
    dump_pre_spatial.
    simpl.
    rewrite Zlength_cons.
    rewrite Zlength_cons.
    rewrite Zlength_nil.
    lia.
Qed. 
