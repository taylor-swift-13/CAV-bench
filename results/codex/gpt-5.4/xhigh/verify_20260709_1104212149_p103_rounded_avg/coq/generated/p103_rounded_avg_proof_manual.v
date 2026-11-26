Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
Require Import Lia.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260709_1104212149_p103_rounded_avg Require Import p103_rounded_avg_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import base_conversion_lib.
Require Import p103_rounded_avg.
Local Open Scope sac.

Lemma proof_of_p103_rounded_avg_entail_wit_1 : p103_rounded_avg_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial.
      unfold avg_103.
      rewrite BinInt.Z.quot_div_nonneg by lia.
      reflexivity.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      apply BinInt.Z.quot_str_pos.
      lia.
    + dump_pre_spatial.
      rewrite BinInt.Z.quot_div_nonneg by lia.
      assert (Hdiv_le : (n_pre + m_pre) / 2 <= n_pre + m_pre).
      { apply Z.div_le_upper_bound; lia. }
      lia.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      apply BinInt.Z.quot_pos; lia.
    + dump_pre_spatial.
      unfold binary_count_state, base_count_state.
      repeat split; try (apply BinInt.Z.quot_pos; lia); lia.
Qed.

Lemma proof_of_p103_rounded_avg_entail_wit_3 : p103_rounded_avg_entail_wit_3.
Proof.
  pre_process.
  assert (t = 0) by lia.
  subst t.
  sep_apply CharArray.undef_full_to_undef_seg.
  unfold repeat_Z.
  simpl.
  rewrite (CharArray.full_empty retval 0).
  split_pure_spatial.
  - cancel (CharArray.undef_seg retval 0 (digits + 1)).
  - split_pures; dump_pre_spatial; try tauto; try reflexivity; try lia.
Qed.

Lemma proof_of_p103_rounded_avg_entail_wit_4 : p103_rounded_avg_entail_wit_4.
Proof.
  pre_process.
  rewrite repeat_Z_tail.
  split_pure_spatial.
  - cancel (CharArray.full out (i + 1) (repeat_Z 0 i ++ 0 :: nil)).
    cancel (CharArray.undef_seg out (i + 1) (total + 1)).
  - split_pures; dump_pre_spatial; try tauto; try reflexivity; try lia.
  - lia.
Qed.

Lemma proof_of_p103_rounded_avg_return_wit_2 : p103_rounded_avg_return_wit_2.
Proof.
  pre_process.
  Exists (45 :: 49 :: nil) 2.
  rewrite (CharArray.undef_seg_empty retval 3).
  split_pure_spatial.
  - change (((45 :: 49 :: nil) ++ 0 :: nil)%list) with (45 :: 49 :: 0 :: nil).
    cbv [CharArray.full store_array store_array_rec].
    split_pure_spatial.
    + cancel.
      change
        (((retval + (0 + 1) * sizeof ( CHAR )) # Char |-> 49) **
         ((retval + (0 + 1 + 1) * sizeof ( CHAR )) # Char |-> 0))%sac
        with
        (((retval + 1 * sizeof ( CHAR )) # Char |-> 49) **
         ((retval + 2 * sizeof ( CHAR )) # Char |-> 0))%sac.
      cancel.
    + split_pures; dump_pre_spatial; try reflexivity; try lia.
  - split_pures.
    + dump_pre_spatial.
      intros k [Hk0 Hk1].
      assert (Hk : k = 0 \/ k = 1) by lia.
      destruct Hk as [Hk | Hk].
      * subst k.
        simpl.
        discriminate.
      * subst k.
        simpl.
        discriminate.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      reflexivity.
    + dump_pre_spatial.
      unfold problem_103_spec, rounded_avg_impl.
      assert (Hgtb : (n_pre >? m_pre) = true) by (apply Z.gtb_gt; lia).
      rewrite Hgtb.
      reflexivity.
Qed.

Lemma proof_of_p103_rounded_avg_safety_wit_16 : p103_rounded_avg_safety_wit_16.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (Hlen_le : forall z, 0 < z -> Zlength (base_digits_pos z 2) <= z).
    {
      intros z Hz.
      unfold base_digits_pos.
      replace ((z <=? 0)%Z) with false by (symmetry; apply Z.leb_gt; lia).
      apply (base_digits_ind
               (fun n0 base l => base = 2 -> 0 < n0 -> Zlength l <= n0)).
      - intros n0 base Hbase Heqbase _.
        subst base.
        apply Z.leb_le in Hbase.
        lia.
      - intros n0 base Hbase Hnpos Heqbase Hpos.
        apply Z.leb_gt in Hbase.
        apply Z.leb_le in Hnpos.
        lia.
      - intros n0 base Hbase Hnpos Hlt Heqbase Hpos.
        subst base.
        apply Z.leb_gt in Hbase.
        apply Z.leb_gt in Hnpos.
        apply Z.ltb_lt in Hlt.
        assert (n0 = 1) by lia.
        subst n0.
        cbv [Coq.ZArith.Zcomplements.Zlength].
        simpl.
        lia.
      - intros n0 base Hbase Hnpos Hlt IH Heqbase Hpos.
        subst base.
        apply Z.leb_gt in Hbase.
        apply Z.leb_gt in Hnpos.
        apply Z.ltb_ge in Hlt.
        rewrite Zlength_app.
        cbv [Coq.ZArith.Zcomplements.Zlength] in IH |- *.
        simpl in IH |- *.
        assert (Hdivpos : 0 < n0 / 2) by (apply Z.div_str_pos; lia).
        specialize (IH eq_refl Hdivpos).
        assert (Hdivlt : n0 / 2 < n0) by (apply Z.div_lt; lia).
        lia.
      - reflexivity.
      - exact Hz.
    }
    match goal with
    | Hcount : binary_count_state orig t digits |- _ =>
        unfold binary_count_state, base_count_state in Hcount;
        destruct Hcount as [_ [_ Hcount]]
    end.
    assert (Hlen_t_ge_1 : 1 <= Zlength (base_digits_pos t 2)).
    {
      unfold base_digits_pos.
      replace ((t <=? 0)%Z) with false by (symmetry; apply Z.leb_gt; lia).
      rewrite base_digits_equation.
      replace ((2 <=? 1)%Z) with false by reflexivity.
      replace ((t <=? 0)%Z) with false by (symmetry; apply Z.leb_gt; lia).
      destruct ((t <? 2)%Z) eqn:Hlt.
      - cbv [Coq.ZArith.Zcomplements.Zlength].
        simpl.
        lia.
      - rewrite Zlength_app.
        replace (Zlength ((48 + t mod 2) :: nil)) with 1.
        2:{
          cbv [Coq.ZArith.Zcomplements.Zlength].
          simpl.
          lia.
        }
        pose proof Zlength_nonneg (base_digits (t / 2) 2).
        lia.
    }
    assert (Hlen_orig_le : Zlength (base_digits_pos orig 2) <= orig) by (apply Hlen_le; lia).
    lia.
  - dump_pre_spatial.
    lia.
Qed.

Lemma proof_of_p103_rounded_avg_safety_wit_20 : p103_rounded_avg_safety_wit_20.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (Hlen_le : forall z, 0 < z -> Zlength (base_digits_pos z 2) <= z).
    {
      intros z Hz.
      unfold base_digits_pos.
      replace ((z <=? 0)%Z) with false by (symmetry; apply Z.leb_gt; lia).
      apply (base_digits_ind
               (fun n0 base l => base = 2 -> 0 < n0 -> Zlength l <= n0)).
      - intros n0 base Hbase Heqbase _.
        subst base.
        apply Z.leb_le in Hbase.
        lia.
      - intros n0 base Hbase Hnpos Heqbase Hpos.
        apply Z.leb_gt in Hbase.
        apply Z.leb_le in Hnpos.
        lia.
      - intros n0 base Hbase Hnpos Hlt Heqbase Hpos.
        subst base.
        apply Z.leb_gt in Hbase.
        apply Z.leb_gt in Hnpos.
        apply Z.ltb_lt in Hlt.
        assert (n0 = 1) by lia.
        subst n0.
        cbv [Coq.ZArith.Zcomplements.Zlength].
        simpl.
        lia.
      - intros n0 base Hbase Hnpos Hlt IH Heqbase Hpos.
        subst base.
        apply Z.leb_gt in Hbase.
        apply Z.leb_gt in Hnpos.
        apply Z.ltb_ge in Hlt.
        rewrite Zlength_app.
        cbv [Coq.ZArith.Zcomplements.Zlength] in IH |- *.
        simpl in IH |- *.
        assert (Hdivpos : 0 < n0 / 2) by (apply Z.div_str_pos; lia).
        specialize (IH eq_refl Hdivpos).
        assert (Hdivlt : n0 / 2 < n0) by (apply Z.div_lt; lia).
        lia.
      - reflexivity.
      - exact Hz.
    }
    match goal with
    | Hcount : binary_count_state orig t digits |- _ =>
        unfold binary_count_state, base_count_state in Hcount;
        destruct Hcount as [Ht_nonneg [_ Hcount]]
    end.
    assert (Ht0 : t = 0) by lia.
    subst t.
    assert (Hlen0 : Zlength (base_digits_pos 0 2) = 0).
    {
      cbv [base_digits_pos Coq.ZArith.Zcomplements.Zlength].
      simpl.
      reflexivity.
    }
    assert (Hlen_orig_le : Zlength (base_digits_pos orig 2) <= orig) by (apply Hlen_le; lia).
    lia.
  - dump_pre_spatial.
    lia.
Qed.

Lemma proof_of_p103_rounded_avg_safety_wit_24 : p103_rounded_avg_safety_wit_24.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (Hlen_le : forall z, 0 < z -> Zlength (base_digits_pos z 2) <= z).
    {
      intros z Hz.
      unfold base_digits_pos.
      replace ((z <=? 0)%Z) with false by (symmetry; apply Z.leb_gt; lia).
      apply (base_digits_ind
               (fun n0 base l => base = 2 -> 0 < n0 -> Zlength l <= n0)).
      - intros n0 base Hbase Heqbase _.
        subst base.
        apply Z.leb_le in Hbase.
        lia.
      - intros n0 base Hbase Hnpos Heqbase Hpos.
        apply Z.leb_gt in Hbase.
        apply Z.leb_le in Hnpos.
        lia.
      - intros n0 base Hbase Hnpos Hlt Heqbase Hpos.
        subst base.
        apply Z.leb_gt in Hbase.
        apply Z.leb_gt in Hnpos.
        apply Z.ltb_lt in Hlt.
        assert (n0 = 1) by lia.
        subst n0.
        cbv [Coq.ZArith.Zcomplements.Zlength].
        simpl.
        lia.
      - intros n0 base Hbase Hnpos Hlt IH Heqbase Hpos.
        subst base.
        apply Z.leb_gt in Hbase.
        apply Z.leb_gt in Hnpos.
        apply Z.ltb_ge in Hlt.
        rewrite Zlength_app.
        cbv [Coq.ZArith.Zcomplements.Zlength] in IH |- *.
        simpl in IH |- *.
        assert (Hdivpos : 0 < n0 / 2) by (apply Z.div_str_pos; lia).
        specialize (IH eq_refl Hdivpos).
        assert (Hdivlt : n0 / 2 < n0) by (apply Z.div_lt; lia).
        lia.
      - reflexivity.
      - exact Hz.
    }
    match goal with
    | Hcount : binary_count_state orig 0 digits |- _ =>
        unfold binary_count_state, base_count_state in Hcount;
        destruct Hcount as [_ [_ Hcount]]
    end.
    assert (Hlen0 : Zlength (base_digits_pos 0 2) = 0).
    {
      cbv [base_digits_pos Coq.ZArith.Zcomplements.Zlength].
      simpl.
      reflexivity.
    }
    assert (Hlen_orig_le : Zlength (base_digits_pos orig 2) <= orig) by (apply Hlen_le; lia).
    lia.
  - dump_pre_spatial.
    lia.
Qed.

Lemma proof_of_p103_rounded_avg_safety_wit_28 : p103_rounded_avg_safety_wit_28.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (Hmod : 0 <= Z.rem num 2 < 2) by (apply Z.rem_bound_pos; lia).
    assert (Hchar : 48 <= 48 + Z.rem num 2 <= 49) by lia.
    destruct Hchar as [_ Hchar_hi].
    eapply Z.le_trans; [exact Hchar_hi | lia].
  - dump_pre_spatial.
    assert (Hmod : 0 <= Z.rem num 2 < 2) by (apply Z.rem_bound_pos; lia).
    assert (Hchar : 48 <= 48 + Z.rem num 2 <= 49) by lia.
    destruct Hchar as [Hchar_lo _].
    lia.
Qed.

Lemma proof_of_p103_rounded_avg_entail_wit_2 : p103_rounded_avg_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    + dump_pre_spatial.
      congruence.
    + dump_pre_spatial.
      congruence.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      apply BinInt.Z.quot_pos; lia.
    + dump_pre_spatial.
      assert
        (Hstep_len :
           forall n,
             0 < n ->
             Zlength (base_digits_pos n 2) =
             Zlength (base_digits_pos (n ÷ 2) 2) + 1).
      {
        intros n Hn.
        destruct (Z_lt_ge_dec n 2) as [Hlt | Hge].
        - assert (n = 1) by lia.
          subst n.
          cbv [base_digits_pos Coq.ZArith.Zcomplements.Zlength].
          simpl.
          reflexivity.
        - unfold base_digits_pos.
          replace ((n <=? 0)%Z) with false by (symmetry; apply Z.leb_gt; lia).
          rewrite base_digits_equation.
          replace ((2 <=? 1)%Z) with false by reflexivity.
          replace ((n <=? 0)%Z) with false by (symmetry; apply Z.leb_gt; lia).
          replace ((n <? 2)%Z) with false by (symmetry; apply Z.ltb_ge; lia).
          rewrite Z.quot_div_nonneg by lia.
          rewrite Zlength_app.
          replace (Zlength ((48 + n mod 2) :: nil)) with 1.
          2:{
            cbv [Coq.ZArith.Zcomplements.Zlength].
            simpl.
            lia.
          }
          unfold base_digits_pos.
          replace ((n / 2 <=? 0)%Z) with false by (symmetry; apply Z.leb_gt; apply Z.div_str_pos; lia).
          lia.
      }
      match goal with
      | Hcount0 : binary_count_state orig t digits |- _ =>
          pose proof Hcount0 as Hcount_eq
      end.
      unfold binary_count_state, base_count_state in Hcount_eq.
      destruct Hcount_eq as [_ [_ Hcount_eq]].
      split.
      * apply BinInt.Z.quot_pos; lia.
      * split.
        -- lia.
        -- rewrite (Hstep_len t) in Hcount_eq by lia.
           lia.
Qed.

Lemma proof_of_p103_rounded_avg_entail_wit_5 : p103_rounded_avg_entail_wit_5.
Proof.
  pre_process.
  assert (Hi : i = total + 1) by lia.
  subst i.
  rewrite (CharArray.undef_seg_empty out (total + 1)).
  Exists (repeat_Z 0 total).
  rewrite repeat_Z_tail.
  split_pure_spatial.
  - unfold repeat_Z, naive_C_Rules.repeat_Z.
    cancel.
  - split_pures.
    + dump_pre_spatial.
      congruence.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      assumption.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      unfold repeat_Z.
      rewrite Zlength_correct, repeat_length.
      rewrite Z2Nat.id by lia.
      reflexivity.
    + dump_pre_spatial.
      unfold binary_fill_full_state, base_fill_state.
      exists nil.
      split.
      * split.
        -- lia.
        -- split.
           ++ lia.
           ++ split.
              ** match goal with
                 | Hcount : binary_count_state orig 0 total |- _ =>
                     unfold binary_count_state, base_count_state in Hcount;
                     destruct Hcount as [_ [_ Hcount]]
                 end.
                 assert (Hlen0 : Zlength (base_digits_pos 0 2) = 0).
                 {
                   cbv [base_digits_pos Coq.ZArith.Zcomplements.Zlength].
                   simpl.
                   reflexivity.
                 }
                 rewrite Hlen0 in Hcount.
                 lia.
              ** unfold base_digits_pos.
                 replace ((orig <=? 0)%Z) with false by (symmetry; apply Z.leb_gt; lia).
                 rewrite app_nil_r.
                 reflexivity.
      * rewrite app_nil_r.
        reflexivity.
  - lia.
Qed.
