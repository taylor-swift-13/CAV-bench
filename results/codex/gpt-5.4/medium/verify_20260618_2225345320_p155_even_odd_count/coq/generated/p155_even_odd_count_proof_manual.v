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
From SimpleC.EE.CAV.verify_20260618_2225345320_p155_even_odd_count Require Import p155_even_odd_count_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Require Import p155_even_odd_count.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof.
  intros x_pre.
  repeat (split_pure_spatial || split_pures).
  - Intros_p Hge.
    Intros_p Hmin.
    Intros_p Hmax.
    cancel.
  - Intros_p Hge.
    Intros_p Hmin.
    Intros_p Hmax.
    dump_pre_spatial.
    change (x_pre = Z.abs x_pre).
    symmetry.
    apply Z.abs_eq.
    lia.
Qed.

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof.
  intros x_pre.
  repeat (split_pure_spatial || split_pures).
  - Intros_p Hlt.
    Intros_p Hmin.
    Intros_p Hmax.
    cancel.
  - Intros_p Hlt.
    Intros_p Hmin.
    Intros_p Hmax.
    dump_pre_spatial.
    change (- x_pre = Z.abs x_pre).
    symmetry.
    apply Z.abs_neq.
    lia.
Qed.

Lemma proof_of_p155_even_odd_count_entail_wit_1_1 : p155_even_odd_count_entail_wit_1_1.
Proof.
  intros num_pre retval.
  split_pure_spatial.
  - Intros_p Hneq.
    Intros_p Hretval.
    unfold Zabs in Hretval.
    Intros_p Hmin.
    Intros_p Hmax.
    Intros_p Hbound.
    cancel.
  - Intros_p Hneq.
    Intros_p Hretval.
    unfold Zabs in Hretval.
    Intros_p Hmin.
    Intros_p Hmax.
    Intros_p Hbound.
    repeat split_pures; try (dump_pre_spatial; lia).
    dump_pre_spatial.
    assert (Hfuel_len : forall fuel n, Zlength (c_digits_fuel fuel n) <= Z.of_nat fuel).
    {
      induction fuel; intros n; simpl.
      - rewrite Zlength_nil. lia.
      - destruct ((Z.abs n =? 0)%Z) eqn:Hz.
        + rewrite Zlength_nil. lia.
        + rewrite Zlength_cons. specialize (IHfuel (Z.quot (Z.abs n) 10)). lia.
    }
    unfold digit_count_state.
    repeat split; try lia.
    exists (Z.to_nat retval + 1)%nat.
    split.
    + right. rewrite Nat2Z.inj_add. simpl. lia.
    + split.
      * unfold count_result_c, c_digits.
        rewrite <- Hretval.
        destruct ((retval =? 0)%Z) eqn:Hz'.
        -- apply Z.eqb_eq in Hz'. lia.
        -- reflexivity.
      * specialize (Hfuel_len (Z.to_nat retval + 1)%nat retval).
        rewrite Nat2Z.inj_add in Hfuel_len.
        simpl in Hfuel_len.
        rewrite Z2Nat.id in Hfuel_len by lia.
        lia.
Qed.

Lemma proof_of_p155_even_odd_count_entail_wit_1_2 : p155_even_odd_count_entail_wit_1_2.
Proof.
  intros num_pre retval.
  split_pure_spatial.
  - Intros_p Hz.
    Intros_p Hretval.
    unfold Zabs in Hretval.
    Intros_p Hmin.
    Intros_p Hmax.
    Intros_p Hbound.
    cancel.
  - Intros_p Hz.
    Intros_p Hretval.
    unfold Zabs in Hretval.
    Intros_p Hmin.
    Intros_p Hmax.
    Intros_p Hbound.
    repeat split_pures; try (dump_pre_spatial; lia).
    dump_pre_spatial.
    unfold digit_count_state.
    repeat split; try lia.
    exists 0%nat.
    split.
    + left. lia.
    + split.
      * unfold count_result_c, c_digits.
        rewrite <- Hretval.
        destruct ((retval =? 0)%Z) eqn:Hz'.
        -- simpl. reflexivity.
        -- apply Z.eqb_neq in Hz'. lia.
      * rewrite Zlength_nil. lia.
Qed.

Lemma proof_of_p155_even_odd_count_entail_wit_2_1 : p155_even_odd_count_entail_wit_2_1.
Proof.
  intros num_pre n2 n1 d w.
  split_pure_spatial.
  - Intros_p Hpar.
    Intros_p Hwpos.
    Intros_p Hmin.
    Intros_p Hmax.
    Intros_p Hbound.
    Intros_p Hwge.
    Intros_p Hdge.
    Intros_p Hdle.
    Intros_p Hn1ge.
    Intros_p Hn2ge.
    Intros_p Hsum.
    Intros_p Hstate.
    cancel.
  - Intros_p Hpar.
    Intros_p Hwpos.
    Intros_p Hmin.
    Intros_p Hmax.
    Intros_p Hbound.
    Intros_p Hwge.
    Intros_p Hdge.
    Intros_p Hdle.
    Intros_p Hn1ge.
    Intros_p Hn2ge.
    Intros_p Hsum.
    Intros_p Hstate.
    repeat split_pures.
    + dump_pre_spatial. exact Hmin.
    + dump_pre_spatial. exact Hmax.
    + dump_pre_spatial. exact Hbound.
    + dump_pre_spatial.
      rewrite Z.quot_div_nonneg by lia.
      apply Z.div_pos; lia.
    + dump_pre_spatial.
      rewrite Z.rem_mod_nonneg by lia.
      apply Z.mod_pos_bound; lia.
    + dump_pre_spatial.
      rewrite Z.rem_mod_nonneg by lia.
      pose proof (Z.mod_pos_bound w 10) as Hm.
      lia.
    + dump_pre_spatial.
      destruct Hstate as [_ [_ [_ [fuel [[Hwzero | Hwlt] [_ Hlen]]]]]].
      { lia. }
      destruct fuel as [| fuel'].
      { lia. }
      assert (Hdigits_len : c_digits_fuel (S fuel') w = Z.rem w 10 :: c_digits_fuel fuel' (w ÷ 10)).
      {
        simpl.
        rewrite Z.abs_eq by lia.
        destruct ((w =? 0)%Z) eqn:Hz0.
        - apply Z.eqb_eq in Hz0. lia.
        - reflexivity.
      }
      rewrite Hdigits_len in Hlen.
      rewrite Zlength_cons in Hlen.
      pose proof (Zlength_nonneg (c_digits_fuel fuel' (w ÷ 10))) as Htail_nonneg.
      lia.
    + dump_pre_spatial. exact Hn2ge.
    + dump_pre_spatial.
      destruct Hstate as [_ [_ [_ [fuel [[Hwzero | Hwlt] [_ Hlen]]]]]].
      { lia. }
      destruct fuel as [| fuel'].
      { lia. }
      assert (Hdigits_len : c_digits_fuel (S fuel') w = Z.rem w 10 :: c_digits_fuel fuel' (w ÷ 10)).
      {
        simpl.
        rewrite Z.abs_eq by lia.
        destruct ((w =? 0)%Z) eqn:Hz0.
        - apply Z.eqb_eq in Hz0. lia.
        - reflexivity.
      }
      rewrite Hdigits_len in Hlen.
      rewrite Zlength_cons in Hlen.
      pose proof (Zlength_nonneg (c_digits_fuel fuel' (w ÷ 10))) as Htail_nonneg.
      lia.
    + dump_pre_spatial.
    destruct Hstate as [_ [_ [_ [fuel [[Hwzero | Hwlt] [Hcount Hlen]]]]]].
    { lia. }
    destruct fuel as [| fuel'].
    { lia. }
    assert (Hdigits : c_digits_fuel (S fuel') w = Z.rem w 10 :: c_digits_fuel fuel' (w ÷ 10)).
    {
      simpl.
      rewrite Z.abs_eq by lia.
      destruct ((w =? 0)%Z) eqn:Hz0.
      - apply Z.eqb_eq in Hz0. lia.
      - reflexivity.
    }
    assert (Hmod10 : w % 10 = Z.rem w 10).
    {
      reflexivity.
    }
    assert (Hrem_bounds : 0 <= Z.rem w 10 <= 9).
    {
      split.
      - apply Z.rem_nonneg; lia.
      - assert (0 <= Z.rem w 10 < 10) by (apply Z.rem_bound_pos; lia).
        lia.
    }
    assert (Hpar_rem : Z.rem (Z.rem w 10) 2 = 1).
    {
      exact Hpar.
    }
    rewrite Hdigits in Hcount.
    rewrite Hdigits in Hlen.
    simpl in Hcount.
    assert (Heqb_true : Z.eqb (Z.rem (Z.rem w 10) 2) 1 = true).
    {
      apply Z.eqb_eq.
      exact Hpar_rem.
    }
    rewrite Heqb_true in Hcount.
    rewrite Zlength_cons in Hlen.
    unfold digit_count_state.
    split.
    { rewrite Z.quot_div_nonneg by lia. apply Z.div_pos; lia. }
    split.
    { exact Hn2ge. }
    split.
    { lia. }
    exists fuel'.
    split.
    * right.
      assert (Hwle : w <= Z.of_nat fuel') by lia.
      assert (Hfuelpos : 1 <= Z.of_nat fuel') by lia.
      rewrite Z.quot_div_nonneg by lia.
      apply Z.div_lt_upper_bound; lia.
    * split.
      -- exact Hcount.
      -- lia.
Qed.

Lemma proof_of_p155_even_odd_count_entail_wit_2_2 : p155_even_odd_count_entail_wit_2_2.
Proof.
  intros num_pre n2 n1 d w.
  split_pure_spatial.
  - Intros_p Hpar.
    Intros_p Hwpos.
    Intros_p Hmin.
    Intros_p Hmax.
    Intros_p Hbound.
    Intros_p Hwge.
    Intros_p Hdge.
    Intros_p Hdle.
    Intros_p Hn1ge.
    Intros_p Hn2ge.
    Intros_p Hsum.
    Intros_p Hstate.
    cancel.
  - Intros_p Hpar.
    Intros_p Hwpos.
    Intros_p Hmin.
    Intros_p Hmax.
    Intros_p Hbound.
    Intros_p Hwge.
    Intros_p Hdge.
    Intros_p Hdle.
    Intros_p Hn1ge.
    Intros_p Hn2ge.
    Intros_p Hsum.
    Intros_p Hstate.
    repeat split_pures.
    + dump_pre_spatial. exact Hmin.
    + dump_pre_spatial. exact Hmax.
    + dump_pre_spatial. exact Hbound.
    + dump_pre_spatial.
      rewrite Z.quot_div_nonneg by lia.
      apply Z.div_pos; lia.
    + dump_pre_spatial.
      rewrite Z.rem_mod_nonneg by lia.
      apply Z.mod_pos_bound; lia.
    + dump_pre_spatial.
      rewrite Z.rem_mod_nonneg by lia.
      pose proof (Z.mod_pos_bound w 10) as Hm.
      lia.
    + dump_pre_spatial. exact Hn1ge.
    + dump_pre_spatial.
      destruct Hstate as [_ [_ [_ [fuel [[Hwzero | Hwlt] [_ Hlen]]]]]].
      { lia. }
      destruct fuel as [| fuel'].
      { lia. }
      assert (Hdigits_len : c_digits_fuel (S fuel') w = Z.rem w 10 :: c_digits_fuel fuel' (w ÷ 10)).
      {
        simpl.
        rewrite Z.abs_eq by lia.
        destruct ((w =? 0)%Z) eqn:Hz0.
        - apply Z.eqb_eq in Hz0. lia.
        - reflexivity.
      }
      rewrite Hdigits_len in Hlen.
      rewrite Zlength_cons in Hlen.
      pose proof (Zlength_nonneg (c_digits_fuel fuel' (w ÷ 10))) as Htail_nonneg.
      lia.
    + dump_pre_spatial.
      entailer!.
    + dump_pre_spatial.
    destruct Hstate as [_ [_ [_ [fuel [[Hwzero | Hwlt] [Hcount Hlen]]]]]].
    { lia. }
    destruct fuel as [| fuel'].
    { lia. }
    assert (Hdigits : c_digits_fuel (S fuel') w = Z.rem w 10 :: c_digits_fuel fuel' (w ÷ 10)).
    {
      simpl.
      rewrite Z.abs_eq by lia.
      destruct ((w =? 0)%Z) eqn:Hz0.
      - apply Z.eqb_eq in Hz0. lia.
      - reflexivity.
    }
    assert (Hmod10 : w % 10 = Z.rem w 10).
    {
      reflexivity.
    }
    assert (Hrem_bounds : 0 <= Z.rem w 10 <= 9).
    {
      split.
      - apply Z.rem_nonneg; lia.
      - assert (0 <= Z.rem w 10 < 10) by (apply Z.rem_bound_pos; lia).
        lia.
    }
    assert (Hpar_rem : Z.rem (Z.rem w 10) 2 <> 1).
    {
      intro Hc.
      apply Hpar.
      exact Hc.
    }
    assert (Heqb_false : Z.eqb (Z.rem (Z.rem w 10) 2) 1 = false).
    {
      apply Z.eqb_neq.
      exact Hpar_rem.
    }
    rewrite Hdigits in Hcount.
    rewrite Hdigits in Hlen.
    simpl in Hcount.
    rewrite Heqb_false in Hcount.
    rewrite Zlength_cons in Hlen.
    unfold digit_count_state.
    split.
    { rewrite Z.quot_div_nonneg by lia. apply Z.div_pos; lia. }
    split.
    { lia. }
    split.
    { exact Hn1ge. }
    exists fuel'.
    split.
    * right.
      assert (Hwle : w <= Z.of_nat fuel') by lia.
      assert (Hfuelpos : 1 <= Z.of_nat fuel') by lia.
      rewrite Z.quot_div_nonneg by lia.
      apply Z.div_lt_upper_bound; lia.
    * split.
      -- exact Hcount.
      -- lia.
Qed.

Lemma proof_of_p155_even_odd_count_return_wit_1 : p155_even_odd_count_return_wit_1.
Proof.
  intros num_pre n2 n1 d w retval retval_2.
  pre_process.
  assert (Hw0 : w = 0) by lia.
  subst w.
  destruct H13 as [_ [_ [_ [fuel [_ [Hcount Hlen]]]]]].
  simpl in Hcount.
  assert (Hdigits_nonneg : forall fuel p, 0 <= p -> Forall (fun d => 0 <= d <= 9) (c_digits_fuel fuel p)).
  {
    induction fuel; intros p Hp; simpl.
    - constructor.
    - destruct ((Z.abs p =? 0)%Z) eqn:Hz.
      + constructor.
      + constructor.
        * split.
          -- apply Z.rem_nonneg; lia.
          -- assert (0 <= Z.rem p 10 < 10) by (apply Z.rem_bound_pos; lia).
             lia.
        * apply IHfuel.
          rewrite Z.quot_div_nonneg by lia.
          apply Z.div_pos; lia.
  }
  assert (Hdigits_eq : forall fuel p, 0 <= p -> c_digits_fuel fuel p = to_digits_fuel_nonzero fuel p).
  {
    induction fuel; intros p Hp; simpl.
    - reflexivity.
    - rewrite Z.abs_eq by lia.
      destruct ((p =? 0)%Z) eqn:Hz.
      + reflexivity.
      + rewrite Z.rem_mod_nonneg by lia.
        rewrite Z.quot_div_nonneg by lia.
        f_equal.
        apply IHfuel.
        apply Z.div_pos; lia.
  }
  assert (Hc_digits_eq : c_digits num_pre = to_digits num_pre).
  {
    unfold c_digits, to_digits.
    destruct ((Z.abs num_pre =? 0)%Z) eqn:Hz.
    - reflexivity.
    - apply Hdigits_eq.
      lia.
  }
  assert (Hcount_bridge :
    forall digits even odd,
      Forall (fun d0 => 0 <= d0 <= 9) digits ->
      0 <= even ->
      0 <= odd ->
      count_digits_c digits even odd =
        let acc := count_digits_acc digits (Z.to_nat even, Z.to_nat odd) in
        (Z.of_nat (fst acc), Z.of_nat (snd acc))).
  {
    induction digits as [| d0 digits IH]; intros even odd HForall Heven Hodd.
    - simpl. rewrite !Z2Nat.id by lia. reflexivity.
    - inversion HForall as [| ? ? Hd0 Hrest]; subst.
      simpl count_digits_c.
      simpl count_digits_acc.
      assert (Hdrem : Z.rem d0 2 = d0 mod 2).
      {
        apply Z.rem_mod_nonneg; lia.
      }
      destruct (Z.eqb (Z.rem d0 2) 1) eqn:Heq.
      + assert (Hodd_d0 : Z.odd d0 = true).
        {
          rewrite Zodd_mod.
          rewrite <- Hdrem.
          exact Heq.
        }
        assert (Heven_d0 : Z.even d0 = false).
        {
          rewrite Zeven.Zeven_odd_bool.
          rewrite Hodd_d0.
          reflexivity.
        }
        rewrite Heven_d0.
        specialize (IH even (odd + 1) Hrest Heven).
        replace (Z.to_nat (odd + 1)) with (S (Z.to_nat odd)) in IH by lia.
        exact IH.
      + assert (Heven_d0 : Z.even d0 = true).
        {
          rewrite Zeven.Zeven_odd_bool.
          rewrite Zodd_mod.
          rewrite <- Hdrem.
          apply Bool.negb_true_iff.
          apply Z.eqb_neq in Heq.
          assert (Hdmod_bounds : 0 <= d0 mod 2 < 2).
          {
            apply Z.mod_pos_bound.
            lia.
          }
          destruct (d0 mod 2) eqn:Hdmod; simpl; try reflexivity; lia.
        }
        rewrite Heven_d0.
        specialize (IH (even + 1) odd Hrest).
        replace (Z.to_nat (even + 1)) with (S (Z.to_nat even)) in IH by lia.
        exact IH; lia.
  }
  assert (Hrange_cdigits : Forall (fun d0 => 0 <= d0 <= 9) (c_digits num_pre)).
  {
    unfold c_digits.
    destruct (Z.abs num_pre =? 0) eqn:Hz.
    - constructor; [lia | constructor].
    - apply Hdigits_nonneg.
      lia.
  }
  assert (Hrange_to_digits : Forall (fun d0 => 0 <= d0 <= 9) (to_digits num_pre)).
  {
    rewrite <- Hc_digits_eq.
    exact Hrange_cdigits.
  }
  assert (Hresult_impl :
    count_result_c num_pre =
      let acc := even_odd_count_impl num_pre in
      (Z.of_nat (fst acc), Z.of_nat (snd acc))).
  {
    unfold count_result_c, even_odd_count_impl.
    rewrite Hc_digits_eq.
    apply Hcount_bridge; try lia.
    exact Hrange_to_digits.
  }
  destruct (even_odd_count_impl num_pre) as [even odd] eqn:Heo.
  simpl in Hresult_impl.
  rewrite <- Hcount in Hresult_impl.
  inversion Hresult_impl as [[Hn2 Hn1]].
  Exists (n2 :: n1 :: nil), 2, retval_2.
  split_pure_spatial.
  - sep_apply (IntArray.seg_single retval_2 0 n2).
    sep_apply (IntArray.seg_single retval_2 1 n1).
    sep_apply (IntArray.seg_merge_to_full retval_2 0 1 2 (n2 :: nil) (n1 :: nil)).
    { lia. }
    cancel (IntArray.full retval_2 2 (n2 :: n1 :: nil)).
  - dump_pre_spatial.
    repeat split; try lia.
    + rewrite Zlength_cons, Zlength_cons, Zlength_nil. simpl. lia.
    + unfold problem_155_spec.
      exists even, odd.
      split.
      * subst n2 n1. reflexivity.
      * exact Heo.
Qed.
