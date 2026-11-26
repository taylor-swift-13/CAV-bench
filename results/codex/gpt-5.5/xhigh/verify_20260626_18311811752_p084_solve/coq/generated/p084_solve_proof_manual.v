Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
Require Import Recdef.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260626_18311811752_p084_solve Require Import p084_solve_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import base_conversion_lib.
Require Import binary_digits_lib.
Require Import p084_solve.
Local Open Scope sac.

Lemma proof_of_p084_solve_safety_wit_16 : p084_solve_safety_wit_16.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (0 <= Z.rem x 10 < 10) by (apply Z.rem_bound_pos; lia).
    lia.
  - dump_pre_spatial.
    assert (0 <= Z.rem x 10 < 10) by (apply Z.rem_bound_pos; lia).
    lia.
Qed.

Lemma proof_of_p084_solve_safety_wit_40 : p084_solve_safety_wit_40.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (0 <= Z.rem num 2 < 2) by (apply Z.rem_bound_pos; lia).
    lia.
  - dump_pre_spatial.
    assert (0 <= Z.rem num 2 < 2) by (apply Z.rem_bound_pos; lia).
    lia.
Qed.

Lemma proof_of_p084_solve_entail_wit_1 : p084_solve_entail_wit_1.
Proof.
  pre_process.
  rewrite (CharArray.undef_seg_empty retval 2).
  sep_apply_l_atomic (CharArray.seg_single retval 1 0).
  sep_apply_l_atomic (CharArray.seg_to_full retval 1 2 (0 :: nil)).
  sep_apply_l_atomic (CharArray.seg_single retval 0 48).
  sep_apply_l_atomic (CharArray.seg_to_full retval 0 1 (48 :: nil)).
  replace (retval + 0 * sizeof(CHAR)) with retval by lia.
  replace (1 - 0) with 1 by lia.
  sep_apply_l_atomic (CharArray.full_merge_to_full retval 1 2 (48 :: nil) (0 :: nil)).
  - dump_pre_spatial.
    lia.
  - change (@app Z (@cons Z 48 (@nil Z)) (@cons Z 0 (@nil Z)))
      with (@cons Z 48 (@cons Z 0 (@nil Z))).
    split_pure_spatial.
    + cancel.
    + split_pures;
        try solve [dump_pre_spatial; assumption];
        try solve [dump_pre_spatial; lia].
      * dump_pre_spatial.
        intros k Hk.
        replace k with 0 by lia.
        vm_compute.
        lia.
      * dump_pre_spatial.
        unfold problem_84_spec, decimal_digit_sum.
        subst N_pre.
        reflexivity.
      * dump_pre_spatial.
        unfold problem_84_spec, decimal_digit_sum.
        subst N_pre.
        reflexivity.
Qed.

Lemma proof_of_p084_solve_entail_wit_2 : p084_solve_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures;
      try solve [dump_pre_spatial; assumption];
      try solve [dump_pre_spatial; lia].
    dump_pre_spatial.
    unfold decimal_sum_state, decimal_digit_sum.
    repeat split; try lia.
    exists (Z.to_nat N_pre).
    split; [lia | reflexivity].
Qed.

Lemma proof_of_p084_solve_entail_wit_3 : p084_solve_entail_wit_3.
Proof.
  pre_process.
  assert (Hquot_nonneg: 0 <= Z.quot x 10).
  { apply Z.quot_pos; lia. }
  assert (Hrem_bounds: 0 <= Z.rem x 10 < 10).
  { apply Z.rem_bound_pos; lia. }
  assert (Hrem_le_x: Z.rem x 10 <= x).
  {
    destruct (Z_lt_le_dec x 10) as [Hlt | Hge].
    - rewrite Z.rem_small by lia.
      lia.
    - lia.
  }
  assert (Hquot_lt: Z.quot x 10 < x).
  {
    rewrite Z.quot_div_nonneg by lia.
    apply Z.div_lt; lia.
  }
  assert (Hquot_rem: x = 10 * Z.quot x 10 + Z.rem x 10).
  {
    apply Z.quot_rem'; lia.
  }
  split_pure_spatial.
  - cancel.
  - split_pures;
      try solve [dump_pre_spatial; assumption];
      try solve [dump_pre_spatial; lia].
    dump_pre_spatial.
    unfold decimal_sum_state in H10.
    destruct H10 as [_ [_ [Hsumx_le _]]].
    unfold problem_84_pre in H11.
    lia.
    dump_pre_spatial.
    unfold decimal_sum_state in *.
    destruct H10 as [Hx_nonneg [Hsum_nonneg [Hsumx_le [fuel [Hfuel_le Hfuel_eq]]]]].
    repeat split; try lia.
    assert (Z.rem x 10 + Z.quot x 10 <= x) by nia.
    destruct fuel as [| fuel'].
    + assert (0 < Z.to_nat x)%nat.
      {
        assert (Hzero: 0 <= 0) by lia.
        assert (Hx: 0 <= x) by lia.
        apply (proj1 (Z2Nat.inj_lt 0 x Hzero Hx)).
        lia.
      }
      lia.
    + exists fuel'.
      split.
      * assert (Z.to_nat (Z.quot x 10) < Z.to_nat x)%nat.
        {
          assert (Hq: 0 <= Z.quot x 10) by lia.
          assert (Hx: 0 <= x) by lia.
          apply (proj1 (Z2Nat.inj_lt (Z.quot x 10) x Hq Hx)).
          lia.
        }
        lia.
      * simpl in Hfuel_eq.
        destruct (x <=? 0)%Z eqn:Hxle.
        -- apply Z.leb_le in Hxle.
           lia.
        -- lia.
Qed.

Lemma proof_of_p084_solve_entail_wit_4 : p084_solve_entail_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures;
      try solve [dump_pre_spatial; assumption];
      try solve [dump_pre_spatial; lia].
    dump_pre_spatial.
    unfold decimal_sum_value.
    unfold decimal_sum_state in H10.
    destruct H10 as [_ [_ [_ [fuel [_ Hfuel]]]]].
    assert (x = 0) by lia.
    subst x.
    destruct fuel; simpl in Hfuel.
    + lia.
    + replace (0 <=? 0)%Z with true in Hfuel by reflexivity.
      lia.
Qed.

Lemma proof_of_p084_solve_entail_wit_6 : p084_solve_entail_wit_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures;
      try solve [dump_pre_spatial; assumption];
      try solve [dump_pre_spatial; lia].
    dump_pre_spatial.
    unfold binary_count_state, base_count_state.
    subst bits.
    repeat split; try lia.
Qed.

Lemma proof_of_p084_solve_entail_wit_7 : p084_solve_entail_wit_7.
Proof.
  pre_process.
  assert (Hquot_nonneg: 0 <= Z.quot t 2).
  { apply Z.quot_pos; lia. }
  assert (Hquot_lt: Z.quot t 2 < t).
  {
    rewrite Z.quot_div_nonneg by lia.
    apply Z.div_lt; lia.
  }
  assert (Hrem_bounds_t: 0 <= Z.rem t 2 < 2).
  { apply Z.rem_bound_pos; lia. }
  assert (Hquot_rem_t: t = 2 * Z.quot t 2 + Z.rem t 2).
  { apply Z.quot_rem'; lia. }
  assert (Hlen_step:
    Zlength (base_digits_pos t 2) =
      1 + Zlength (base_digits_pos (Z.quot t 2) 2)).
  {
    unfold base_digits_pos.
    destruct (t <=? 0)%Z eqn:Ht0.
    - apply Z.leb_le in Ht0.
      lia.
    - rewrite base_digits_equation.
      change (2 <=? 1)%Z with false.
      rewrite Ht0.
      destruct (t <? 2)%Z eqn:Htlt.
      + apply Z.ltb_lt in Htlt.
        assert (Z.quot t 2 = 0) as Hq0.
        {
          rewrite Z.quot_div_nonneg by lia.
          apply Z.div_small; lia.
        }
        rewrite Hq0.
        change (0 <=? 0)%Z with true.
        rewrite Zlength_cons, Zlength_nil.
        lia.
      + apply Z.ltb_ge in Htlt.
        destruct (Z.quot t 2 <=? 0)%Z eqn:Hq0.
        * apply Z.leb_le in Hq0.
          lia.
        * rewrite Zlength_app, Zlength_cons, Zlength_nil.
          rewrite Z.quot_div_nonneg by lia.
          lia.
  }
  split_pure_spatial.
  - cancel.
  - split_pures;
      try solve [dump_pre_spatial; assumption];
      try solve [dump_pre_spatial; lia].
    dump_pre_spatial.
    unfold binary_count_state, base_count_state in *.
    destruct H15 as [Ht_nonneg [Hbits_nonneg Hlen]].
    repeat split; try lia.
Qed.

Lemma proof_of_p084_solve_entail_wit_5 : p084_solve_entail_wit_5.
Proof.
  pre_process.
  rewrite (CharArray.undef_seg_empty retval 2).
  sep_apply_l_atomic (CharArray.seg_single retval 1 0).
  sep_apply_l_atomic (CharArray.seg_to_full retval 1 2 (0 :: nil)).
  sep_apply_l_atomic (CharArray.seg_single retval 0 48).
  sep_apply_l_atomic (CharArray.seg_to_full retval 0 1 (48 :: nil)).
  replace (retval + 0 * sizeof(CHAR)) with retval by lia.
  replace (1 - 0) with 1 by lia.
  sep_apply_l_atomic (CharArray.full_merge_to_full retval 1 2 (48 :: nil) (0 :: nil)).
  - dump_pre_spatial.
    lia.
  - change (@app Z (@cons Z 48 (@nil Z)) (@cons Z 0 (@nil Z)))
      with (@cons Z 48 (@cons Z 0 (@nil Z))).
    split_pure_spatial.
    + cancel.
    + split_pures;
        try solve [dump_pre_spatial; assumption];
        try solve [dump_pre_spatial; lia].
      * dump_pre_spatial.
        intros k Hk.
        replace k with 0 by lia.
        vm_compute.
        lia.
      * dump_pre_spatial.
        reflexivity.
      * dump_pre_spatial.
        unfold problem_84_spec, decimal_sum_value in *.
        subst sum.
        rewrite <- H11.
        reflexivity.
Qed.

Lemma proof_of_p084_solve_entail_wit_8 : p084_solve_entail_wit_8.
Proof.
  pre_process.
  sep_apply_l_atomic (CharArray.undef_full_to_undef_seg retval (bits + 1)).
  unfold repeat_Z.
  change (repeat 0 (Z.to_nat 0)) with (@nil Z).
  rewrite (CharArray.full_empty retval 0).
  split_pure_spatial.
  - cancel.
  - split_pures;
      try solve [dump_pre_spatial; assumption];
      try solve [dump_pre_spatial; lia].
    dump_pre_spatial.
    replace t with 0 in H16 by lia.
    assumption.
Qed.

Lemma proof_of_p084_solve_entail_wit_9 : p084_solve_entail_wit_9.
Proof.
  pre_process.
  replace (repeat_Z 0 (i + 1)) with (app (repeat_Z 0 i) (cons 0 nil)).
  2:{
    unfold repeat_Z.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    set (n := Z.to_nat i).
    clearbody n.
    induction n; simpl; [reflexivity | rewrite IHn; reflexivity].
  }
  split_pure_spatial.
  - cancel.
  - split_pures;
      try solve [dump_pre_spatial; assumption];
      try solve [dump_pre_spatial; lia].
Qed.

Lemma proof_of_p084_solve_entail_wit_10 : p084_solve_entail_wit_10.
Proof.
  pre_process.
  assert (Hi: i = total + 1) by lia.
  subst i.
  rewrite (CharArray.undef_seg_empty out (total + 1)).
  replace (repeat_Z 0 (total + 1)) with (app (repeat_Z 0 total) (cons 0 nil)).
  2:{
    unfold repeat_Z.
    replace (Z.to_nat (total + 1)) with (S (Z.to_nat total)) by lia.
    set (n := Z.to_nat total).
    clearbody n.
    induction n; simpl; [reflexivity | rewrite IHn; reflexivity].
  }
  Exists (repeat_Z 0 total).
  split_pure_spatial.
  - cancel.
  - split_pures;
      try solve [dump_pre_spatial; assumption];
      try solve [dump_pre_spatial; lia].
    dump_pre_spatial.
    unfold binary_fill_full_state, base_fill_full_state, base_fill_state,
      binary_count_state, base_count_state in *.
    subst num.
    subst orig.
    subst bits.
    destruct H19 as [_ [_ Hlen]].
    unfold base_digits_pos in Hlen.
    change (0 <=? 0)%Z with true in Hlen.
    simpl in Hlen.
    exists (@nil Z).
    repeat split; try lia.
    + unfold base_digits_pos.
      destruct (sum <=? 0)%Z eqn:Hsum_le.
      * apply Z.leb_le in Hsum_le.
        lia.
      * rewrite Zlength_nil in Hlen.
        lia.
    + unfold base_digits_pos.
      destruct (sum <=? 0)%Z eqn:Hsum_le.
      * apply Z.leb_le in Hsum_le.
        lia.
      * rewrite app_nil_r.
        reflexivity.
    + rewrite app_nil_r.
      reflexivity.
Qed.

Lemma proof_of_p084_solve_entail_wit_11 : p084_solve_entail_wit_11.
Proof.
  pre_process.
  assert (Hquot_nonneg: 0 <= Z.quot num 2).
  { apply Z.quot_pos; lia. }
  assert (Hquot_div: Z.quot num 2 = num / 2).
  { apply Z.quot_div_nonneg; lia. }
  assert (Hquot_le_num: Z.quot num 2 <= num).
  {
    rewrite Hquot_div.
    apply Z.div_le_upper_bound; lia.
  }
  assert (Hrem_bounds: 0 <= Z.rem num 2 < 2).
  { apply Z.rem_bound_pos; lia. }
  assert (Hrem_mod: Z.rem num 2 = num mod 2).
  { rewrite Z.rem_mod_nonneg; lia. }
  assert (Hdigit_signed:
    signed_last_nbits (48 + Z.rem num 2) 8 = 48 + Z.rem num 2).
  { apply signed_last_nbits_eq; lia. }
  unfold binary_fill_full_state, base_fill_full_state, base_fill_state in H21.
  destruct H21 as [suffix [[Hnum_nonneg [Hbits_nonneg [Hbits_len Hdigits]]] Hout]].
  assert (Hbits_pos: bits > 0) by lia.
  assert (Hbase_step:
    base_digits_pos num 2 =
      (base_digits_pos (Z.quot num 2) 2 ++ (48 + Z.rem num 2) :: nil)%list).
  {
    rewrite Hquot_div.
    unfold base_digits_pos.
    destruct (num <=? 0)%Z eqn:Hnum_le.
    - apply Z.leb_le in Hnum_le.
      lia.
    - rewrite base_digits_equation.
      change (2 <=? 1)%Z with false.
      rewrite Hnum_le.
      destruct (num <? 2)%Z eqn:Hnum_lt.
      + apply Z.ltb_lt in Hnum_lt.
        rewrite Z.div_small by lia.
        change (0 <=? 0)%Z with true.
        rewrite Z.rem_small by lia.
        reflexivity.
      + apply Z.ltb_ge in Hnum_lt.
        rewrite Hrem_mod.
        destruct (num / 2 <=? 0)%Z eqn:Hq_le.
        * apply Z.leb_le in Hq_le.
          assert (0 < num / 2).
          { apply Z.div_str_pos; lia. }
          lia.
        * reflexivity.
  }
  assert (Hbits_pred_len:
    bits - 1 = Zlength (base_digits_pos (Z.quot num 2) 2)).
  {
    rewrite Hbits_len, Hbase_step.
    rewrite Zlength_app, Zlength_cons, Zlength_nil.
    lia.
  }
  assert (Hdigits_new:
    base_digits orig 2 =
      (base_digits_pos (Z.quot num 2) 2 ++ (48 + Z.rem num 2) :: suffix)%list).
  {
    rewrite Hdigits, Hbase_step.
    rewrite <- app_assoc.
    simpl.
    reflexivity.
  }
  assert (Hq_digits_pos:
    Z.quot num 2 > 0 ->
    Zlength (base_digits_pos (Z.quot num 2) 2) > 0).
  {
    intro Hq_pos.
    unfold base_digits_pos.
    destruct (Z.quot num 2 <=? 0)%Z eqn:Hq_le.
    - apply Z.leb_le in Hq_le.
      lia.
    - rewrite base_digits_equation.
      change (2 <=? 1)%Z with false.
      rewrite Hq_le.
      destruct (Z.quot num 2 <? 2)%Z.
      + rewrite Zlength_cons, Zlength_nil.
        lia.
      + rewrite Zlength_app, Zlength_cons, Zlength_nil.
        pose proof (Zlength_nonneg (base_digits (Z.quot num 2 / 2) 2)).
        lia.
  }
  assert (Hreplace_repeat:
    forall (n: nat) (s: list Z) (d: Z),
      replace_Znth (Z.of_nat n) d (repeat 0 n ++ 0 :: s)%list =
      (repeat 0 n ++ d :: s)%list).
  {
    induction n; intros s d; simpl.
    - reflexivity.
    - replace (Z.of_nat (S n)) with (Z.of_nat n + 1) by lia.
      rewrite replace_Znth_cons by lia.
      replace (Z.pos (Pos.of_succ_nat n) - 1) with (Z.of_nat n) by lia.
      rewrite IHn.
      reflexivity.
  }
  assert (Hrepeat_tail:
    repeat_Z 0 bits = (repeat_Z 0 (bits - 1) ++ 0 :: nil)%list).
  {
    unfold repeat_Z.
    replace (Z.to_nat bits) with (Z.to_nat (bits - 1) + 1)%nat by lia.
    rewrite repeat_app.
    reflexivity.
  }
  assert (Hpayload:
    replace_Znth (bits - 1) (signed_last_nbits (48 + Z.rem num 2) 8)
      (out_l_2 ++ 0 :: nil)%list =
    ((repeat_Z 0 (bits - 1) ++ (48 + Z.rem num 2) :: suffix) ++ 0 :: nil)%list).
  {
    rewrite Hout, Hdigit_signed, Hrepeat_tail.
    replace (((repeat_Z 0 (bits - 1) ++ 0 :: nil) ++ suffix ++ 0 :: nil)%list)
      with (repeat_Z 0 (bits - 1) ++ 0 :: (suffix ++ 0 :: nil))%list
      by (repeat rewrite <- app_assoc; reflexivity).
    unfold repeat_Z.
    replace (bits - 1) with (Z.of_nat (Z.to_nat (bits - 1))) by lia.
    set (n := Z.to_nat (bits - 1)).
    rewrite Nat2Z.id.
    replace ((((repeat 0 n ++ 0 :: nil) ++ suffix) ++ 0 :: nil)%list)
      with (repeat 0 n ++ 0 :: (suffix ++ 0 :: nil))%list
      by (repeat rewrite <- app_assoc; reflexivity).
    rewrite Hreplace_repeat.
    rewrite <- app_assoc.
    simpl.
    reflexivity.
  }
  rewrite Hpayload.
  Exists (repeat_Z 0 (bits - 1) ++ (48 + Z.rem num 2) :: suffix)%list.
  split_pure_spatial.
  - cancel.
  - split_pures;
      try solve [dump_pre_spatial; assumption];
      try solve [dump_pre_spatial; lia].
    + dump_pre_spatial.
      unfold binary_fill_full_state, base_fill_full_state, base_fill_state.
      exists ((48 + Z.rem num 2) :: suffix).
      repeat split; try lia.
      * exact Hdigits_new.
Qed.

Lemma proof_of_p084_solve_entail_wit_12 : p084_solve_entail_wit_12.
Proof.
  pre_process.
  assert (Hnum0: num = 0) by lia.
  subst num.
  unfold binary_fill_full_state, base_fill_full_state, base_fill_state in H20.
  destruct H20 as [suffix [[Hnum_nonneg [Hbits_nonneg [Hbits_len Hdigits]]] Hout]].
  unfold base_digits_pos in Hbits_len, Hdigits.
  change (0 <=? 0)%Z with true in Hbits_len.
  change (0 <=? 0)%Z with true in Hdigits.
  simpl in Hbits_len, Hdigits.
  subst bits.
  unfold repeat_Z in Hout.
  simpl in Hout.
  assert (Hout_base: out_l_2 = base_digits orig 2).
  {
    rewrite Hout.
    symmetry.
    exact Hdigits.
  }
  unfold binary_count_state, base_count_state in H19.
  destruct H19 as [Ht_nonneg [Htotal_nonneg Htotal_len]].
  unfold base_digits_pos in Htotal_len.
  change (0 <=? 0)%Z with true in Htotal_len.
  simpl in Htotal_len.
  destruct (orig <=? 0)%Z eqn:Horig_le.
  {
    apply Z.leb_le in Horig_le.
    lia.
  }
  assert (Horig_digits_pos: base_digits_pos orig 2 = base_digits orig 2).
  {
    unfold base_digits_pos.
    rewrite Horig_le.
    reflexivity.
  }
  assert (Htotal_len_base: Zlength out_l_2 = total).
  {
    rewrite Hout_base.
    rewrite Zlength_nil in Htotal_len.
    lia.
  }
  assert (Hdigits_nonzero:
    forall n base k, 1 < base -> 0 < n ->
      0 <= k < Zlength (base_digits n base) ->
      Znth k (base_digits n base) 0 <> 0).
  {
    clear N_pre out_l_2 out total i t sum orig x H H0 H1 H2 H3 H4 H5 H6
      H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 Ht_nonneg
      Htotal_nonneg Horig_le Htotal_len suffix Hnum_nonneg Hbits_nonneg
      Hdigits Hout Hout_base Horig_digits_pos Htotal_len_base.
    intros n base k Hbase_gt Hn_pos Hk.
    functional induction (base_digits n base).
    - rewrite Zlength_cons, Zlength_nil in Hk.
      replace k with 0 by lia.
      rewrite Znth0_cons.
      lia.
    - rewrite Zlength_cons, Zlength_nil in Hk.
      replace k with 0 by lia.
      rewrite Znth0_cons.
      lia.
    - rewrite Zlength_cons, Zlength_nil in Hk.
      replace k with 0 by lia.
      rewrite Znth0_cons.
      lia.
    - rewrite Zlength_app, Zlength_cons, Zlength_nil in Hk.
      assert (Hdiv_pos: 0 < n / base).
      { apply Z.div_str_pos; lia. }
      destruct (Z_lt_ge_dec k (Zlength (base_digits (n / base) base))) as [Hk_left | Hk_right].
      + rewrite app_Znth1 by lia.
        apply IHl; lia.
      + rewrite app_Znth2 by lia.
        replace (k - Zlength (base_digits (n / base) base)) with 0 by lia.
        rewrite Znth0_cons.
        assert (0 <= n mod base < base).
        { apply Z.mod_pos_bound; lia. }
        lia.
  }
  Exists out_l_2.
  split_pure_spatial.
  - cancel.
  - split_pures;
      try solve [dump_pre_spatial; assumption];
      try solve [dump_pre_spatial; lia].
    + dump_pre_spatial.
      rewrite Zlength_nil.
      reflexivity.
    + dump_pre_spatial.
      unfold problem_84_spec, decimal_sum_value in *.
      rewrite Hout_base.
      subst orig.
      subst sum.
      reflexivity.
    + dump_pre_spatial.
      intros k Hk.
      rewrite Hout_base.
      apply Hdigits_nonzero; lia.
Qed.

Lemma proof_of_p084_solve_return_wit_1 : p084_solve_return_wit_1.
Proof.
  pre_process.
  Exists out_l_2 total.
  split_pure_spatial.
  - cancel.
  - split_pures;
      try solve [dump_pre_spatial; assumption];
      try solve [dump_pre_spatial; lia].
Qed.

Lemma proof_of_p084_solve_return_wit_2 : p084_solve_return_wit_2.
Proof.
  pre_process.
  Exists (cons 48 nil) 1.
  change (1 + 1) with 2.
  change (app (cons 48 nil) (cons 0 nil)) with (cons 48 (cons 0 nil)).
  split_pure_spatial.
  - cancel.
  - split_pures;
      try solve [dump_pre_spatial; assumption];
      try solve [dump_pre_spatial; lia].
Qed.

Lemma proof_of_p084_solve_return_wit_3 : p084_solve_return_wit_3.
Proof.
  pre_process.
  Exists (cons 48 nil) 1.
  change (1 + 1) with 2.
  change (app (cons 48 nil) (cons 0 nil)) with (cons 48 (cons 0 nil)).
  split_pure_spatial.
  - cancel.
  - split_pures;
      try solve [dump_pre_spatial; assumption];
      try solve [dump_pre_spatial; lia].
Qed.
