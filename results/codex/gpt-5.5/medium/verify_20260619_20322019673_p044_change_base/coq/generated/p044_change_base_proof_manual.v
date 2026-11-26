Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import FunInd.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260619_20322019673_p044_change_base Require Import p044_change_base_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p044_change_base.
Local Open Scope sac.

Lemma proof_of_p044_change_base_safety_wit_23 : p044_change_base_safety_wit_23.
Proof.
  pre_process; entailer!.
  - assert (0 <= x % (base_pre) < base_pre) by (apply Z.rem_bound_pos; lia).
    destruct H15 as [Hmod_nonneg _].
    apply Z.le_trans with (m := 0); [lia |].
    apply Z.add_nonneg_nonneg; [lia | exact Hmod_nonneg].
  - assert (0 <= x % (base_pre) < base_pre) by (apply Z.rem_bound_pos; lia).
    destruct H15 as [_ Hmod_lt].
    apply Z.le_trans with (m := 48 + base_pre).
    + apply Z.add_le_mono_l. lia.
    + lia.
Qed.

Lemma proof_of_p044_change_base_entail_wit_1 : p044_change_base_entail_wit_1.
Proof.
  pre_process.
  rewrite (CharArray.undef_seg_empty retval 2).
  sep_apply_l_atomic (CharArray.seg_single retval 1 0).
  sep_apply_l_atomic (CharArray.seg_single retval 0 48).
  sep_apply_l_atomic
    (CharArray.seg_merge_to_full retval 0 1 2 (48 :: nil) (0 :: nil)).
  - entailer!.
  - replace (retval + 0 * sizeof ( CHAR )) with retval by lia.
    replace (2 - 0) with 2 by lia.
    entailer!.
    + intros k Hk.
      assert (k = 0) by lia.
      subst k.
      change (Znth 0 (48 :: nil) 0) with 48.
      lia.
    + subst x_pre.
      unfold problem_44_spec.
      split.
      * apply Forall_cons.
        -- change (48 <= 48 < 48 + base_pre).
           lia.
        -- apply Forall_nil.
      * simpl; lia.
Qed.

Lemma proof_of_p044_change_base_entail_wit_2 : p044_change_base_entail_wit_2.
Proof.
  pre_process; entailer!.
  unfold base_count_state.
  repeat split; try lia.
Qed.

Lemma proof_of_p044_change_base_entail_wit_3 : p044_change_base_entail_wit_3.
Proof.
  pre_process; entailer!.
  - unfold base_count_state in *.
    destruct H12 as [Ht_nonneg [Hdigits_nonneg Hlen]].
    assert (Hqdiv : t ÷ base_pre = t / base_pre) by
      (apply Z.quot_div_nonneg; lia).
    assert (Hstep :
      Zlength (base_digits_pos t base_pre) =
        1 + Zlength (base_digits_pos (t ÷ base_pre) base_pre)).
    {
      rewrite Hqdiv.
      unfold base_digits_pos at 1.
      replace (Z.leb t 0) with false by (symmetry; apply Z.leb_gt; lia).
      rewrite base_digits_equation.
      replace (Z.leb base_pre 1) with false by (symmetry; apply Z.leb_gt; lia).
      replace (Z.leb t 0) with false by (symmetry; apply Z.leb_gt; lia).
      destruct (Z.ltb t base_pre) eqn:Hlt.
      - apply Z.ltb_lt in Hlt.
        rewrite Z.div_small by lia.
        unfold base_digits_pos.
        replace (Z.leb 0 0) with true by reflexivity.
        simpl; reflexivity.
      - apply Z.ltb_ge in Hlt.
        unfold base_digits_pos.
        replace (Z.leb (t / base_pre) 0) with false by
          (symmetry; apply Z.leb_gt; apply Z.div_str_pos; lia).
        rewrite Zlength_app.
        change (Zlength (48 + t mod base_pre :: nil)) with 1.
        lia.
    }
    repeat split.
    + apply Z.quot_pos; lia.
    + lia.
    + rewrite <- Hlen.
      rewrite Hstep.
      lia.
  - unfold base_count_state in H12.
    destruct H12 as [_ [_ Hlen_state]].
    assert (Horig_len_lt :
      Zlength (base_digits_pos x_pre base_pre) < INT_MAX).
    {
      unfold base_digits_pos.
      replace (Z.leb x_pre 0) with false by
        (symmetry; apply Z.leb_gt; lia).
      assert (Hbase_len_le : forall n b,
        0 < n ->
        2 <= b ->
        Zlength (base_digits n b) <= n).
      {
        intros n b Hn_pos Hb_ge.
        functional induction (base_digits n b); try lia.
        - change (1 <= n); lia.
        - rewrite Zlength_app.
          change (Zlength (48 + n mod base :: nil)) with 1.
          assert (0 < n / base) by (apply Z.div_str_pos; lia).
          specialize (IHl H12 Hb_ge).
          assert (Hdiv_succ : n / base + 1 <= n).
          {
            assert (n / base < n) by (apply Z.div_lt; lia).
            lia.
          }
          lia.
      }
      assert (Zlength (base_digits x_pre base_pre) <= x_pre) by
        (apply Hbase_len_le; lia).
      lia.
    }
    assert (Hrem_nonempty : 1 <= Zlength (base_digits_pos t base_pre)).
    {
      unfold base_digits_pos.
      replace (Z.leb t 0) with false by (symmetry; apply Z.leb_gt; lia).
      rewrite base_digits_equation.
      replace (Z.leb base_pre 1) with false by
        (symmetry; apply Z.leb_gt; lia).
      replace (Z.leb t 0) with false by (symmetry; apply Z.leb_gt; lia).
      destruct (Z.ltb t base_pre) eqn:Hlt.
      - change (1 <= 1); lia.
      - rewrite Zlength_app.
        pose proof (Zlength_nonneg (base_digits (t / base_pre) base_pre)).
        change (Zlength (48 + t mod base_pre :: nil)) with 1.
        lia.
    }
    lia.
  - apply Z.quot_le_upper_bound; [lia | nia].
  - apply Z.quot_pos; lia.
Qed.

Lemma proof_of_p044_change_base_entail_wit_4 : p044_change_base_entail_wit_4.
Proof.
  pre_process.
  unfold base_count_state in H13.
  destruct H13 as [_ [_ Hlen_state]].
  assert (Ht0 : t = 0) by lia.
  subst t.
  unfold base_digits_pos in Hlen_state.
  replace (Z.leb 0 0) with true in Hlen_state by reflexivity.
  replace (Z.leb x_pre 0) with false in Hlen_state by
    (symmetry; apply Z.leb_gt; lia).
  simpl in Hlen_state.
  rewrite Z.add_0_r in Hlen_state.
  rewrite (CharArray.full_empty retval 0).
  rewrite (CharArray.undef_seg_empty retval 0).
  sep_apply_l_atomic (CharArray.undef_full_to_undef_seg retval (digits + 1)).
  entailer!.
  - assert (1 <= Zlength (base_digits x_pre base_pre)).
    {
      rewrite base_digits_equation.
      replace (Z.leb base_pre 1) with false by
        (symmetry; apply Z.leb_gt; lia).
      replace (Z.leb x_pre 0) with false by
        (symmetry; apply Z.leb_gt; lia).
      destruct (Z.ltb x_pre base_pre) eqn:Hlt.
      + change (1 <= 1); lia.
      + rewrite Zlength_app.
        pose proof (Zlength_nonneg (base_digits (x_pre / base_pre) base_pre)).
        change (Zlength (48 + x_pre mod base_pre :: nil)) with 1.
        lia.
    }
    lia.
Qed.

Lemma proof_of_p044_change_base_entail_wit_5 : p044_change_base_entail_wit_5.
Proof.
  pre_process.
  replace (repeat_Z 0 i ++ 0 :: nil) with (repeat_Z 0 (i + 1)).
  - entailer!.
  - unfold repeat_Z.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    change (0 :: nil) with (repeat 0 1).
    rewrite <- repeat_app.
    replace (Z.to_nat i + 1)%nat with (S (Z.to_nat i)) by lia.
    reflexivity.
Qed.

Lemma proof_of_p044_change_base_entail_wit_6 : p044_change_base_entail_wit_6.
Proof.
  pre_process.
  assert (Hi : i = total + 1) by lia.
  subst i.
  rewrite (CharArray.undef_seg_empty out (total + 1)).
  replace (repeat_Z 0 (total + 1)) with (repeat_Z 0 total ++ 0 :: nil).
  2:{
    unfold repeat_Z.
    replace (Z.to_nat (total + 1)) with (S (Z.to_nat total)) by lia.
    change (0 :: nil) with (repeat 0 1).
    rewrite <- repeat_app.
    replace (Z.to_nat total + 1)%nat with (S (Z.to_nat total)) by lia.
    reflexivity.
  }
  Exists (repeat_Z 0 total).
  entailer!.
  - unfold base_fill_full_state.
    exists (@nil Z).
    unfold base_fill_state.
    repeat split; try lia.
    + unfold base_digits_pos.
      replace (Z.leb x_pre 0) with false by
        (symmetry; apply Z.leb_gt; lia).
      lia.
    + unfold base_digits_pos.
      replace (Z.leb x_pre 0) with false by
        (symmetry; apply Z.leb_gt; lia).
      rewrite app_nil_r.
      reflexivity.
    + subst digits.
      rewrite app_nil_r.
      reflexivity.
  - unfold repeat_Z.
    rewrite Zlength_correct.
    rewrite repeat_length.
    rewrite Z2Nat.id; lia.
Qed.

Lemma proof_of_p044_change_base_entail_wit_7 : p044_change_base_entail_wit_7.
Proof.
  pre_process.
  Exists out_l_2.
  entailer!.
  unfold base_fill_full_state in H14.
  destruct H14 as [suffix [Hfill _]].
  unfold base_fill_state in Hfill.
  destruct Hfill as [_ [_ [Hdigits _]]].
  rewrite Hdigits.
  unfold base_digits_pos.
  replace (Z.leb x 0) with false by (symmetry; apply Z.leb_gt; lia).
  rewrite base_digits_equation.
  replace (Z.leb base_pre 1) with false by
    (symmetry; apply Z.leb_gt; lia).
  replace (Z.leb x 0) with false by (symmetry; apply Z.leb_gt; lia).
  destruct (Z.ltb x base_pre) eqn:Hlt.
  - change (1 <= 1); lia.
  - rewrite Zlength_app.
    pose proof (Zlength_nonneg (base_digits (x / base_pre) base_pre)).
    change (Zlength (48 + x mod base_pre :: nil)) with 1.
    lia.
Qed.

Lemma proof_of_p044_change_base_entail_wit_8 : p044_change_base_entail_wit_8.
Proof.
  pre_process.
  set (d := 48 + x % (base_pre)).
  assert (Hrem_bounds : 0 <= x % (base_pre) < base_pre) by
    (apply Z.rem_bound_pos; lia).
  assert (Hsigned : signed_last_nbits d 8 = d).
  {
    subst d.
    apply signed_last_nbits_eq; lia.
  }
  rewrite Hsigned.
  rewrite replace_Znth_app_l by lia.
  Exists (replace_Znth (digits - 1) d out_l_2).
  entailer!.
  - intros k Hk.
    destruct (Z.eq_dec k (digits - 1)) as [Heq | Hneq].
    + subst k.
      rewrite Znth_replace_Znth_Same by lia.
      subst d; lia.
    + rewrite Znth_replace_Znth_Diff by lia.
      apply H15; lia.
  - unfold base_fill_full_state in *.
    destruct H14 as [suffix [Hfill Hout]].
    unfold base_fill_state in Hfill.
    destruct Hfill as [Hx_nonneg [Hdigits_nonneg [Hdigits Hbase]]].
    exists (d :: suffix).
    unfold base_fill_state.
    repeat split.
    + apply Z.quot_pos; lia.
    + lia.
    + assert (Hquotdiv : x ÷ base_pre = x / base_pre) by
        (apply Z.quot_div_nonneg; lia).
      rewrite Hquotdiv.
      rewrite Hdigits.
      unfold base_digits_pos.
      replace (Z.leb x 0) with false by (symmetry; apply Z.leb_gt; lia).
      rewrite base_digits_equation.
      replace (Z.leb base_pre 1) with false by
        (symmetry; apply Z.leb_gt; lia).
      replace (Z.leb x 0) with false by (symmetry; apply Z.leb_gt; lia).
      destruct (Z.ltb x base_pre) eqn:Hlt.
      * apply Z.ltb_lt in Hlt.
        rewrite Z.div_small by lia.
        unfold base_digits_pos.
        replace (Z.leb 0 0) with true by reflexivity.
        change (Zlength (48 + x :: nil)) with 1.
        change (Zlength (@nil Z)) with 0.
        lia.
      * apply Z.ltb_ge in Hlt.
        unfold base_digits_pos.
        replace (Z.leb (x / base_pre) 0) with false by
          (symmetry; apply Z.leb_gt; apply Z.div_str_pos; lia).
        rewrite Zlength_app.
        change (Zlength (48 + x mod base_pre :: nil)) with 1.
        lia.
    + assert (Hquotdiv : x ÷ base_pre = x / base_pre) by
        (apply Z.quot_div_nonneg; lia).
      assert (Hremmod : x % (base_pre) = x mod base_pre) by
        (apply Z.rem_mod_nonneg; lia).
      rewrite Hquotdiv.
      rewrite Hbase.
      unfold base_digits_pos.
      replace (Z.leb x 0) with false by (symmetry; apply Z.leb_gt; lia).
      rewrite base_digits_equation.
      replace (Z.leb base_pre 1) with false by
        (symmetry; apply Z.leb_gt; lia).
      replace (Z.leb x 0) with false by (symmetry; apply Z.leb_gt; lia).
      destruct (Z.ltb x base_pre) eqn:Hlt.
      * apply Z.ltb_lt in Hlt.
        rewrite Z.div_small by lia.
        unfold base_digits_pos.
        replace (Z.leb 0 0) with true by reflexivity.
        subst d.
        rewrite Hremmod.
        rewrite Z.mod_small by lia.
        reflexivity.
      * apply Z.ltb_ge in Hlt.
        unfold base_digits_pos.
        replace (Z.leb (x / base_pre) 0) with false by
          (symmetry; apply Z.leb_gt; apply Z.div_str_pos; lia).
        subst d.
        rewrite Hremmod.
        rewrite <- app_assoc.
        reflexivity.
    + rewrite Hout.
      rewrite replace_Znth_app_l;
        [| lia
         | unfold repeat_Z; rewrite Zlength_correct, repeat_length, Z2Nat.id; lia].
      assert (Hrep :
        replace_Znth (digits - 1) d (repeat_Z 0 digits) =
          repeat_Z 0 (digits - 1) ++ d :: nil).
      {
        unfold repeat_Z, replace_Znth.
        set (n := Z.to_nat (digits - 1)).
        replace (Z.to_nat digits) with (S n) by (subst n; lia).
        replace (Z.to_nat (digits - 1)) with n by reflexivity.
        clearbody n.
        induction n; simpl.
        - reflexivity.
        - destruct n; simpl.
          + reflexivity.
          + simpl in IHn.
            injection IHn as IHtail.
            rewrite IHtail.
            reflexivity.
      }
      rewrite Hrep.
      rewrite <- app_assoc.
      reflexivity.
  - rewrite Zlength_replace_Znth.
    exact H13.
  - apply Z.quot_le_upper_bound; [lia | nia].
  - apply Z.quot_pos; lia.
Qed.

Lemma proof_of_p044_change_base_entail_wit_9 : p044_change_base_entail_wit_9.
Proof.
  pre_process.
  assert (Hx0 : x = 0) by lia.
  subst x.
  assert (Hfill_full :
    base_fill_full_state x_pre base_pre 0 digits out_l_2).
  {
    match goal with
    | H : base_fill_full_state x_pre base_pre 0 digits out_l_2 |- _ =>
        exact H
    end.
  }
  assert (Hdigits0 : digits = 0).
  {
    unfold base_fill_full_state in Hfill_full.
    destruct Hfill_full as [suffix [Hfill _]].
    unfold base_fill_state in Hfill.
    destruct Hfill as [_ [_ [Hdigits _]]].
    unfold base_digits_pos in Hdigits.
    replace (Z.leb 0 0) with true in Hdigits by reflexivity.
    simpl in Hdigits.
    exact Hdigits.
  }
  subst digits.
  assert (Hout_digits : out_l_2 = base_digits x_pre base_pre).
  {
    unfold base_fill_full_state in Hfill_full.
    destruct Hfill_full as [suffix [Hfill Hout]].
    unfold base_fill_state in Hfill.
    destruct Hfill as [_ [_ [_ Hbase]]].
    unfold base_digits_pos in Hbase.
    replace (Z.leb 0 0) with true in Hbase by reflexivity.
    simpl in Hbase.
    unfold repeat_Z in Hout.
    simpl in Hout.
    subst out_l_2.
    symmetry; exact Hbase.
  }
  assert (Hbase_digits_spec : forall n b,
    0 < n ->
    2 <= b ->
    problem_44_spec n b (base_digits n b)).
  {
    intros n b Hn_pos Hb_ge.
    functional induction (base_digits n b); try lia.
    - apply Z.ltb_lt in e1.
      unfold problem_44_spec.
      split.
      + apply Forall_cons; [lia | apply Forall_nil].
      + change (48 + n - 48 = n).
        lia.
    - apply Z.leb_gt in e.
      apply Z.leb_gt in e0.
      apply Z.ltb_ge in e1.
      assert (Hdiv_pos : 0 < n / base) by (apply Z.div_str_pos; lia).
      specialize (IHl Hdiv_pos Hb_ge).
      destruct IHl as [IH_forall IH_value].
      unfold problem_44_spec.
      split.
      + apply Forall_app.
        split.
        * exact IH_forall.
        * apply Forall_cons.
          -- assert (0 <= n mod base < base) by
               (apply Z.mod_pos_bound; lia).
             lia.
          -- apply Forall_nil.
      + rewrite fold_left_app.
        rewrite IH_value.
        change (fold_left (fun acc c : Z => acc * base + (c - 48))
          (48 + n mod base :: nil) (n / base) = n).
        cbn [fold_left].
        replace (48 + n mod base - 48) with (n mod base) by lia.
        assert (Hdiv_mod : n = base * (n / base) + n mod base) by
          (apply Z.div_mod; lia).
        lia.
  }
  Exists out_l_2.
  entailer!.
  - rewrite Hout_digits.
    apply Hbase_digits_spec; lia.
Qed.

Lemma proof_of_p044_change_base_return_wit_1 : p044_change_base_return_wit_1.
Proof.
  pre_process.
  Exists out_l_2 total.
  entailer!.
Qed.

Lemma proof_of_p044_change_base_return_wit_2 : p044_change_base_return_wit_2.
Proof.
  pre_process.
  Exists (cons 48 nil) 1.
  entailer!.
Qed.
