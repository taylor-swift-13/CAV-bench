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
From SimpleC.EE.CAV.verify_20260630_16103119180_p130_tri Require Import p130_tri_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p130_tri.
Local Open Scope sac.

Lemma proof_of_p130_tri_safety_wit_18 : p130_tri_safety_wit_18.
Proof.
  pre_process.
  replace ((i - 1) - 0) with (i - 1) by lia.
  replace ((i - 2) - 0) with (i - 2) by lia.
  match goal with
  | H : (2 <= i /\ i <= n0 ->
         INT_MIN <= (Znth (i - 1) l 0 + Znth (i - 2) l 0 + 1 + (i + 1) ÷ 2) <= INT_MAX) |- _ =>
      destruct (H ltac:(lia)) as [Hlo Hhi]
  end.
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p130_tri_safety_wit_21 : p130_tri_safety_wit_21.
Proof.
  pre_process.
  replace ((i - 1) - 0) with (i - 1) by lia.
  replace ((i - 2) - 0) with (i - 2) by lia.
  assert (Hquot_nonneg : 0 <= (i + 1) ÷ 2).
  { apply Z.quot_pos; lia. }
  match goal with
  | H : (2 <= i /\ i <= n0 ->
         INT_MIN <= (Znth (i - 1) l 0 + Znth (i - 2) l 0 + 1 + (i + 1) ÷ 2) <= INT_MAX) |- _ =>
      destruct (H ltac:(lia)) as [Hlo Hhi]
  end.
  assert (Htri_fuel_nonneg : forall fuel x, 0 <= x -> 0 <= tri_fuel fuel x).
  {
    induction fuel as [| fuel IH]; intros x Hx; simpl.
    - destruct (Z.eqb_spec x 1); lia.
    - destruct (Z.eqb_spec x 0); [lia|].
      destruct (Z.eqb_spec x 1); [lia|].
      destruct (Z.even x) eqn:Heven.
      + assert (0 <= x ÷ 2) by (apply Z.quot_pos; lia).
        change (0 <= 1 + x ÷ 2).
        lia.
      + assert (0 <= (x - 1) ÷ 2) by (apply Z.quot_pos; lia).
        assert (0 <= (x + 1) ÷ 2) by (apply Z.quot_pos; lia).
        assert (0 <= tri_fuel fuel (x - 2)) by (apply IH; lia).
        change (0 <= 1 + (x - 1) ÷ 2 + tri_fuel fuel (x - 2) + (1 + (x + 1) ÷ 2)).
        lia.
  }
  assert (Htri_nonneg : forall x, 0 <= x -> 0 <= tri x).
  { intros x Hx. unfold tri. apply Htri_fuel_nonneg; lia. }
  assert (Hseq_at_nonneg : forall k, 0 <= k <= n0 -> 0 <= Znth k (tri_sequence n0) 0).
  {
    intros k Hk.
    unfold tri_sequence, Znth.
    rewrite map_nth_len with (dy := 0%Z).
    2: {
      rewrite Zseq_length.
      apply Z2Nat.inj_lt; lia.
    }
    rewrite Zseq_nth.
    2: {
      apply Z2Nat.inj_lt; lia.
    }
    rewrite Z2Nat.id by lia.
    replace (0 + k) with k by lia.
    apply Htri_nonneg; lia.
  }
  assert (0 <= Znth (i - 1) l 0).
  {
    rewrite H13 by lia.
    apply Hseq_at_nonneg; lia.
  }
  assert (0 <= Znth (i - 2) l 0).
  {
    rewrite H13 by lia.
    apply Hseq_at_nonneg; lia.
  }
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p130_tri_safety_wit_22 : p130_tri_safety_wit_22.
Proof.
  pre_process.
  replace ((i - 1) - 0) with (i - 1) by lia.
  replace ((i - 2) - 0) with (i - 2) by lia.
  assert (Hquot_nonneg : 0 <= (i + 1) ÷ 2).
  { apply Z.quot_pos; lia. }
  match goal with
  | H : (2 <= i /\ i <= n0 ->
         INT_MIN <= (Znth (i - 1) l 0 + Znth (i - 2) l 0 + 1 + (i + 1) ÷ 2) <= INT_MAX) |- _ =>
      destruct (H ltac:(lia)) as [Hlo Hhi]
  end.
  assert (Htri_fuel_nonneg : forall fuel x, 0 <= x -> 0 <= tri_fuel fuel x).
  {
    induction fuel as [| fuel IH]; intros x Hx; simpl.
    - destruct (Z.eqb_spec x 1); lia.
    - destruct (Z.eqb_spec x 0); [lia|].
      destruct (Z.eqb_spec x 1); [lia|].
      destruct (Z.even x) eqn:Heven.
      + assert (0 <= x ÷ 2) by (apply Z.quot_pos; lia).
        change (0 <= 1 + x ÷ 2).
        lia.
      + assert (0 <= (x - 1) ÷ 2) by (apply Z.quot_pos; lia).
        assert (0 <= (x + 1) ÷ 2) by (apply Z.quot_pos; lia).
        assert (0 <= tri_fuel fuel (x - 2)) by (apply IH; lia).
        change (0 <= 1 + (x - 1) ÷ 2 + tri_fuel fuel (x - 2) + (1 + (x + 1) ÷ 2)).
        lia.
  }
  assert (Htri_nonneg : forall x, 0 <= x -> 0 <= tri x).
  { intros x Hx. unfold tri. apply Htri_fuel_nonneg; lia. }
  assert (Hseq_at_nonneg : forall k, 0 <= k <= n0 -> 0 <= Znth k (tri_sequence n0) 0).
  {
    intros k Hk.
    unfold tri_sequence, Znth.
    rewrite map_nth_len with (dy := 0%Z).
    2: {
      rewrite Zseq_length.
      apply Z2Nat.inj_lt; lia.
    }
    rewrite Zseq_nth.
    2: {
      apply Z2Nat.inj_lt; lia.
    }
    rewrite Z2Nat.id by lia.
    replace (0 + k) with k by lia.
    apply Htri_nonneg; lia.
  }
  assert (0 <= Znth (i - 1) l 0).
  {
    rewrite H13 by lia.
    apply Hseq_at_nonneg; lia.
  }
  assert (0 <= Znth (i - 2) l 0).
  {
    rewrite H13 by lia.
    apply Hseq_at_nonneg; lia.
  }
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p130_tri_entail_wit_1 : p130_tri_entail_wit_1.
Proof.
  pre_process.
  assert (Hn0_ge1 : 1 <= n0) by lia.
  assert (Hseq_len : Zlength (tri_sequence n0) = n0 + 1).
  {
    unfold tri_sequence.
    rewrite Zlength_correct, length_map, Zseq_length.
    rewrite Z2Nat.id by lia.
    lia.
  }
  assert (Hseq_Znth : forall k, 0 <= k <= n0 -> Znth k (tri_sequence n0) 0 = tri k).
  {
    intros k Hk.
    unfold tri_sequence, Znth.
    rewrite map_nth_len with (dy := 0%Z).
    2: {
      rewrite Zseq_length.
      apply Z2Nat.inj_lt; lia.
    }
    rewrite Zseq_nth.
    2: {
      apply Z2Nat.inj_lt; lia.
    }
    rewrite Z2Nat.id by lia.
    replace (0 + k) with k by lia.
    reflexivity.
  }
  assert (Hsub2 : sublist 0 2 (tri_sequence n0) = (1 :: 3 :: nil)).
  {
    apply list_eq_ext with (d := 0); split.
    - rewrite Zlength_sublist by lia.
      rewrite Zlength_cons, Zlength_cons, Zlength_nil.
      lia.
    - intros j Hj.
      assert (Hj2 : 0 <= j < 2).
      {
        rewrite Zlength_sublist in Hj by lia.
        lia.
      }
      rewrite Znth_sublist by lia.
      replace (j + 0) with j by lia.
      assert (Hj_cases : j = 0 \/ j = 1) by lia.
      destruct Hj_cases as [Hj_zero | Hj_one]; subst j; rewrite Hseq_Znth by lia; reflexivity.
  }
  pose proof H6 as Htri_range_pair.
  unfold tri_seq_int_range in Htri_range_pair.
  destruct Htri_range_pair as [Htri_range Htri_step_range].
  Exists (1 :: 3 :: nil).
  sep_apply (IntArray.seg_single retval_2 0 1).
  sep_apply (IntArray.seg_single retval_2 1 3).
  sep_apply (IntArray.seg_merge_to_seg retval_2 0 (0 + 1) (1 + 1) (1 :: nil) (3 :: nil)).
  2: { lia. }
  replace (1 + 1) with 2 by lia.
  change ((1 :: nil) ++ 3 :: nil) with (1 :: 3 :: nil).
  replace (n_pre + 1) with (n0 + 1) by lia.
  replace n_pre with n0 by lia.
  split_pure_spatial.
  - cancel (IntArray.seg retval_2 0 2 (1 :: 3 :: nil)).
    cancel (IntArray.undef_seg retval_2 2 (n0 + 1)).
    cancel (&( retval # "<anonymous struct>" ->ₛ "data") # Ptr |-> retval_2).
    cancel (&( retval # "<anonymous struct>" ->ₛ "size") # Int |-> (n0 + 1)).
    cancel ((&( "n" )) # Int |-> n0).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; exact H4.
    + dump_pre_spatial; exact H5.
    + dump_pre_spatial; exact H6.
    + dump_pre_spatial; exact H1.
    + dump_pre_spatial; exact H0.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; exact Hseq_len.
    + dump_pre_spatial; rewrite Zlength_cons, Zlength_cons, Zlength_nil; lia.
    + dump_pre_spatial; symmetry; exact Hsub2.
    + dump_pre_spatial.
      intros k Hk.
      rewrite <- Hsub2.
      rewrite Znth_sublist by lia.
      replace (k + 0) with k by lia.
      reflexivity.
    + dump_pre_spatial.
      intros k Hk.
      rewrite <- Hsub2.
      rewrite Znth_sublist by lia.
      replace (k + 0) with k by lia.
      rewrite Hseq_Znth by lia.
      apply Htri_range; lia.
    + dump_pre_spatial.
      intros _.
      change (2 ÷ 2) with 1.
      lia.
    + dump_pre_spatial.
      intros _.
      change (2 ÷ 2) with 1.
      change (3 ÷ 2) with 1.
      simpl.
      lia.
    + dump_pre_spatial.
      intros Hprem.
      rewrite Hseq_Znth by lia.
      unfold tri.
      simpl.
      change (2 ÷ 2) with 1.
      reflexivity.
    + dump_pre_spatial.
      intros Hprem.
      destruct Hprem as [_ Hmod].
      change (2 % 2) with 0 in Hmod.
      contradiction.
Qed.

Lemma proof_of_p130_tri_entail_wit_2_1 : p130_tri_entail_wit_2_1.
Proof.
  pre_process.
  set (new := 1 + i ÷ 2).
  pose proof H5 as Htri_range_pair.
  unfold tri_seq_int_range in Htri_range_pair.
  destruct Htri_range_pair as [Htri_range Htri_step_range].
  assert (Hseq_Znth : forall k, 0 <= k <= n0 -> Znth k (tri_sequence n0) 0 = tri k).
  {
    intros k Hk.
    unfold tri_sequence, Znth.
    rewrite map_nth_len with (dy := 0%Z).
    2: {
      rewrite Zseq_length.
      apply Z2Nat.inj_lt; lia.
    }
    rewrite Zseq_nth.
    2: {
      apply Z2Nat.inj_lt; lia.
    }
    rewrite Z2Nat.id by lia.
    replace (0 + k) with k by lia.
    reflexivity.
  }
  assert (Hnew_eq_seq : Znth i (tri_sequence n0) 0 = new).
  { unfold new. apply H17. lia. }
  assert (Hnew_eq_tri : new = tri i).
  { rewrite <- Hnew_eq_seq. rewrite Hseq_Znth by lia. reflexivity. }
  assert (Hlnew :
    l_2 ++ new :: nil = sublist 0 (i + 1) (tri_sequence n0)).
  {
    rewrite H12.
    rewrite (sublist_split 0 (i + 1) i (tri_sequence n0)) by lia.
    rewrite (sublist_single 0 i (tri_sequence n0)) by lia.
    rewrite Hnew_eq_seq.
    reflexivity.
  }
  assert (Hnext_mod_odd : (i + 1) % 2 = 1).
  {
    replace (i + 1) with (1 + i ÷ 2 * 2).
    2: {
      pose proof (Z.quot_rem i 2 ltac:(lia)) as Hqr.
      rewrite H in Hqr.
      lia.
    }
    rewrite Z.rem_add by (assert (0 <= i ÷ 2) by (apply Z.quot_pos; lia); lia).
    apply Z.rem_small; lia.
  }
  assert (Htri_fuel_exact_aux :
    forall bound fuel x,
      (fuel <= bound)%nat ->
      0 <= x ->
      (Z.to_nat x <= fuel)%nat ->
      tri_fuel fuel x = tri x).
  {
    induction bound as [| bound IH]; intros fuel x Hfuel_bound Hx Hfuel_enough.
    - assert (fuel = O) by lia; subst fuel.
      assert (Hxnat0 : Z.to_nat x = Z.to_nat 0) by (change (Z.to_nat 0) with O; lia).
      apply Z2Nat.inj in Hxnat0; try lia.
      subst x.
      reflexivity.
    - destruct (Nat.eq_dec fuel (S bound)) as [Hfuel_eq | Hfuel_neq].
      2: { apply IH; lia. }
      subst fuel.
      unfold tri.
      destruct (Z.to_nat x) as [| p] eqn:Hxnat.
      + assert (Hxnat0 : Z.to_nat x = Z.to_nat 0) by (change (Z.to_nat 0) with O; lia).
        apply Z2Nat.inj in Hxnat0; try lia.
        subst x.
        reflexivity.
      + simpl.
        destruct (Z.eqb_spec x 0) as [Hx0 | Hx0].
        { subst x. reflexivity. }
        destruct (Z.eqb_spec x 1) as [Hx1 | Hx1].
        { subst x. reflexivity. }
        destruct (Z.even x) eqn:Heven.
        { reflexivity. }
        replace (tri_fuel bound (x - 2)) with (tri (x - 2)).
        2: {
          symmetry.
          apply IH; lia.
        }
        replace (tri_fuel p (x - 2)) with (tri (x - 2)).
        2: {
          symmetry.
          apply IH; lia.
        }
        reflexivity.
  }
  assert (Htri_fuel_exact :
    forall fuel x, 0 <= x -> (Z.to_nat x <= fuel)%nat -> tri_fuel fuel x = tri x).
  { intros fuel x Hx Hfuel. apply (Htri_fuel_exact_aux fuel fuel x); lia. }
  assert (Htri_odd :
    forall x,
      2 <= x ->
      x % 2 <> 0 ->
      tri x = 1 + (x - 1) ÷ 2 + tri (x - 2) + (1 + (x + 1) ÷ 2)).
  {
    intros x Hx Hmod.
    unfold tri at 1.
    destruct (Z.to_nat x) as [| p] eqn:Hxnat.
    { assert (Hxnat0 : Z.to_nat x = Z.to_nat 0) by (change (Z.to_nat 0) with O; lia).
      apply Z2Nat.inj in Hxnat0; lia. }
    simpl.
    destruct (Z.eqb_spec x 0) as [Hx0 | Hx0]; [lia|].
    destruct (Z.eqb_spec x 1) as [Hx1 | Hx1]; [lia|].
    destruct (Z.even x) eqn:Heven.
    - rewrite Z.rem_mod_nonneg in Hmod by lia.
      rewrite Zmod_even in Hmod.
      rewrite Heven in Hmod.
      contradiction.
    - replace (tri_fuel p (x - 2)) with (tri (x - 2)).
      + reflexivity.
      + symmetry.
        apply Htri_fuel_exact; lia.
  }
  Exists (l_2 ++ new :: nil).
  split_pure_spatial.
  - cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data).
    cancel (&( out # "<anonymous struct>" ->ₛ "size") # Int |-> (n0 + 1)).
    cancel (IntArray.seg data 0 (i + 1) (l_2 ++ new :: nil)).
    cancel (IntArray.undef_seg data (i + 1) (n0 + 1)).
  - split_pures.
    + dump_pre_spatial; exact H1.
    + dump_pre_spatial; exact H2.
    + dump_pre_spatial; exact H3.
    + dump_pre_spatial; exact H4.
    + dump_pre_spatial; exact H5.
    + dump_pre_spatial; exact H6.
    + dump_pre_spatial; exact H7.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; exact H10.
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil, H11.
      lia.
    + dump_pre_spatial; exact Hlnew.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
      * rewrite app_Znth1 by lia.
        apply H13; lia.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        rewrite H11.
        replace (i - i) with 0 by lia.
        simpl.
        symmetry; exact Hnew_eq_seq.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
      * rewrite app_Znth1 by lia.
        apply H14; lia.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        rewrite H11.
        replace (i - i) with 0 by lia.
        simpl.
        rewrite <- Hnew_eq_seq.
        rewrite Hseq_Znth by lia.
        apply Htri_range; lia.
    + dump_pre_spatial.
      intros Hj.
      destruct (Htri_step_range (i + 1) Hj) as [Hq _].
      exact Hq.
    + dump_pre_spatial.
      intros Hj.
      destruct (Htri_step_range (i + 1) Hj) as [_ Hr].
      replace (i + 1 - 1) with i in Hr by lia.
      replace (i + 1 - 2) with (i - 1) in Hr by lia.
      replace (i + 1 - 1) with i by lia.
      replace (i + 1 - 2) with (i - 1) by lia.
      rewrite app_Znth2 by (rewrite H11; lia).
      rewrite H11.
      replace (i - i) with 0 by lia.
      simpl.
      rewrite app_Znth1 by lia.
      rewrite H13 by lia.
      rewrite !Hseq_Znth by lia.
      rewrite Hnew_eq_tri.
      simpl.
      exact Hr.
    + dump_pre_spatial.
      intros Hprem.
      destruct Hprem as [_ Heven_next].
      rewrite Hnext_mod_odd in Heven_next.
      lia.
    + dump_pre_spatial.
      intros Hprem.
      destruct Hprem as [Hrange_next Hodd_next].
      rewrite Hseq_Znth by lia.
      rewrite Htri_odd by lia.
      replace (i + 1 - 1) with i by lia.
      replace (i + 1 - 2) with (i - 1) by lia.
      rewrite app_Znth2 by (rewrite H11; lia).
      rewrite H11.
      replace (i - i) with 0 by lia.
      simpl.
      rewrite app_Znth1 by lia.
      rewrite H13 by lia.
      rewrite Hseq_Znth by lia.
      simpl.
      unfold new.
      change
        (1 + i ÷ 2 + tri (i - 1) + (1 + (i + 1 + 1) ÷ 2) =
         1 + i ÷ 2 + tri (i - 1) + 1 + (i + 1 + 1) ÷ 2).
      lia.
Qed.

Lemma proof_of_p130_tri_entail_wit_2_2 : p130_tri_entail_wit_2_2.
Proof.
  pre_process.
  replace ((i - 1) - 0) with (i - 1) by lia.
  replace ((i - 2) - 0) with (i - 2) by lia.
  set (new := Znth (i - 1) l_2 0 + Znth (i - 2) l_2 0 + 1 + (i + 1) ÷ 2).
  pose proof H5 as Htri_range_pair.
  unfold tri_seq_int_range in Htri_range_pair.
  destruct Htri_range_pair as [Htri_range Htri_step_range].
  assert (Hseq_Znth : forall k, 0 <= k <= n0 -> Znth k (tri_sequence n0) 0 = tri k).
  {
    intros k Hk.
    unfold tri_sequence, Znth.
    rewrite map_nth_len with (dy := 0%Z).
    2: {
      rewrite Zseq_length.
      apply Z2Nat.inj_lt; lia.
    }
    rewrite Zseq_nth.
    2: {
      apply Z2Nat.inj_lt; lia.
    }
    rewrite Z2Nat.id by lia.
    replace (0 + k) with k by lia.
    reflexivity.
  }
  assert (Hnew_eq_seq : Znth i (tri_sequence n0) 0 = new).
  { unfold new. apply H18. lia. }
  assert (Hnew_eq_tri : new = tri i).
  { rewrite <- Hnew_eq_seq. rewrite Hseq_Znth by lia. reflexivity. }
  assert (Hlnew :
    l_2 ++ new :: nil = sublist 0 (i + 1) (tri_sequence n0)).
  {
    rewrite H12.
    rewrite (sublist_split 0 (i + 1) i (tri_sequence n0)) by lia.
    rewrite (sublist_single 0 i (tri_sequence n0)) by lia.
    rewrite Hnew_eq_seq.
    reflexivity.
  }
  assert (Himod_one : i % 2 = 1).
  {
    pose proof (Z.rem_bound_pos i 2 ltac:(lia) ltac:(lia)).
    lia.
  }
  assert (Hnext_mod_even : (i + 1) % 2 = 0).
  {
    replace (i + 1) with (0 + (i ÷ 2 + 1) * 2).
    2: {
      pose proof (Z.quot_rem i 2 ltac:(lia)) as Hqr.
      rewrite Himod_one in Hqr.
      lia.
    }
    rewrite Z.rem_add by lia.
    apply Z.rem_0_l; lia.
  }
  assert (Htri_even :
    forall x, 2 <= x -> x % 2 = 0 -> tri x = 1 + x ÷ 2).
  {
    intros x Hx Hmod.
    unfold tri.
    destruct (Z.to_nat x) as [| p] eqn:Hxnat.
    { assert (Hxnat0 : Z.to_nat x = Z.to_nat 0) by (change (Z.to_nat 0) with O; lia).
      apply Z2Nat.inj in Hxnat0; lia. }
    simpl.
    destruct (Z.eqb_spec x 0) as [Hx0 | Hx0]; [lia|].
    destruct (Z.eqb_spec x 1) as [Hx1 | Hx1]; [lia|].
    destruct (Z.even x) eqn:Heven.
    - reflexivity.
    - rewrite Z.rem_mod_nonneg in Hmod by lia.
      rewrite Zmod_even in Hmod.
      rewrite Heven in Hmod.
      lia.
  }
  Exists (l_2 ++ new :: nil).
  split_pure_spatial.
  - cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data).
    cancel (&( out # "<anonymous struct>" ->ₛ "size") # Int |-> (n0 + 1)).
    cancel (IntArray.seg data 0 (i + 1) (l_2 ++ new :: nil)).
    cancel (IntArray.undef_seg data (i + 1) (n0 + 1)).
  - split_pures.
    + dump_pre_spatial; exact H1.
    + dump_pre_spatial; exact H2.
    + dump_pre_spatial; exact H3.
    + dump_pre_spatial; exact H4.
    + dump_pre_spatial; exact H5.
    + dump_pre_spatial; exact H6.
    + dump_pre_spatial; exact H7.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; exact H10.
    + dump_pre_spatial.
      rewrite Zlength_app, Zlength_cons, Zlength_nil, H11.
      lia.
    + dump_pre_spatial; exact Hlnew.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
      * rewrite app_Znth1 by lia.
        apply H13; lia.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        rewrite H11.
        replace (i - i) with 0 by lia.
        simpl.
        symmetry; exact Hnew_eq_seq.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
      * rewrite app_Znth1 by lia.
        apply H14; lia.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        rewrite H11.
        replace (i - i) with 0 by lia.
        simpl.
        rewrite <- Hnew_eq_seq.
        rewrite Hseq_Znth by lia.
        apply Htri_range; lia.
    + dump_pre_spatial.
      intros Hj.
      destruct (Htri_step_range (i + 1) Hj) as [Hq _].
      exact Hq.
    + dump_pre_spatial.
      intros Hj.
      destruct (Htri_step_range (i + 1) Hj) as [_ Hr].
      replace (i + 1 - 1) with i in Hr by lia.
      replace (i + 1 - 2) with (i - 1) in Hr by lia.
      replace (i + 1 - 1) with i by lia.
      replace (i + 1 - 2) with (i - 1) by lia.
      rewrite app_Znth2 by (rewrite H11; lia).
      rewrite H11.
      replace (i - i) with 0 by lia.
      simpl.
      rewrite app_Znth1 by lia.
      rewrite H13 by lia.
      rewrite !Hseq_Znth by lia.
      rewrite Hnew_eq_tri.
      simpl.
      exact Hr.
    + dump_pre_spatial.
      intros Hprem.
      destruct Hprem as [Hrange_next Heven_next].
      rewrite Hseq_Znth by lia.
      rewrite Htri_even by lia.
      reflexivity.
    + dump_pre_spatial.
      intros Hprem.
      destruct Hprem as [_ Hodd_next].
      rewrite Hnext_mod_even in Hodd_next.
      contradiction.
Qed.

Lemma proof_of_p130_tri_return_wit_1 : p130_tri_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = n0 + 1) by lia.
  subst i.
  assert (Hlseq : l = tri_sequence n0).
  {
    rewrite H11.
    rewrite Hi.
    rewrite sublist_self by (symmetry; exact H9).
    reflexivity.
  }
  subst l.
  Exists (tri_sequence n0) (n0 + 1) data_2.
  rewrite H9.
  rewrite IntArray.undef_seg_empty.
  sep_apply (IntArray.seg_to_full data_2 0 (n0 + 1) (tri_sequence n0)).
  replace (data_2 + 0 * sizeof(INT)) with data_2 by lia.
  replace (n0 + 1 - 0) with (n0 + 1) by lia.
  split_pure_spatial.
  - cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data_2).
    cancel (&( out # "<anonymous struct>" ->ₛ "size") # Int |-> (n0 + 1)).
    cancel (IntArray.full data_2 (n0 + 1) (tri_sequence n0)).
  - split_pures; dump_pre_spatial.
    + exact H5.
    + exact H6.
    + reflexivity.
    + reflexivity.
    + reflexivity.
    + unfold problem_130_spec.
      split; [exact H1 | reflexivity].
Qed.

Lemma proof_of_p130_tri_return_wit_2 : p130_tri_return_wit_2.
Proof.
  pre_process.
  assert (Hn0 : n0 = 0) by lia.
  subst n0.
  subst n_pre.
  assert (Hseq0 : tri_sequence 0 = (1 :: nil)).
  { reflexivity. }
  Exists (tri_sequence 0) 1 retval_2.
  rewrite Hseq0.
  rewrite IntArray.undef_seg_empty.
  sep_apply (IntArray.seg_single retval_2 0 1).
  sep_apply (IntArray.seg_to_full retval_2 0 1 (1 :: nil)).
  replace (retval_2 + 0 * sizeof(INT)) with retval_2 by lia.
  replace (1 - 0) with 1 by lia.
  replace (0 + 1) with 1 by lia.
  split_pure_spatial.
  - cancel (&( retval # "<anonymous struct>" ->ₛ "data") # Ptr |-> retval_2).
    cancel (&( retval # "<anonymous struct>" ->ₛ "size") # Int |-> 1).
    cancel (IntArray.full retval_2 1 (1 :: nil)).
  - split_pures; dump_pre_spatial.
    + exact H1.
    + exact H0.
    + reflexivity.
    + rewrite Zlength_cons, Zlength_nil; lia.
    + reflexivity.
    + unfold problem_130_spec.
      split; [lia | reflexivity].
Qed.
