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
From SimpleC.EE.CAV.verify_20260612_15022923834_p130_tri Require Import p130_tri_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p130_tri.
Local Open Scope sac.

Ltac grab_tri_seq_range H :=
  match goal with
  | H0 : tri_seq_int_range _ |- _ => pose proof H0 as H
  end.

Lemma proof_of_p130_tri_safety_wit_14 : p130_tri_safety_wit_14.
Proof.
  pre_process.
  grab_tri_seq_range Htri.
  destruct Htri as [_ Hrange].
  specialize (Hrange i).
  assert (Hcase : 2 <= i <= n0) by lia.
  pose proof (Hrange Hcase) as Hbounds.
  destruct Hbounds as [Hhalf Hsum].
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p130_tri_safety_wit_18 : p130_tri_safety_wit_18.
Proof.
  pre_process.
  grab_tri_seq_range Htri.
  destruct Htri as [_ Hrange].
  assert (Hz1 : Znth (i - 1) (tri_sequence (i - 1)) 0 = tri (i - 1)).
  {
    unfold tri_sequence, Znth.
    rewrite nth_indep with (d' := tri 0).
    2: {
      rewrite map_length, Zseq_length.
      apply Z2Nat.inj_lt; lia.
    }
    rewrite map_nth.
    rewrite Zseq_nth by lia.
    rewrite Z2Nat.id by lia.
    reflexivity.
  }
  assert (Hz2 : Znth (i - 2) (tri_sequence (i - 1)) 0 = tri (i - 2)).
  {
    unfold tri_sequence, Znth.
    rewrite nth_indep with (d' := tri 0).
    2: {
      rewrite map_length, Zseq_length.
      apply Z2Nat.inj_lt; lia.
    }
    rewrite map_nth.
    rewrite Zseq_nth by lia.
    rewrite Z2Nat.id by lia.
    rewrite Z.add_0_l.
    reflexivity.
  }
  specialize (Hrange i ltac:(lia)).
  destruct Hrange as [_ Hsum].
  destruct Hsum as [Hlo Hhi].
  split_pures.
  - dump_pre_spatial. rewrite Hz1, Hz2. exact Hhi.
  - dump_pre_spatial. rewrite Hz1, Hz2. exact Hlo.
Qed.

Lemma proof_of_p130_tri_safety_wit_21 : p130_tri_safety_wit_21.
Proof.
  pre_process.
  destruct H4 as [Hpoint Hrange].
  assert (Hz1 : Znth (i - 1) (tri_sequence (i - 1)) 0 = tri (i - 1)).
  {
    unfold tri_sequence, Znth.
    rewrite nth_indep with (d' := tri 0).
    2: {
      rewrite length_map, Zseq_length.
      apply Z2Nat.inj_lt; lia.
    }
    rewrite map_nth.
    rewrite Zseq_nth by lia.
    rewrite Z2Nat.id by lia.
    reflexivity.
  }
  assert (Hz2 : Znth (i - 2) (tri_sequence (i - 1)) 0 = tri (i - 2)).
  {
    unfold tri_sequence, Znth.
    rewrite nth_indep with (d' := tri 0).
    2: {
      rewrite length_map, Zseq_length.
      apply Z2Nat.inj_lt; lia.
    }
    rewrite map_nth.
    rewrite Zseq_nth by lia.
    rewrite Z2Nat.id by lia.
    rewrite Z.add_0_l.
    reflexivity.
  }
  assert (Hodd : Z.odd i = true).
  {
    destruct (Z.odd i) eqn:Hiodd; auto.
    pose proof (Zmod_odd i) as Hmod.
    rewrite Hiodd in Hmod.
    simpl in Hmod.
    assert (Hrem0 : Z.rem i 2 = 0).
    { rewrite Z.rem_mod_nonneg by lia. exact Hmod. }
    exfalso; apply H; exact Hrem0.
  }
  assert (Heven_prev : Z.even (i - 1) = true).
  {
    replace (i - 1) with (Z.pred i) by lia.
    rewrite Z.even_pred, Hodd.
    reflexivity.
  }
  assert (Htri_prev : tri (i - 1) = 1 + Z.quot (i - 1) 2).
  {
    unfold tri.
    remember (Z.to_nat (i - 1)) as n eqn:Hn.
    destruct n as [| [| n']].
    - apply f_equal with (f := Z.of_nat) in Hn.
      simpl in Hn.
      rewrite Z2Nat.id in Hn by lia.
      lia.
    - apply f_equal with (f := Z.of_nat) in Hn.
      simpl in Hn.
      rewrite Z2Nat.id in Hn by lia.
      assert (i = 2) by lia.
      subst i.
      exfalso; apply H; reflexivity.
    - simpl.
      assert (Hneq0 : Z.eqb (i - 1) 0 = false) by (apply Z.eqb_neq; lia).
      assert (Hneq1 : Z.eqb (i - 1) 1 = false) by (apply Z.eqb_neq; lia).
      rewrite Hneq0, Hneq1.
      rewrite Heven_prev.
      reflexivity.
  }
  pose proof (Hpoint (i - 2) ltac:(lia)) as Hprev2.
  destruct Hprev2 as [Hprev2_lo Hprev2_hi].
  pose proof (Hrange i ltac:(lia)) as Hsum.
  destruct Hsum as [_ [Hsum_lo Hsum_hi]].
  assert (Hq_nonneg : 0 <= (i + 1) ÷ 2).
  { apply Z.quot_pos; lia. }
  assert (Hq_pos : 0 < (i + 1) ÷ 2).
  { apply Z.quot_str_pos; lia. }
  assert (Hqprev_nonneg : 0 <= (i - 1) ÷ 2).
  { apply Z.quot_pos; lia. }
  assert (Htri_prev_lo : 1 <= tri (i - 1)).
  {
    rewrite Htri_prev.
    pose proof (Z.quot_pos (i - 1) 2 ltac:(lia) ltac:(lia)) as Hq0.
    lia.
  }
  split_pures.
  - dump_pre_spatial. rewrite Hz1, Hz2, Htri_prev in *. lia.
  - dump_pre_spatial. rewrite Hz1, Hz2, Htri_prev in *. lia.
Qed.

Lemma proof_of_p130_tri_safety_wit_22 : p130_tri_safety_wit_22.
Proof.
  pre_process.
  destruct H4 as [Hpoint Hrange].
  assert (Hz1 : Znth (i - 1) (tri_sequence (i - 1)) 0 = tri (i - 1)).
  {
    unfold tri_sequence, Znth.
    rewrite nth_indep with (d' := tri 0).
    2: {
      rewrite length_map, Zseq_length.
      apply Z2Nat.inj_lt; lia.
    }
    rewrite map_nth.
    rewrite Zseq_nth by lia.
    rewrite Z2Nat.id by lia.
    reflexivity.
  }
  assert (Hz2 : Znth (i - 2) (tri_sequence (i - 1)) 0 = tri (i - 2)).
  {
    unfold tri_sequence, Znth.
    rewrite nth_indep with (d' := tri 0).
    2: {
      rewrite length_map, Zseq_length.
      apply Z2Nat.inj_lt; lia.
    }
    rewrite map_nth.
    rewrite Zseq_nth by lia.
    rewrite Z2Nat.id by lia.
    rewrite Z.add_0_l.
    reflexivity.
  }
  assert (Hodd : Z.odd i = true).
  {
    destruct (Z.odd i) eqn:Hiodd; auto.
    pose proof (Zmod_odd i) as Hmod.
    rewrite Hiodd in Hmod.
    simpl in Hmod.
    assert (Hrem0 : Z.rem i 2 = 0).
    { rewrite Z.rem_mod_nonneg by lia. exact Hmod. }
    exfalso; apply H; exact Hrem0.
  }
  assert (Heven_prev : Z.even (i - 1) = true).
  {
    replace (i - 1) with (Z.pred i) by lia.
    rewrite Z.even_pred, Hodd.
    reflexivity.
  }
  assert (Htri_prev : tri (i - 1) = 1 + Z.quot (i - 1) 2).
  {
    unfold tri.
    remember (Z.to_nat (i - 1)) as n eqn:Hn.
    destruct n as [| [| n']].
    - apply f_equal with (f := Z.of_nat) in Hn.
      simpl in Hn.
      rewrite Z2Nat.id in Hn by lia.
      lia.
    - apply f_equal with (f := Z.of_nat) in Hn.
      simpl in Hn.
      rewrite Z2Nat.id in Hn by lia.
      assert (i = 2) by lia.
      subst i.
      exfalso; apply H; reflexivity.
    - simpl.
      assert (Hneq0 : Z.eqb (i - 1) 0 = false) by (apply Z.eqb_neq; lia).
      assert (Hneq1 : Z.eqb (i - 1) 1 = false) by (apply Z.eqb_neq; lia).
      rewrite Hneq0, Hneq1.
      rewrite Heven_prev.
      reflexivity.
  }
  pose proof (Hpoint (i - 2) ltac:(lia)) as Hprev2.
  destruct Hprev2 as [Hprev2_lo Hprev2_hi].
  pose proof (Hrange i ltac:(lia)) as Hsum.
  destruct Hsum as [_ [Hsum_lo Hsum_hi]].
  assert (Hq_pos : 0 < (i + 1) ÷ 2).
  { apply Z.quot_str_pos; lia. }
  assert (Hqprev_nonneg : 0 <= (i - 1) ÷ 2).
  { apply Z.quot_pos; lia. }
  split_pures.
  - dump_pre_spatial. rewrite Hz1, Hz2, Htri_prev in *. lia.
  - dump_pre_spatial. rewrite Hz1, Hz2, Htri_prev in *. lia.
Qed.

Lemma proof_of_p130_tri_entail_wit_1 : p130_tri_entail_wit_1.
Proof.
  pre_process.
  unfold tri_sequence.
  simpl.
  sep_apply_l_atomic (IntArray.seg_single retval_2 0 1).
  sep_apply_l_atomic (IntArray.seg_single retval_2 1 3).
  sep_apply_l_atomic (IntArray.seg_merge_to_seg retval_2 0 1 2 (1 :: nil) (3 :: nil)).
  2: { lia. }
  sep_apply (IntArray.seg_to_full retval_2 0 2 (1 :: 3 :: nil)).
  replace (retval_2 + 0 * sizeof ( INT )) with retval_2 by lia.
  replace (2 - 0) with 2 by lia.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
Qed.

Lemma proof_of_p130_tri_entail_wit_2_1 : p130_tri_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
Qed.

Lemma proof_of_p130_tri_entail_wit_2_2 : p130_tri_entail_wit_2_2.
Proof.
  pre_process.
  assert (Hz1 : Znth (i - 1) (tri_sequence (i - 1)) 0 = tri (i - 1)).
  {
    unfold tri_sequence, Znth.
    rewrite nth_indep with (d' := tri 0).
    2: {
      rewrite map_length, Zseq_length.
      apply Z2Nat.inj_lt; lia.
    }
    rewrite map_nth.
    rewrite Zseq_nth by lia.
    rewrite Z2Nat.id by lia.
    reflexivity.
  }
  assert (Hz2 : Znth (i - 2) (tri_sequence (i - 1)) 0 = tri (i - 2)).
  {
    unfold tri_sequence, Znth.
    rewrite nth_indep with (d' := tri 0).
    2: {
      rewrite map_length, Zseq_length.
      apply Z2Nat.inj_lt; lia.
    }
    rewrite map_nth.
    rewrite Zseq_nth by lia.
    rewrite Z2Nat.id by lia.
    rewrite Z.add_0_l.
    reflexivity.
  }
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
Qed.

Lemma proof_of_p130_tri_return_wit_1 : p130_tri_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = n0 + 1) by lia.
  subst i.
  Exists (tri_sequence n0).
  Exists (n0 + 1).
  Exists data_2.
  rewrite IntArray.undef_seg_empty.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      unfold tri_sequence.
      rewrite Zlength_map.
      rewrite Zlength_Zseq.
      lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      unfold problem_130_spec.
      split; [exact H2 | reflexivity].
Qed.

Lemma proof_of_p130_tri_return_wit_2 : p130_tri_return_wit_2.
Proof.
  pre_process.
  subst n_pre n0.
  Exists (tri_sequence 0).
  Exists 1.
  Exists retval_2.
  unfold tri_sequence.
  simpl.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      unfold problem_130_spec.
      split; [lia | reflexivity].
Qed.
