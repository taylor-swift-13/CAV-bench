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
From SimpleC.EE.CAV.proof_20260625_0814456193_p106_f Require Import p106_f_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p106_f.
Local Open Scope sac.

Lemma proof_of_p106_f_safety_wit_4 : p106_f_safety_wit_4.
Proof.
  pre_process.
  assert (Hrange := H7 (i + 1)).
  assert (1 <= i + 1 <= n0) by lia.
  specialize (Hrange H11).
  destruct Hrange as [_ [Htri _]].
  assert (Htri_step : triangular (i + 1) = triangular i + (i + 1)).
  {
    unfold triangular.
    rewrite Z2Nat.inj_add by lia.
    replace (Z.to_nat i + Z.to_nat 1)%nat with (S (Z.to_nat i)) by lia.
    simpl.
    assert (Z.leb (i + 1) 0 = false) by (apply Z.leb_gt; lia).
    rewrite H12.
    replace (i + 1 - 1) with i by lia.
    reflexivity.
  }
  subst s.
  rewrite Htri_step in Htri.
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p106_f_safety_wit_7 : p106_f_safety_wit_7.
Proof.
  pre_process.
  assert (Hrange := H7 (i + 1)).
  assert (1 <= i + 1 <= n0) by lia.
  specialize (Hrange H11).
  destruct Hrange as [_ [_ Hfac]].
  assert (Hfac_step : factorial (i + 1) = factorial i * (i + 1)).
  {
    unfold factorial.
    rewrite Z2Nat.inj_add by lia.
    replace (Z.to_nat i + Z.to_nat 1)%nat with (S (Z.to_nat i)) by lia.
    simpl.
    destruct (Z.leb (i + 1) 1) eqn:Heq.
    - apply Z.leb_le in Heq.
      assert (i = 0) by lia.
      subst i.
      simpl.
      lia.
    - apply Z.leb_gt in Heq.
      replace (i + 1 - 1) with i by lia.
      lia.
  }
  subst p.
  rewrite Hfac_step in Hfac.
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p106_f_entail_wit_1 : p106_f_entail_wit_1.
Proof.
  pre_process.
  subst n_pre.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 n0).
  change (sublist 0 0 (f_seq n0)) with (@nil Z).
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - cancel (IntArray.undef_seg retval_2 0 n0).
    cancel ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> retval_2).
    cancel ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n0).
    cancel ((( &( "n" ) )) # Int  |-> n0).
  - split_pures; dump_pre_spatial.
    + exact H0.
    + exact H.
    + exact H2.
    + exact H3.
    + lia.
    + lia.
    + exact H4.
    + exact H5.
    + unfold f_seq.
      rewrite Zlength_correct.
      rewrite length_map.
      rewrite Zseq_length.
      lia.
    + unfold triangular.
      simpl.
      reflexivity.
    + unfold factorial.
      simpl.
      reflexivity.
    + reflexivity.
Qed.

Lemma proof_of_p106_f_entail_wit_2_1 : p106_f_entail_wit_2_1.
Proof.
  pre_process.
  assert (Htri_step : triangular (i + 1) = triangular i + (i + 1)).
  {
    unfold triangular.
    rewrite Z2Nat.inj_add by lia.
    replace (Z.to_nat i + Z.to_nat 1)%nat with (S (Z.to_nat i)) by lia.
    simpl.
    assert (Z.leb (i + 1) 0 = false) by (apply Z.leb_gt; lia).
    rewrite H12.
    replace (i + 1 - 1) with i by lia.
    reflexivity.
  }
  assert (Hfac_step : factorial (i + 1) = factorial i * (i + 1)).
  {
    unfold factorial.
    rewrite Z2Nat.inj_add by lia.
    replace (Z.to_nat i + Z.to_nat 1)%nat with (S (Z.to_nat i)) by lia.
    simpl.
    destruct (Z.leb (i + 1) 1) eqn:Heq.
    - apply Z.leb_le in Heq.
      assert (i = 0) by lia.
      subst i.
      simpl.
      lia.
    - apply Z.leb_gt in Heq.
      replace (i + 1 - 1) with i by lia.
      lia.
  }
  assert (Heven : Z.even (i + 1) = true).
  {
    destruct (Z.even (i + 1)) eqn:Heven'; auto.
    exfalso.
    pose proof (Zmod_even (i + 1)) as Hmod.
    rewrite Heven' in Hmod.
    simpl in Hmod.
    assert (Hone : (i + 1) mod 2 = 1) by exact Hmod.
    assert (Hmod0 : (i + 1) mod 2 = 0).
    {
      rewrite Z.rem_mod_nonneg in H by lia.
      exact H.
    }
    assert (0 = 1) by (rewrite <- Hmod0; exact Hone).
    discriminate.
  }
  assert (Hnth : Znth i (f_seq n0) 0 = p * (i + 1)).
  {
    subst p.
    unfold Znth, f_seq, f_elem.
    rewrite (map_nth_len _ _ _ _ (Z.to_nat i) 0%Z 0%Z) by (rewrite Zseq_length; lia).
    rewrite Zseq_nth by lia.
    rewrite Z2Nat.id by lia.
    replace (0 + i + 1) with (i + 1) by lia.
    rewrite Heven.
    rewrite Hfac_step.
    lia.
  }
  assert (Hsub :
    sublist 0 (i + 1) (f_seq n0) =
    sublist 0 i (f_seq n0) ++ p * (i + 1) :: nil).
  {
    rewrite (sublist_split 0 (i + 1) i (f_seq n0)) by lia.
    rewrite (sublist_single 0 i (f_seq n0)) by (rewrite H9; lia).
    simpl.
    rewrite Hnth.
    reflexivity.
  }
  rewrite Hsub.
  split_pure_spatial.
  - cancel (IntArray.seg data 0 (i + 1) (sublist 0 i (f_seq n0) ++ p * (i + 1) :: nil)).
    cancel (IntArray.undef_seg data (i + 1) n0).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n0).
  - split_pures; dump_pre_spatial.
    + exact H1.
    + exact H2.
    + exact H3.
    + exact H4.
    + lia.
    + lia.
    + exact H7.
    + exact H8.
    + exact H9.
    + subst s.
      rewrite Htri_step.
      reflexivity.
    + subst p.
      rewrite Hfac_step.
      lia.
Qed.

Lemma proof_of_p106_f_entail_wit_2_2 : p106_f_entail_wit_2_2.
Proof.
  pre_process.
  assert (Htri_step : triangular (i + 1) = triangular i + (i + 1)).
  {
    unfold triangular.
    rewrite Z2Nat.inj_add by lia.
    replace (Z.to_nat i + Z.to_nat 1)%nat with (S (Z.to_nat i)) by lia.
    simpl.
    assert (Z.leb (i + 1) 0 = false) by (apply Z.leb_gt; lia).
    rewrite H12.
    replace (i + 1 - 1) with i by lia.
    reflexivity.
  }
  assert (Hfac_step : factorial (i + 1) = factorial i * (i + 1)).
  {
    unfold factorial.
    rewrite Z2Nat.inj_add by lia.
    replace (Z.to_nat i + Z.to_nat 1)%nat with (S (Z.to_nat i)) by lia.
    simpl.
    destruct (Z.leb (i + 1) 1) eqn:Heq.
    - apply Z.leb_le in Heq.
      assert (i = 0) by lia.
      subst i.
      simpl.
      lia.
    - apply Z.leb_gt in Heq.
      replace (i + 1 - 1) with i by lia.
      lia.
  }
  assert (Heven : Z.even (i + 1) = false).
  {
    destruct (Z.even (i + 1)) eqn:Heven'; auto.
    exfalso.
    pose proof (Zmod_even (i + 1)) as Hmod.
    rewrite Heven' in Hmod.
    simpl in Hmod.
    assert (Hrem0 : (i + 1) % 2 = 0).
    {
      rewrite Z.rem_mod_nonneg by lia.
      exact Hmod.
    }
    apply H.
    exact Hrem0.
  }
  assert (Hnth : Znth i (f_seq n0) 0 = s + (i + 1)).
  {
    subst s.
    unfold Znth, f_seq, f_elem.
    rewrite (map_nth_len _ _ _ _ (Z.to_nat i) 0%Z 0%Z) by (rewrite Zseq_length; lia).
    rewrite Zseq_nth by lia.
    rewrite Z2Nat.id by lia.
    replace (0 + i + 1) with (i + 1) by lia.
    rewrite Heven.
    rewrite Htri_step.
    reflexivity.
  }
  assert (Hsub :
    sublist 0 (i + 1) (f_seq n0) =
    sublist 0 i (f_seq n0) ++ s + (i + 1) :: nil).
  {
    rewrite (sublist_split 0 (i + 1) i (f_seq n0)) by lia.
    rewrite (sublist_single 0 i (f_seq n0)) by (rewrite H9; lia).
    simpl.
    rewrite Hnth.
    reflexivity.
  }
  rewrite Hsub.
  split_pure_spatial.
  - cancel (IntArray.seg data 0 (i + 1) (sublist 0 i (f_seq n0) ++ s + (i + 1) :: nil)).
    cancel (IntArray.undef_seg data (i + 1) n0).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n0).
  - split_pures; dump_pre_spatial.
    + exact H1.
    + exact H2.
    + exact H3.
    + exact H4.
    + lia.
    + lia.
    + exact H7.
    + exact H8.
    + exact H9.
    + subst s.
      rewrite Htri_step.
      lia.
    + subst p.
      rewrite Hfac_step.
      reflexivity.
Qed.

Lemma proof_of_p106_f_return_wit_1 : p106_f_return_wit_1.
Proof.
  pre_process.
  Exists (f_seq n0) n0 data_2.
  assert (Hi : i = n0) by lia.
  subst i.
  rewrite (sublist_self (f_seq n0) n0) by exact (eq_sym H8).
  rewrite IntArray.undef_seg_empty.
  split_pure_spatial.
  - sep_apply (IntArray.seg_to_full data_2 0 n0 (f_seq n0)).
    replace (data_2 + 0 * sizeof (INT)) with data_2 by lia.
    rewrite Z.sub_0_r.
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n0).
    cancel (IntArray.full data_2 n0 (f_seq n0)).
  - split_pures; dump_pre_spatial.
    + exact H0.
    + exact H1.
    + reflexivity.
    + exact (eq_sym H8).
    + reflexivity.
    + unfold problem_106_spec.
      split; [exact H6 | reflexivity].
Qed.
