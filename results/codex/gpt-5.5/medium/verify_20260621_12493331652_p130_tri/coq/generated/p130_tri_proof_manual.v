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
From SimpleC.EE.CAV.verify_20260621_12493331652_p130_tri Require Import p130_tri_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p130_tri.
Local Open Scope sac.

Lemma proof_of_p130_tri_safety_wit_14 : p130_tri_safety_wit_14.
Proof.
  pre_process.
  destruct H6 as [_ Hrange].
  specialize (Hrange i ltac:(lia)).
  entailer!.
Qed.

Lemma proof_of_p130_tri_safety_wit_18 : p130_tri_safety_wit_18.
Proof.
  pre_process.
  assert (Hz1 : Znth (i - 1 - 0) (sublist 0 i (tri_sequence n0)) 0 = tri (i - 1)).
  {
    replace (i - 1 - 0) with (i - 1) by lia.
    rewrite Znth_sublist0 by lia.
    unfold tri_sequence, Znth.
    rewrite map_nth_len with (dy := 0%Z) by (rewrite Zseq_length; lia).
    rewrite Zseq_nth by lia.
    replace (0 + Z.of_nat (Z.to_nat (i - 1))) with (i - 1) by lia.
    reflexivity.
  }
  assert (Hz2 : Znth (i - 2 - 0) (sublist 0 i (tri_sequence n0)) 0 = tri (i - 2)).
  {
    replace (i - 2 - 0) with (i - 2) by lia.
    rewrite Znth_sublist0 by lia.
    unfold tri_sequence, Znth.
    rewrite map_nth_len with (dy := 0%Z) by (rewrite Zseq_length; lia).
    rewrite Zseq_nth by lia.
    replace (0 + Z.of_nat (Z.to_nat (i - 2))) with (i - 2) by lia.
    reflexivity.
  }
  rewrite Hz1, Hz2.
  destruct H6 as [_ Hrange].
  specialize (Hrange i ltac:(lia)).
  entailer!.
Qed.

Lemma proof_of_p130_tri_safety_wit_21 : p130_tri_safety_wit_21.
Proof.
  pre_process.
  assert (Hz1 : Znth (i - 1 - 0) (sublist 0 i (tri_sequence n0)) 0 = tri (i - 1)).
  {
    replace (i - 1 - 0) with (i - 1) by lia.
    rewrite Znth_sublist0 by lia.
    unfold tri_sequence, Znth.
    rewrite map_nth_len with (dy := 0%Z) by (rewrite Zseq_length; lia).
    rewrite Zseq_nth by lia.
    replace (0 + Z.of_nat (Z.to_nat (i - 1))) with (i - 1) by lia.
    reflexivity.
  }
  assert (Hz2 : Znth (i - 2 - 0) (sublist 0 i (tri_sequence n0)) 0 = tri (i - 2)).
  {
    replace (i - 2 - 0) with (i - 2) by lia.
    rewrite Znth_sublist0 by lia.
    unfold tri_sequence, Znth.
    rewrite map_nth_len with (dy := 0%Z) by (rewrite Zseq_length; lia).
    rewrite Zseq_nth by lia.
    replace (0 + Z.of_nat (Z.to_nat (i - 2))) with (i - 2) by lia.
    reflexivity.
  }
  rewrite Hz1, Hz2.
  assert (Htri_nonneg : forall fuel j, 0 <= j -> 0 <= tri_fuel fuel j).
  {
    induction fuel; intros j Hj; simpl.
    - destruct (Z.eqb_spec j 1); lia.
    - destruct (Z.eqb_spec j 0); try lia.
      destruct (Z.eqb_spec j 1); try lia.
      destruct (Z.even j) eqn:Hev.
      + pose proof (Z.quot_pos j 2 ltac:(lia) ltac:(lia)).
        change (0 <= 1 + j ÷ 2).
        lia.
      + assert (0 <= j - 2).
        {
          destruct (Z_lt_le_dec (j - 2) 0) as [Hlt | Hle]; [| lia].
          assert (j = 2) by lia.
          subst j.
          discriminate.
        }
        specialize (IHfuel (j - 2) H9).
        pose proof (Z.quot_pos (j - 1) 2 ltac:(lia) ltac:(lia)).
        pose proof (Z.quot_pos (j + 1) 2 ltac:(lia) ltac:(lia)).
        change (0 <= (1 + (j - 1) ÷ 2) + tri_fuel fuel (j - 2) +
                     (1 + (j + 1) ÷ 2)).
        lia.
  }
  assert (Hnonneg1 : 0 <= tri (i - 1)) by (unfold tri; apply Htri_nonneg; lia).
  assert (Hnonneg2 : 0 <= tri (i - 2)) by (unfold tri; apply Htri_nonneg; lia).
  assert (Hqnonneg : 0 <= (i + 1) ÷ 2) by (apply Z.quot_pos; lia).
  destruct H6 as [_ Hrange].
  specialize (Hrange i ltac:(lia)).
  entailer!.
Qed.

Lemma proof_of_p130_tri_safety_wit_22 : p130_tri_safety_wit_22.
Proof.
  pre_process.
  assert (Hz1 : Znth (i - 1 - 0) (sublist 0 i (tri_sequence n0)) 0 = tri (i - 1)).
  {
    replace (i - 1 - 0) with (i - 1) by lia.
    rewrite Znth_sublist0 by lia.
    unfold tri_sequence, Znth.
    rewrite map_nth_len with (dy := 0%Z) by (rewrite Zseq_length; lia).
    rewrite Zseq_nth by lia.
    replace (0 + Z.of_nat (Z.to_nat (i - 1))) with (i - 1) by lia.
    reflexivity.
  }
  assert (Hz2 : Znth (i - 2 - 0) (sublist 0 i (tri_sequence n0)) 0 = tri (i - 2)).
  {
    replace (i - 2 - 0) with (i - 2) by lia.
    rewrite Znth_sublist0 by lia.
    unfold tri_sequence, Znth.
    rewrite map_nth_len with (dy := 0%Z) by (rewrite Zseq_length; lia).
    rewrite Zseq_nth by lia.
    replace (0 + Z.of_nat (Z.to_nat (i - 2))) with (i - 2) by lia.
    reflexivity.
  }
  rewrite Hz1, Hz2.
  assert (Htri_nonneg : forall fuel j, 0 <= j -> 0 <= tri_fuel fuel j).
  {
    induction fuel; intros j Hj; simpl.
    - destruct (Z.eqb_spec j 1); lia.
    - destruct (Z.eqb_spec j 0); try lia.
      destruct (Z.eqb_spec j 1); try lia.
      destruct (Z.even j) eqn:Hev.
      + pose proof (Z.quot_pos j 2 ltac:(lia) ltac:(lia)).
        change (0 <= 1 + j ÷ 2).
        lia.
      + assert (0 <= j - 2).
        {
          destruct (Z_lt_le_dec (j - 2) 0) as [Hlt | Hle]; [| lia].
          assert (j = 2) by lia.
          subst j.
          discriminate.
        }
        specialize (IHfuel (j - 2) H9).
        pose proof (Z.quot_pos (j - 1) 2 ltac:(lia) ltac:(lia)).
        pose proof (Z.quot_pos (j + 1) 2 ltac:(lia) ltac:(lia)).
        change (0 <= (1 + (j - 1) ÷ 2) + tri_fuel fuel (j - 2) +
                     (1 + (j + 1) ÷ 2)).
        lia.
  }
  assert (Hnonneg1 : 0 <= tri (i - 1)) by (unfold tri; apply Htri_nonneg; lia).
  assert (Hnonneg2 : 0 <= tri (i - 2)) by (unfold tri; apply Htri_nonneg; lia).
  assert (Hqnonneg : 0 <= (i + 1) ÷ 2) by (apply Z.quot_pos; lia).
  destruct H6 as [_ Hrange].
  specialize (Hrange i ltac:(lia)).
  entailer!.
Qed.

Lemma proof_of_p130_tri_entail_wit_1 : p130_tri_entail_wit_1.
Proof.
  pre_process.
  subst n_pre.
  subst n0.
  Exists (tri_sequence 0) 1.
  change (tri_sequence 0) with (1 :: nil).
  sep_apply (IntArray.seg_single retval_2 0 1).
  rewrite IntArray.undef_seg_empty.
  sep_apply (IntArray.seg_to_full retval_2 0 1 (1 :: nil)).
  replace (retval_2 + 0 * sizeof (INT)) with retval_2 by lia.
  replace (1 - 0) with 1 by lia.
  replace (0 + 1) with 1 by lia.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try reflexivity;
      unfold problem_130_spec; try split; try lia; reflexivity.
Qed.

Lemma proof_of_p130_tri_entail_wit_2 : p130_tri_entail_wit_2.
Proof.
  pre_process.
  subst n_pre.
  assert (Hlen_tri : 2 <= Zlength (tri_sequence n0)).
  {
    unfold tri_sequence.
    rewrite Zlength_correct, map_length, Zseq_length.
    rewrite Z2Nat.id by lia.
    lia.
  }
  assert (Hz0 : Znth 0 (tri_sequence n0) 0 = 1).
  {
    unfold tri_sequence, Znth.
    rewrite map_nth_len with (dy := 0%Z) by (rewrite Zseq_length; lia).
    rewrite Zseq_nth by lia.
    reflexivity.
  }
  assert (Hz1 : Znth 1 (tri_sequence n0) 0 = 3).
  {
    unfold tri_sequence, Znth.
    rewrite map_nth_len with (dy := 0%Z) by (rewrite Zseq_length; lia).
    rewrite Zseq_nth by lia.
    reflexivity.
  }
  assert (Hprefix : sublist 0 2 (tri_sequence n0) = 1 :: 3 :: nil).
  {
    pose proof (sublist_single 0 0 (tri_sequence n0) ltac:(lia)) as Hs0.
    pose proof (sublist_single 0 1 (tri_sequence n0) ltac:(lia)) as Hs1.
    change (0 + 1) with 1 in Hs0.
    change (1 + 1) with 2 in Hs1.
    rewrite (sublist_split 0 2 1 (tri_sequence n0)) by lia.
    rewrite Hs0, Hs1.
    rewrite Hz0, Hz1.
    reflexivity.
  }
  sep_apply (IntArray.seg_single retval_2 1 3).
  sep_apply (IntArray.seg_single retval_2 0 1).
  sep_apply (IntArray.seg_merge_to_seg retval_2 0 1 2 (1 :: nil) (3 :: nil)).
  2: { lia. }
  simpl.
  rewrite <- Hprefix.
  replace (1 + 1) with 2 by lia.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_p130_tri_entail_wit_3_1 : p130_tri_entail_wit_3_1.
Proof.
  pre_process.
  assert (Hlen_tri : Zlength (tri_sequence n0) = n0 + 1).
  {
    unfold tri_sequence.
    rewrite Zlength_correct, map_length, Zseq_length.
    rewrite Z2Nat.id by lia.
    reflexivity.
  }
  assert (Hz_i : Znth i (tri_sequence n0) 0 = tri i).
  {
    unfold tri_sequence, Znth.
    rewrite map_nth_len with (dy := 0%Z) by (rewrite Zseq_length; lia).
    rewrite Zseq_nth by lia.
    replace (0 + Z.of_nat (Z.to_nat i)) with i by lia.
    reflexivity.
  }
  assert (Htri_i : tri i = 1 + i ÷ 2).
  {
    unfold tri.
    assert (Hfuel_exists : exists fuel, Z.to_nat i = S (S fuel)).
    {
      destruct (Z.to_nat i) as [| [| fuel]] eqn:Hfuel.
      - rewrite <- (Z2Nat.id i) in H7 by lia.
        rewrite Hfuel in H7.
        lia.
      - rewrite <- (Z2Nat.id i) in H7 by lia.
        rewrite Hfuel in H7.
        lia.
      - exists fuel.
        reflexivity.
    }
    destruct Hfuel_exists as [fuel Hfuel].
    rewrite Hfuel.
    cbn [tri_fuel].
    destruct (Z.eqb_spec i 0); try lia.
    destruct (Z.eqb_spec i 1); try lia.
    assert (Z.even i = true).
    {
      pose proof (proj1 (Z.rem_mod_eq_0 i 2 ltac:(lia)) H) as Hmod.
      rewrite Zeven_mod.
      rewrite Hmod.
      reflexivity.
    }
    rewrite H9.
    reflexivity.
  }
  assert (Hext :
    sublist 0 (i + 1) (tri_sequence n0) =
    sublist 0 i (tri_sequence n0) ++ (1 + i ÷ 2) :: nil).
  {
    pose proof (sublist_single 0 i (tri_sequence n0) ltac:(lia)) as Hsingle.
    change (i + 1) with (i + 1) in Hsingle.
    rewrite (sublist_split 0 (i + 1) i (tri_sequence n0)) by lia.
    rewrite Hsingle.
    rewrite Hz_i, Htri_i.
    reflexivity.
  }
  rewrite Hext.
  entailer!.
Qed.

Lemma proof_of_p130_tri_entail_wit_3_2 : p130_tri_entail_wit_3_2.
Proof.
  pre_process.
  assert (Hlen_tri : Zlength (tri_sequence n0) = n0 + 1).
  {
    unfold tri_sequence.
    rewrite Zlength_correct, map_length, Zseq_length.
    rewrite Z2Nat.id by lia.
    reflexivity.
  }
  assert (Hz_i : Znth i (tri_sequence n0) 0 = tri i).
  {
    unfold tri_sequence, Znth.
    rewrite map_nth_len with (dy := 0%Z) by (rewrite Zseq_length; lia).
    rewrite Zseq_nth by lia.
    replace (0 + Z.of_nat (Z.to_nat i)) with i by lia.
    reflexivity.
  }
  assert (Hz1 : Znth (i - 1 - 0) (sublist 0 i (tri_sequence n0)) 0 = tri (i - 1)).
  {
    replace (i - 1 - 0) with (i - 1) by lia.
    rewrite Znth_sublist0 by lia.
    unfold tri_sequence, Znth.
    rewrite map_nth_len with (dy := 0%Z) by (rewrite Zseq_length; lia).
    rewrite Zseq_nth by lia.
    replace (0 + Z.of_nat (Z.to_nat (i - 1))) with (i - 1) by lia.
    reflexivity.
  }
  assert (Hz2 : Znth (i - 2 - 0) (sublist 0 i (tri_sequence n0)) 0 = tri (i - 2)).
  {
    replace (i - 2 - 0) with (i - 2) by lia.
    rewrite Znth_sublist0 by lia.
    unfold tri_sequence, Znth.
    rewrite map_nth_len with (dy := 0%Z) by (rewrite Zseq_length; lia).
    rewrite Zseq_nth by lia.
    replace (0 + Z.of_nat (Z.to_nat (i - 2))) with (i - 2) by lia.
    reflexivity.
  }
  assert (Hev_i : Z.even i = false).
  {
    assert (Hmodnz : i mod 2 <> 0).
    {
      rewrite <- (Z.rem_mod_nonneg i 2) by lia.
      exact H.
    }
    destruct (Z.even i) eqn:Hev; [| reflexivity].
    rewrite Zmod_even in Hmodnz.
    rewrite Hev in Hmodnz.
    congruence.
  }
  assert (Hi_ge3 : 3 <= i).
  {
    assert (i <> 2).
    {
      intro Hi2.
      subst i.
      change (Z.rem 2 2 <> 0) in H.
      rewrite Z.rem_same in H by lia.
      congruence.
    }
    lia.
  }
  assert (Htri_prev : tri (i - 1) = 1 + (i - 1) ÷ 2).
  {
    unfold tri.
    assert (exists fuel, Z.to_nat (i - 1) = S (S fuel)).
    {
      destruct (Z.to_nat (i - 1)) as [| [| fuel]] eqn:Hfuel.
      - assert (2 <= Z.of_nat (Z.to_nat (i - 1))) by
            (rewrite Z2Nat.id by lia; lia).
        rewrite Hfuel in H9.
        lia.
      - assert (2 <= Z.of_nat (Z.to_nat (i - 1))) by
            (rewrite Z2Nat.id by lia; lia).
        rewrite Hfuel in H9.
        lia.
      - exists fuel.
        reflexivity.
    }
    destruct H9 as [fuel Hfuel].
    rewrite Hfuel.
    simpl.
    destruct (Z.eqb_spec (i - 1) 0); try lia.
    destruct (Z.eqb_spec (i - 1) 1); try lia.
    assert (Z.even (i - 1) = true).
    {
      replace (i - 1) with (Z.pred i) by lia.
      rewrite Z.even_pred, Zodd_even_bool, Hev_i.
      reflexivity.
    }
    rewrite H9.
    reflexivity.
  }
  assert (Htri_fuel_stable :
    forall m extra, tri_fuel (m + extra)%nat (Z.of_nat m) = tri (Z.of_nat m)).
  {
    intro m.
    induction m as [m IH] using lt_wf_ind.
    intros extra.
    destruct m as [| [| m]].
    - destruct extra; reflexivity.
    - destruct extra; reflexivity.
    - unfold tri.
      rewrite Nat2Z.id.
      change (Z.to_nat (Z.of_nat (S (S m)))) with (S (S m)).
      replace (S (S m) + extra)%nat with (S (S (m + extra)))%nat by lia.
      cbn [tri_fuel].
      destruct (Z.eqb_spec (Z.of_nat (S (S m))) 0); try lia.
      destruct (Z.eqb_spec (Z.of_nat (S (S m))) 1); try lia.
      destruct (Z.even (Z.of_nat (S (S m)))) eqn:Heven; [reflexivity |].
      replace (Z.of_nat (S (S m)) - 2) with (Z.of_nat m) by lia.
      destruct (Z.eqb_spec (Z.of_nat m) 0); try lia.
      destruct (Z.eqb_spec (Z.of_nat m) 1); try lia.
      destruct (Z.even (Z.of_nat m)) eqn:Heven_m; [reflexivity |].
      destruct m as [| [| m2]]; try lia.
      replace (Z.of_nat (S (S m2)) - 2) with (Z.of_nat m2) by lia.
      replace (tri_fuel (S (S m2) + extra) (Z.of_nat m2))
        with (tri_fuel (m2 + (2 + extra)) (Z.of_nat m2)).
      2: { replace (S (S m2) + extra)%nat with (m2 + (2 + extra))%nat by lia.
           reflexivity. }
      replace (tri_fuel (S (S m2)) (Z.of_nat m2))
        with (tri_fuel (m2 + 2) (Z.of_nat m2)).
      2: { replace (S (S m2)) with (m2 + 2)%nat by lia.
           reflexivity. }
      rewrite (IH m2 ltac:(lia) (2 + extra)%nat).
      rewrite (IH m2 ltac:(lia) 2%nat).
      reflexivity.
  }
  assert (Htri_i :
    tri i = tri (i - 1) + tri (i - 2) + 1 + (i + 1) ÷ 2).
  {
    unfold tri at 1.
    assert (Hfuel_exists : exists fuel, Z.to_nat i = S (S fuel)).
    {
      destruct (Z.to_nat i) as [| [| fuel]] eqn:Hfuel.
      - rewrite <- (Z2Nat.id i) in H7 by lia.
        rewrite Hfuel in H7.
        lia.
      - rewrite <- (Z2Nat.id i) in H7 by lia.
        rewrite Hfuel in H7.
        lia.
      - exists fuel.
        reflexivity.
    }
    destruct Hfuel_exists as [fuel Hfuel].
    rewrite Hfuel.
    cbn [tri_fuel].
    destruct (Z.eqb_spec i 0); try lia.
    destruct (Z.eqb_spec i 1); try lia.
    rewrite Hev_i.
    assert (Hfuel2 : fuel = Z.to_nat (i - 2)).
    {
      apply Nat2Z.inj.
      rewrite Z2Nat.id by lia.
      assert (Z.of_nat (Z.to_nat i) = Z.of_nat (S (S fuel))) as HfuelZ by
          (rewrite Hfuel; reflexivity).
      rewrite Z2Nat.id in HfuelZ by lia.
      simpl in HfuelZ.
      lia.
    }
    change (1 + (i - 1) ÷ 2 + tri_fuel (S fuel) (i - 2) + (1 + (i + 1) ÷ 2) =
            tri (i - 1) + tri (i - 2) + 1 + (i + 1) ÷ 2).
    rewrite Htri_prev.
    replace (tri_fuel (S fuel) (i - 2)) with (tri (i - 2)).
    2: {
      replace (i - 2) with (Z.of_nat fuel).
      - replace (S fuel) with (fuel + 1)%nat by lia.
        symmetry.
        apply Htri_fuel_stable.
      - rewrite Hfuel2.
        rewrite Z2Nat.id by lia.
        reflexivity.
    }
    lia.
  }
  assert (Hext :
    sublist 0 (i + 1) (tri_sequence n0) =
    sublist 0 i (tri_sequence n0) ++
      (((Znth (i - 1 - 0) (sublist 0 i (tri_sequence n0)) 0 +
         Znth (i - 2 - 0) (sublist 0 i (tri_sequence n0)) 0) + 1) +
       (i + 1) ÷ 2) :: nil).
  {
    pose proof (sublist_single 0 i (tri_sequence n0) ltac:(lia)) as Hsingle.
    rewrite (sublist_split 0 (i + 1) i (tri_sequence n0)) by lia.
    rewrite Hsingle.
    rewrite Hz_i, Htri_i, Hz1, Hz2.
    reflexivity.
  }
  rewrite Hext.
  entailer!.
Qed.

Lemma proof_of_p130_tri_entail_wit_4 : p130_tri_entail_wit_4.
Proof.
  pre_process.
  assert (Hi : i = n0 + 1) by lia.
  subst i.
  assert (Hlen_tri : Zlength (tri_sequence n0) = n0 + 1).
  {
    unfold tri_sequence.
    rewrite Zlength_correct, map_length, Zseq_length.
    rewrite Z2Nat.id by lia.
    reflexivity.
  }
  assert (Hsub : sublist 0 (n0 + 1) (tri_sequence n0) = tri_sequence n0).
  {
    apply sublist_self.
    symmetry.
    exact Hlen_tri.
  }
  rewrite Hsub.
  rewrite IntArray.undef_seg_empty.
  sep_apply (IntArray.seg_to_full data 0 (n0 + 1) (tri_sequence n0)).
  replace (data + 0 * sizeof (INT)) with data by lia.
  replace (n0 + 1 - 0) with (n0 + 1) by lia.
  Exists (tri_sequence n0) (n0 + 1).
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption; try reflexivity.
    unfold problem_130_spec.
    split; [lia | reflexivity].
Qed.

Lemma proof_of_p130_tri_return_wit_1 : p130_tri_return_wit_1.
Proof.
  pre_process.
  Exists output_l_2 output_size_2 data_2.
  split_pure_spatial.
  - cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data_2).
    cancel (&( out # "<anonymous struct>" ->ₛ "size") # Int |-> output_size_2).
    cancel (IntArray.full data_2 output_size_2 output_l_2).
  - split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity.
Qed.

Lemma proof_of_p130_tri_return_wit_2 : p130_tri_return_wit_2.
Proof.
  pre_process.
  Exists output_l_2 output_size_2 data_2.
  split_pure_spatial.
  - cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data_2).
    cancel (&( out # "<anonymous struct>" ->ₛ "size") # Int |-> output_size_2).
    cancel (IntArray.full data_2 output_size_2 output_l_2).
  - split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity.
Qed.
