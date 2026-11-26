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
From SimpleC.EE.CAV.verify_20260609_17284223809_p106_f Require Import p106_f_goal.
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
  assert (Htri_succ : triangular (i + 1) = triangular i + (i + 1)).
  {
    unfold triangular.
    rewrite Z2Nat.inj_add by lia.
    change (Z.to_nat 1) with 1%nat.
    rewrite Nat.add_1_r.
    simpl.
    replace (i + 1 - 1) with i by lia.
    destruct (Z.leb (i + 1) 0) eqn:Heq.
    - apply Z.leb_le in Heq. lia.
    - reflexivity.
  }
  split_pures.
  - dump_pre_spatial.
    rewrite H5.
    rewrite <- Htri_succ.
    assert (Hbound : 1 <= i + 1 <= n_pre) by lia.
    pose proof (H8 (i + 1) Hbound) as Hbounds.
    destruct Hbounds as [_ [Htri_bounds _]].
    exact (proj2 Htri_bounds).
  - dump_pre_spatial.
    rewrite H5.
    rewrite <- Htri_succ.
    assert (Hbound : 1 <= i + 1 <= n_pre) by lia.
    pose proof (H8 (i + 1) Hbound) as Hbounds.
    destruct Hbounds as [Hi_bounds [Htri_bounds _]].
    exact (proj1 Htri_bounds).
Qed.

Lemma proof_of_p106_f_safety_wit_7 : p106_f_safety_wit_7.
Proof.
  pre_process.
  assert (Hfact_succ : factorial (i + 1) = factorial i * (i + 1)).
  {
    unfold factorial.
    rewrite Z2Nat.inj_add by lia.
    change (Z.to_nat 1) with 1%nat.
    rewrite Nat.add_1_r.
    simpl.
    replace (i + 1 - 1) with i by lia.
    destruct (Z.leb (i + 1) 1) eqn:Heq.
    - apply Z.leb_le in Heq. assert (i = 0) by lia. subst i. simpl. reflexivity.
    - rewrite Z.mul_comm. reflexivity.
  }
  split_pures.
  - dump_pre_spatial.
    rewrite H6.
    rewrite <- Hfact_succ.
    assert (Hbound : 1 <= i + 1 <= n_pre) by lia.
    pose proof (H8 (i + 1) Hbound) as Hbounds.
    destruct Hbounds as [_ [_ Hfact_bounds]].
    exact (proj2 Hfact_bounds).
  - dump_pre_spatial.
    rewrite H6.
    rewrite <- Hfact_succ.
    assert (Hbound : 1 <= i + 1 <= n_pre) by lia.
    pose proof (H8 (i + 1) Hbound) as Hbounds.
    destruct Hbounds as [Hi_bounds [_ Hfact_bounds]].
    exact (proj1 Hfact_bounds).
Qed.

Lemma proof_of_p106_f_entail_wit_1 : p106_f_entail_wit_1.
Proof.
  pre_process.
  subst n0.
  Exists retval_2.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 n_pre).
  change (sublist 0 0 (f_seq n_pre)) with (@nil Z).
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. simpl. lia.
    + dump_pre_spatial. simpl. lia.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. simpl. reflexivity.
    + dump_pre_spatial. simpl. reflexivity.
    + dump_pre_spatial. simpl. reflexivity.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. lia.
Qed.

Lemma proof_of_p106_f_entail_wit_2_1 : p106_f_entail_wit_2_1.
Proof.
  pre_process.
  assert (Htri_succ : triangular (i + 1) = triangular i + (i + 1)).
  {
    unfold triangular.
    rewrite Z2Nat.inj_add by lia.
    change (Z.to_nat 1) with 1%nat.
    rewrite Nat.add_1_r.
    simpl.
    replace (i + 1 - 1) with i by lia.
    destruct (Z.leb (i + 1) 0) eqn:Heq.
    - apply Z.leb_le in Heq. lia.
    - reflexivity.
  }
  assert (Hfact_succ : factorial (i + 1) = factorial i * (i + 1)).
  {
    unfold factorial.
    rewrite Z2Nat.inj_add by lia.
    change (Z.to_nat 1) with 1%nat.
    rewrite Nat.add_1_r.
    simpl.
    replace (i + 1 - 1) with i by lia.
    destruct (Z.leb (i + 1) 1) eqn:Heq.
    - apply Z.leb_le in Heq. assert (i = 0) by lia. subst i. simpl. reflexivity.
    - rewrite Z.mul_comm. reflexivity.
  }
  Exists data.
  assert (Hlen : Zlength (f_seq n_pre) = n_pre).
  {
    unfold f_seq.
    rewrite Zlength_correct.
    rewrite length_map.
    rewrite Zseq_length.
    lia.
  }
  replace (sublist 0 (i + 1) (f_seq n_pre))
    with (sublist 0 i (f_seq n_pre) ++ (p * (i + 1)) :: nil).
  2: {
    rewrite (sublist_split 0 (i + 1) i (f_seq n_pre)); [ | lia | rewrite Hlen; lia ].
    rewrite (sublist_single 0 i (f_seq n_pre)); [ | rewrite Hlen; lia ].
    assert (Hnth : Znth i (f_seq n_pre) 0 = p * (i + 1)).
    {
      unfold Znth, f_seq, f_elem.
      rewrite map_nth_len with (n := Z.to_nat i) (dx := 0) (dy := 0).
      2: {
        rewrite Zseq_length.
        apply Z2Nat.inj_lt; lia.
      }
      rewrite Zseq_nth by (apply Z2Nat.inj_lt; lia).
      rewrite Z2Nat.id by lia.
      rewrite Zeven_mod.
      replace (0 + i + 1) with (i + 1) by lia.
      destruct (Z.eqb_spec ((i + 1) mod 2) 0) as [Hpar | Hpar].
      + rewrite Hpar.
        simpl.
        rewrite H7.
        rewrite Hfact_succ.
        reflexivity.
      + exfalso.
        rewrite Z.rem_mod_nonneg in H; try lia.
    }
    rewrite Hnth.
    reflexivity.
  }
  split_pure_spatial.
  - dump_pre_spatial. cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite H5.
      rewrite <- Htri_succ.
      reflexivity.
    + dump_pre_spatial.
      rewrite H6.
      rewrite <- Hfact_succ.
      reflexivity.
Qed.

Lemma proof_of_p106_f_entail_wit_2_2 : p106_f_entail_wit_2_2.
Proof.
  pre_process.
  assert (Htri_succ : triangular (i + 1) = triangular i + (i + 1)).
  {
    unfold triangular.
    rewrite Z2Nat.inj_add by lia.
    change (Z.to_nat 1) with 1%nat.
    rewrite Nat.add_1_r.
    simpl.
    replace (i + 1 - 1) with i by lia.
    destruct (Z.leb (i + 1) 0) eqn:Heq.
    - apply Z.leb_le in Heq. lia.
    - reflexivity.
  }
  assert (Hfact_succ : factorial (i + 1) = factorial i * (i + 1)).
  {
    unfold factorial.
    rewrite Z2Nat.inj_add by lia.
    change (Z.to_nat 1) with 1%nat.
    rewrite Nat.add_1_r.
    simpl.
    replace (i + 1 - 1) with i by lia.
    destruct (Z.leb (i + 1) 1) eqn:Heq.
    - apply Z.leb_le in Heq. assert (i = 0) by lia. subst i. simpl. reflexivity.
    - rewrite Z.mul_comm. reflexivity.
  }
  Exists data.
  assert (Hlen : Zlength (f_seq n_pre) = n_pre).
  {
    unfold f_seq.
    rewrite Zlength_correct.
    rewrite length_map.
    rewrite Zseq_length.
    lia.
  }
  replace (sublist 0 (i + 1) (f_seq n_pre))
    with (sublist 0 i (f_seq n_pre) ++ (s + (i + 1)) :: nil).
  2: {
    rewrite (sublist_split 0 (i + 1) i (f_seq n_pre)); [ | lia | rewrite Hlen; lia ].
    rewrite (sublist_single 0 i (f_seq n_pre)); [ | rewrite Hlen; lia ].
    assert (Hnth : Znth i (f_seq n_pre) 0 = s + (i + 1)).
    {
      unfold Znth, f_seq, f_elem.
      rewrite map_nth_len with (n := Z.to_nat i) (dx := 0) (dy := 0).
      2: {
        rewrite Zseq_length.
        apply Z2Nat.inj_lt; lia.
      }
      rewrite Zseq_nth by (apply Z2Nat.inj_lt; lia).
      rewrite Z2Nat.id by lia.
      rewrite Zeven_mod.
      replace (0 + i + 1) with (i + 1) by lia.
      destruct (Z.eqb_spec ((i + 1) mod 2) 0) as [Hpar | Hpar].
      + exfalso.
        rewrite Z.rem_mod_nonneg in Hpar; try lia.
      + rewrite Hpar.
        simpl.
        rewrite H6.
        rewrite Htri_succ.
        reflexivity.
    }
    rewrite Hnth.
    reflexivity.
  }
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite H5.
      rewrite <- Htri_succ.
      reflexivity.
    + dump_pre_spatial.
      rewrite H6.
      rewrite <- Hfact_succ.
      reflexivity.
Qed.

Lemma proof_of_p106_f_return_wit_1 : p106_f_return_wit_1.
Proof.
  pre_process.
  Exists (f_seq n_pre).
  Exists n_pre.
  Exists data_2.
  assert (Hi : i = n_pre) by lia.
  subst i.
  assert (HlenZ : Zlength (f_seq n_pre) = n_pre).
  {
    unfold f_seq.
    rewrite Zlength_correct.
    rewrite map_length.
    rewrite Zseq_length.
    rewrite Z2Nat.id by lia.
    lia.
  }
  rewrite (sublist_self (f_seq n_pre) n_pre) by exact (eq_sym HlenZ).
  rewrite IntArray.undef_seg_empty.
  sep_apply (IntArray.seg_to_full data_2 0 n_pre (f_seq n_pre)).
  replace (data_2 + 0 * sizeof ( INT )) with data_2 by lia.
  replace (n_pre - 0) with n_pre by lia.
  split_pure_spatial.
  - cancel (IntArray.full data_2 n_pre (f_seq n_pre)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      unfold problem_106_spec. split; [lia | reflexivity].
Qed.
