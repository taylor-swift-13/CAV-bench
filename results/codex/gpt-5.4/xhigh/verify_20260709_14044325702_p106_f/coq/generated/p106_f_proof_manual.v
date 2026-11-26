Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.ZArith.Zquot.
Require Import Coq.Arith.PeanoNat.
Require Import Coq.micromega.Lia.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260709_14044325702_p106_f Require Import p106_f_goal.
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
  split_pures.
  all: dump_pre_spatial.
  - assert (Hrange : 1 <= i + 1 <= n0) by lia.
    unfold f_seq_int_range in H5.
    specialize (H5 (i + 1) Hrange).
    destruct H5 as [_ [Htri _]].
    assert (Hstep : triangular (i + 1) = triangular i + (i + 1)).
    {
      unfold triangular.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)).
      2: {
        rewrite Z2Nat.inj_add by lia.
        simpl.
        rewrite Nat.add_1_r.
        reflexivity.
      }
      simpl.
      destruct (Z.leb (i + 1) 0) eqn:Hleb.
      - apply Z.leb_le in Hleb. lia.
      - replace (i + 1 - 1) with i by lia.
        reflexivity.
    }
    rewrite H8.
    rewrite <- Hstep.
    lia.
  - assert (Hrange : 1 <= i + 1 <= n0) by lia.
    unfold f_seq_int_range in H5.
    specialize (H5 (i + 1) Hrange).
    destruct H5 as [_ [Htri _]].
    assert (Hstep : triangular (i + 1) = triangular i + (i + 1)).
    {
      unfold triangular.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)).
      2: {
        rewrite Z2Nat.inj_add by lia.
        simpl.
        rewrite Nat.add_1_r.
        reflexivity.
      }
      simpl.
      destruct (Z.leb (i + 1) 0) eqn:Hleb.
      - apply Z.leb_le in Hleb. lia.
      - replace (i + 1 - 1) with i by lia.
        reflexivity.
    }
    rewrite H8.
    rewrite <- Hstep.
    lia.
Qed.

Lemma proof_of_p106_f_safety_wit_7 : p106_f_safety_wit_7.
Proof.
  pre_process.
  split_pures.
  all: dump_pre_spatial.
  - assert (Hrange : 1 <= i + 1 <= n0) by lia.
    unfold f_seq_int_range in H5.
    specialize (H5 (i + 1) Hrange).
    destruct H5 as [_ [_ Hfac]].
    assert (Hstep : factorial (i + 1) = (i + 1) * factorial i).
    {
      unfold factorial.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)).
      2: {
        rewrite Z2Nat.inj_add by lia.
        simpl.
        rewrite Nat.add_1_r.
        reflexivity.
      }
      simpl.
      destruct (Z.leb (i + 1) 1) eqn:Hleb.
      - apply Z.leb_le in Hleb.
        assert (i = 0) by lia.
        subst i.
        simpl.
        lia.
      - replace (i + 1 - 1) with i by lia.
        reflexivity.
    }
    rewrite H9.
    rewrite Z.mul_comm.
    rewrite <- Hstep.
    nia.
  - assert (Hrange : 1 <= i + 1 <= n0) by lia.
    unfold f_seq_int_range in H5.
    specialize (H5 (i + 1) Hrange).
    destruct H5 as [_ [_ Hfac]].
    assert (Hstep : factorial (i + 1) = (i + 1) * factorial i).
    {
      unfold factorial.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)).
      2: {
        rewrite Z2Nat.inj_add by lia.
        simpl.
        rewrite Nat.add_1_r.
        reflexivity.
      }
      simpl.
      destruct (Z.leb (i + 1) 1) eqn:Hleb.
      - apply Z.leb_le in Hleb.
        assert (i = 0) by lia.
        subst i.
        simpl.
        lia.
      - replace (i + 1 - 1) with i by lia.
        reflexivity.
    }
    rewrite H9.
    rewrite Z.mul_comm.
    rewrite <- Hstep.
    nia.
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
    cancel.
  - split_pures; try (dump_pre_spatial; auto; try lia).
    all: try (dump_pre_spatial; unfold triangular, factorial; simpl; lia).
Qed.

Lemma proof_of_p106_f_entail_wit_2_1 : p106_f_entail_wit_2_1.
Proof.
  pre_process.
  assert (Hrange : 1 <= i + 1 <= n0) by lia.
  assert (Hsnext : s + (i + 1) = triangular (i + 1)).
  {
    rewrite H9.
    unfold triangular.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)).
    2: {
      rewrite Z2Nat.inj_add by lia.
      simpl.
      rewrite Nat.add_1_r.
      reflexivity.
    }
    simpl.
    destruct (Z.leb (i + 1) 0) eqn:Hleb.
    - apply Z.leb_le in Hleb. lia.
    - replace (i + 1 - 1) with i by lia.
      reflexivity.
  }
  assert (Hfac_step : factorial (i + 1) = (i + 1) * factorial i).
  {
    unfold factorial.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)).
    2: {
      rewrite Z2Nat.inj_add by lia.
      simpl.
      rewrite Nat.add_1_r.
      reflexivity.
    }
    simpl.
    destruct (Z.leb (i + 1) 1) eqn:Hleb.
    - apply Z.leb_le in Hleb.
      assert (i = 0) by lia.
      subst i.
      simpl.
      lia.
    - replace (i + 1 - 1) with i by lia.
      reflexivity.
  }
  assert (Hpnext : p * (i + 1) = factorial (i + 1)).
  {
    rewrite H10.
    rewrite Hfac_step.
    nia.
  }
  assert (Hlen_fseq : Zlength (f_seq n0) = n0).
  {
    unfold f_seq.
    rewrite Zlength_correct.
    rewrite length_map.
    rewrite Zseq_length.
    rewrite Z2Nat.id by lia.
    reflexivity.
  }
  assert (Hnth : Znth i (f_seq n0) 0 = p * (i + 1)).
  {
    assert (Hnth0 : Znth i (f_seq n0) 0 = f_elem (i + 1)).
    {
      unfold Znth, f_seq.
      rewrite map_nth_len with (dy := 0%Z).
      - rewrite Zseq_nth by (apply Z2Nat.inj_lt; lia).
        rewrite Z2Nat.id by lia.
        reflexivity.
      - rewrite Zseq_length.
        apply Z2Nat.inj_lt; lia.
    }
    rewrite Hnth0.
    unfold f_elem.
    assert (Heven : Z.even (i + 1) = true).
    {
      rewrite Zeven_rem.
      apply Z.eqb_eq.
      exact H.
    }
    rewrite Heven.
    rewrite <- Hpnext.
    reflexivity.
  }
  replace (sublist 0 (i + 1) (f_seq n0))
    with (sublist 0 i (f_seq n0) ++ p * (i + 1) :: nil).
  2: {
    rewrite (sublist_split 0 (i + 1) i (f_seq n0)).
    2: { split; lia. }
    2: { split; [lia | rewrite Hlen_fseq; lia]. }
    rewrite (sublist_single 0 i (f_seq n0)).
    2: { split; [lia | rewrite Hlen_fseq; lia]. }
    rewrite Hnth.
    reflexivity.
  }
  split_pure_spatial.
  - cancel (IntArray.seg data 0 (i + 1) (sublist 0 i (f_seq n0) ++ p * (i + 1) :: nil)).
    cancel (IntArray.undef_seg data (i + 1) n0).
    cancel.
  - split_pures.
    all: try (dump_pre_spatial; auto; try lia).
Qed.

Lemma proof_of_p106_f_entail_wit_2_2 : p106_f_entail_wit_2_2.
Proof.
  pre_process.
  assert (Hrange : 1 <= i + 1 <= n0) by lia.
  assert (Hsnext : s + (i + 1) = triangular (i + 1)).
  {
    rewrite H9.
    unfold triangular.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)).
    2: {
      rewrite Z2Nat.inj_add by lia.
      simpl.
      rewrite Nat.add_1_r.
      reflexivity.
    }
    simpl.
    destruct (Z.leb (i + 1) 0) eqn:Hleb.
    - apply Z.leb_le in Hleb. lia.
    - replace (i + 1 - 1) with i by lia.
      reflexivity.
  }
  assert (Hfac_step : factorial (i + 1) = (i + 1) * factorial i).
  {
    unfold factorial.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)).
    2: {
      rewrite Z2Nat.inj_add by lia.
      simpl.
      rewrite Nat.add_1_r.
      reflexivity.
    }
    simpl.
    destruct (Z.leb (i + 1) 1) eqn:Hleb.
    - apply Z.leb_le in Hleb.
      assert (i = 0) by lia.
      subst i.
      simpl.
      lia.
    - replace (i + 1 - 1) with i by lia.
      reflexivity.
  }
  assert (Hpnext : p * (i + 1) = factorial (i + 1)).
  {
    rewrite H10.
    rewrite Hfac_step.
    nia.
  }
  assert (Hlen_fseq : Zlength (f_seq n0) = n0).
  {
    unfold f_seq.
    rewrite Zlength_correct.
    rewrite length_map.
    rewrite Zseq_length.
    rewrite Z2Nat.id by lia.
    reflexivity.
  }
  assert (Hnth : Znth i (f_seq n0) 0 = s + (i + 1)).
  {
    assert (Hnth0 : Znth i (f_seq n0) 0 = f_elem (i + 1)).
    {
      unfold Znth, f_seq.
      rewrite map_nth_len with (dy := 0%Z).
      - rewrite Zseq_nth by (apply Z2Nat.inj_lt; lia).
        rewrite Z2Nat.id by lia.
        reflexivity.
      - rewrite Zseq_length.
        apply Z2Nat.inj_lt; lia.
    }
    rewrite Hnth0.
    unfold f_elem.
    assert (Heven : Z.even (i + 1) = false).
    {
      rewrite Zeven_rem.
      apply Z.eqb_neq.
      exact H.
    }
    rewrite Heven.
    rewrite <- Hsnext.
    reflexivity.
  }
  replace (sublist 0 (i + 1) (f_seq n0))
    with (sublist 0 i (f_seq n0) ++ s + (i + 1) :: nil).
  2: {
    rewrite (sublist_split 0 (i + 1) i (f_seq n0)).
    2: { split; lia. }
    2: { split; [lia | rewrite Hlen_fseq; lia]. }
    rewrite (sublist_single 0 i (f_seq n0)).
    2: { split; [lia | rewrite Hlen_fseq; lia]. }
    rewrite Hnth.
    reflexivity.
  }
  split_pure_spatial.
  - cancel (IntArray.seg data 0 (i + 1) (sublist 0 i (f_seq n0) ++ s + (i + 1) :: nil)).
    cancel (IntArray.undef_seg data (i + 1) n0).
    cancel.
  - split_pures.
    all: try (dump_pre_spatial; auto; try lia).
Qed.

Lemma proof_of_p106_f_return_wit_1 : p106_f_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = n0) by lia.
  subst i.
  assert (Hlen_fseq : Zlength (f_seq n0) = n0).
  {
    unfold f_seq.
    rewrite Zlength_correct.
    rewrite length_map.
    rewrite Zseq_length.
    rewrite Z2Nat.id by lia.
    reflexivity.
  }
  assert (Hspec : problem_106_spec n0 (f_seq n0)).
  {
    unfold problem_106_spec.
    split; [exact H4 | reflexivity].
  }
  rewrite (sublist_self (f_seq n0) n0) by (symmetry; exact Hlen_fseq).
  rewrite IntArray.undef_seg_empty.
  Exists (f_seq n0).
  Exists n0.
  Exists data_2.
  split_pure_spatial.
  - sep_apply (IntArray.seg_to_full data_2 0 n0 (f_seq n0)).
    replace (data_2 + 0 * sizeof ( INT )) with data_2 by lia.
    rewrite Z.sub_0_r.
    cancel (IntArray.full data_2 n0 (f_seq n0)).
    cancel.
  - split_pures.
    all: try (dump_pre_spatial; auto; try lia).
Qed.
