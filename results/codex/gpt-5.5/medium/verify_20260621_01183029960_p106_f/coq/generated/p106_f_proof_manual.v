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
From SimpleC.EE.CAV.verify_20260621_01183029960_p106_f Require Import p106_f_goal.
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
  unfold p106_f_safety_wit_4.
  pre_process.
  assert (Htri_rec: triangular (i + 1) = triangular i + (i + 1)).
  {
    unfold triangular.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl.
    destruct (Z.leb (i + 1) 0) eqn:Hleb.
    - apply Z.leb_le in Hleb; lia.
    - replace (i + 1 - 1) with i by lia.
      reflexivity.
  }
  specialize (H6 (i + 1)) as [_ [Htri_range _]]; [lia |].
  subst s.
  entailer!.
Qed.

Lemma proof_of_p106_f_safety_wit_7 : p106_f_safety_wit_7.
Proof.
  unfold p106_f_safety_wit_7.
  pre_process.
  assert (Hfact_rec: factorial (i + 1) = factorial i * (i + 1)).
  {
    destruct (Z.eq_dec i 0) as [Hi | Hi].
    - subst.
      unfold factorial.
      simpl.
      lia.
    - unfold factorial.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      simpl.
      destruct (Z.leb (i + 1) 1) eqn:Hleb.
      + apply Z.leb_le in Hleb; lia.
      + replace (i + 1 - 1) with i by lia.
        ring.
  }
  specialize (H6 (i + 1)) as [_ [_ Hfact_range]]; [lia |].
  subst p.
  entailer!.
Qed.

Lemma proof_of_p106_f_entail_wit_1 : p106_f_entail_wit_1.
Proof.
  unfold p106_f_entail_wit_1.
  pre_process.
  subst.
  rewrite (IntArray.seg_empty retval_2 0).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 n0).
  entailer!.
Qed.

Lemma proof_of_p106_f_entail_wit_2_1 : p106_f_entail_wit_2_1.
Proof.
  unfold p106_f_entail_wit_2_1.
  pre_process.
  subst.
  assert (Htri_rec: triangular i + (i + 1) = triangular (i + 1)).
  {
    unfold triangular.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl.
    destruct (Z.leb (i + 1) 0) eqn:Hleb.
    - apply Z.leb_le in Hleb; lia.
    - replace (i + 1 - 1) with i by lia.
      reflexivity.
  }
  assert (Hfact_rec: factorial i * (i + 1) = factorial (i + 1)).
  {
    destruct (Z.eq_dec i 0) as [Hi | Hi].
    - subst.
      unfold factorial.
      simpl.
      lia.
    - unfold factorial.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      simpl.
      destruct (Z.leb (i + 1) 1) eqn:Hleb.
      + apply Z.leb_le in Hleb; lia.
      + replace (i + 1 - 1) with i by lia.
        ring.
  }
  assert (Hfseq_len: Zlength (f_seq n0) = n0).
  {
    rewrite Zlength_correct.
    unfold f_seq.
    rewrite length_map, Zseq_length.
    rewrite Z2Nat.id by lia.
    reflexivity.
  }
  assert (Hfseq_i: Znth i (f_seq n0) 0 = factorial (i + 1)).
  {
    unfold f_seq, Znth.
    rewrite (map_nth_len Z Z (fun j : Z => f_elem (j + 1))
              (Zseq 0 (Z.to_nat n0)) (Z.to_nat i) 0 0)
      by (rewrite Zseq_length; lia).
    rewrite Zseq_nth by lia.
    replace (0 + Z.of_nat (Z.to_nat i) + 1) with (i + 1) by lia.
    unfold f_elem.
    assert (Hmod: (i + 1) mod 2 = 0).
    {
      rewrite <- Z.rem_mod_nonneg by lia.
      exact H.
    }
    rewrite Zeven_mod, Hmod.
    reflexivity.
  }
  replace (sublist 0 i (f_seq n0) ++ factorial i * (i + 1) :: nil)
    with (sublist 0 (i + 1) (f_seq n0)).
  2:{
    rewrite Hfact_rec.
    rewrite (sublist_split 0 (i + 1) i (f_seq n0)) by lia.
    f_equal.
    rewrite (@sublist_single Z 0 i (f_seq n0)) by lia.
    f_equal.
    exact Hfseq_i.
  }
  entailer!.
Qed.

Lemma proof_of_p106_f_entail_wit_2_2 : p106_f_entail_wit_2_2.
Proof.
  unfold p106_f_entail_wit_2_2.
  pre_process.
  subst.
  assert (Htri_rec: triangular i + (i + 1) = triangular (i + 1)).
  {
    unfold triangular.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl.
    destruct (Z.leb (i + 1) 0) eqn:Hleb.
    - apply Z.leb_le in Hleb; lia.
    - replace (i + 1 - 1) with i by lia.
      reflexivity.
  }
  assert (Hfact_rec: factorial i * (i + 1) = factorial (i + 1)).
  {
    destruct (Z.eq_dec i 0) as [Hi | Hi].
    - subst.
      unfold factorial.
      simpl.
      lia.
    - unfold factorial.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      simpl.
      destruct (Z.leb (i + 1) 1) eqn:Hleb.
      + apply Z.leb_le in Hleb; lia.
      + replace (i + 1 - 1) with i by lia.
        ring.
  }
  assert (Hfseq_len: Zlength (f_seq n0) = n0).
  {
    rewrite Zlength_correct.
    unfold f_seq.
    rewrite length_map, Zseq_length.
    rewrite Z2Nat.id by lia.
    reflexivity.
  }
  assert (Hfseq_i: Znth i (f_seq n0) 0 = triangular (i + 1)).
  {
    unfold f_seq, Znth.
    rewrite (map_nth_len Z Z (fun j : Z => f_elem (j + 1))
              (Zseq 0 (Z.to_nat n0)) (Z.to_nat i) 0 0)
      by (rewrite Zseq_length; lia).
    rewrite Zseq_nth by lia.
    replace (0 + Z.of_nat (Z.to_nat i) + 1) with (i + 1) by lia.
    unfold f_elem.
    assert (Hmod_ne: (i + 1) mod 2 <> 0).
    {
      intro Hmod.
      apply H.
      rewrite Z.rem_mod_nonneg by lia.
      exact Hmod.
    }
    rewrite Zeven_mod.
    destruct (Zeq_bool ((i + 1) mod 2) 0) eqn:Hz.
    - apply Zeq_bool_eq in Hz; contradiction.
    - reflexivity.
  }
  replace (sublist 0 i (f_seq n0) ++ (triangular i + (i + 1)) :: nil)
    with (sublist 0 (i + 1) (f_seq n0)).
  2:{
    rewrite Htri_rec.
    rewrite (sublist_split 0 (i + 1) i (f_seq n0)) by lia.
    f_equal.
    rewrite (@sublist_single Z 0 i (f_seq n0)) by lia.
    f_equal.
    exact Hfseq_i.
  }
  entailer!.
Qed.

Lemma proof_of_p106_f_return_wit_1 : p106_f_return_wit_1.
Proof.
  unfold p106_f_return_wit_1.
  pre_process.
  subst.
  assert (Hi_eq: i = n0) by lia.
  subst i.
  assert (Hfseq_len: Zlength (f_seq n0) = n0).
  {
    rewrite Zlength_correct.
    unfold f_seq.
    rewrite length_map, Zseq_length.
    rewrite Z2Nat.id by lia.
    reflexivity.
  }
  rewrite IntArray.undef_seg_empty.
  replace (sublist 0 n0 (f_seq n0)) with (f_seq n0) by
    (symmetry; apply sublist_self; symmetry; exact Hfseq_len).
  sep_apply_l_atomic (IntArray.seg_to_full data_2 0 n0 (f_seq n0)).
  replace (data_2 + 0 * sizeof(INT)) with data_2 by lia.
  replace (n0 - 0) with n0 by lia.
  Exists (f_seq n0) n0 data_2.
  entailer!.
  unfold problem_106_spec.
  split; [unfold problem_106_pre in H5; lia | reflexivity].
Qed.
