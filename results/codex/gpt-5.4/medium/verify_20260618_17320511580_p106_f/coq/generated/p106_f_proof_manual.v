Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import p106_f.
From SimpleC.EE.CAV.verify_20260618_17320511580_p106_f Require Import p106_f_goal.
Require Import Logic.LogicGenerator.demo932.Interface.

Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p106_f_safety_wit_4 : p106_f_safety_wit_4.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    rewrite H8.
    assert (Hstep : triangular i + (i + 1) = triangular (i + 1)).
    {
      unfold triangular.
      assert (Hnat : Z.to_nat (i + 1) = S (Z.to_nat i)).
      { rewrite Z2Nat.inj_add by lia. simpl. lia. }
      rewrite Hnat.
      simpl.
      replace (Z.leb (i + 1) 0) with false by (symmetry; apply Z.leb_gt; lia).
      replace (i + 1 - 1) with i by lia.
      reflexivity.
    }
    rewrite Hstep.
    specialize (H5 (i + 1)).
    assert (H12 : 1 <= i + 1 <= n0) by lia.
    specialize (H5 H12).
    destruct H5 as [_ [Htri _]].
    lia.
  - dump_pre_spatial.
    rewrite H8.
    assert (Hstep : triangular i + (i + 1) = triangular (i + 1)).
    {
      unfold triangular.
      assert (Hnat : Z.to_nat (i + 1) = S (Z.to_nat i)).
      { rewrite Z2Nat.inj_add by lia. simpl. lia. }
      rewrite Hnat.
      simpl.
      replace (Z.leb (i + 1) 0) with false by (symmetry; apply Z.leb_gt; lia).
      replace (i + 1 - 1) with i by lia.
      reflexivity.
    }
    rewrite Hstep.
    specialize (H5 (i + 1)).
    assert (H12 : 1 <= i + 1 <= n0) by lia.
    specialize (H5 H12).
    destruct H5 as [_ [Htri _]].
    lia.
Qed.

Lemma proof_of_p106_f_safety_wit_7 : p106_f_safety_wit_7.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    rewrite H9.
    assert (Hstep : factorial i * (i + 1) = factorial (i + 1)).
    {
      destruct (Z.eq_dec i 0) as [-> | Hi0].
      - vm_compute. reflexivity.
      - unfold factorial at 1 2.
        assert (Hnat : Z.to_nat (i + 1) = S (Z.to_nat i)).
        { rewrite Z2Nat.inj_add by lia. simpl. lia. }
        rewrite Hnat.
        simpl.
        replace (Z.leb (i + 1) 1) with false by (symmetry; apply Z.leb_gt; lia).
        replace (i + 1 - 1) with i by lia.
        rewrite Z.mul_comm.
        reflexivity.
    }
    rewrite Hstep.
    specialize (H5 (i + 1)).
    assert (H12 : 1 <= i + 1 <= n0) by lia.
    specialize (H5 H12).
    destruct H5 as [_ [_ Hfac]].
    lia.
  - dump_pre_spatial.
    rewrite H9.
    assert (Hstep : factorial i * (i + 1) = factorial (i + 1)).
    {
      destruct (Z.eq_dec i 0) as [-> | Hi0].
      - vm_compute. reflexivity.
      - unfold factorial at 1 2.
        assert (Hnat : Z.to_nat (i + 1) = S (Z.to_nat i)).
        { rewrite Z2Nat.inj_add by lia. simpl. lia. }
        rewrite Hnat.
        simpl.
        replace (Z.leb (i + 1) 1) with false by (symmetry; apply Z.leb_gt; lia).
        replace (i + 1 - 1) with i by lia.
        rewrite Z.mul_comm.
        reflexivity.
    }
    rewrite Hstep.
    specialize (H5 (i + 1)).
    assert (H12 : 1 <= i + 1 <= n0) by lia.
    specialize (H5 H12).
    destruct H5 as [_ [_ Hfac]].
    lia.
Qed.

Lemma proof_of_p106_f_entail_wit_1 : p106_f_entail_wit_1.
Proof.
  pre_process.
  Exists nil.
  entailer!.
  sep_apply IntArray.undef_full_to_undef_seg.
  rewrite H1.
  rewrite IntArray.seg_empty.
  entailer!.
Qed.

Lemma proof_of_p106_f_entail_wit_2 : p106_f_entail_wit_2.
Proof.
  pre_process.
  Exists prefix_3.
  entailer!.
  assert (Heven : Z.even (i + 1) = true).
  {
    apply Z.even_spec.
    pose proof (proj1 (Z.rem_divide (i + 1) 2 ltac:(lia)) H) as Hdiv.
    destruct Hdiv as [k Hk].
    exists k.
    lia.
  }
  unfold f_seq, Znth.
  replace
    (nth (Z.to_nat i) (map (fun j => f_elem (j + 1)) (Zseq 0 (Z.to_nat n0))) 0)
    with
    (nth (Z.to_nat i) (map (fun j => f_elem (j + 1)) (Zseq 0 (Z.to_nat n0)))
       (f_elem 1)).
  2: { apply nth_indep. rewrite length_map, Zseq_length. lia. }
  pose proof
    (map_nth (fun j => f_elem (j + 1)) (Zseq 0 (Z.to_nat n0)) 0%Z (Z.to_nat i))
    as Hmap.
  simpl in Hmap.
  rewrite Hmap.
  rewrite Zseq_nth by lia.
  replace (0 + Z.of_nat (Z.to_nat i) + 1) with (i + 1) by lia.
  unfold f_elem.
  rewrite Heven.
  reflexivity.
Qed.

Lemma proof_of_p106_f_entail_wit_3 : p106_f_entail_wit_3.
Proof.
  pre_process.
  Exists p_addr_v_2, s_addr_v_2, prefix_2.
  split_pure_spatial.
  - sep_apply_l_atomic (IntArray.undef_seg_split_to_undef_missing_i data i i n0).
    + dump_pre_spatial. lia.
    + sep_apply_l_atomic (IntArray.undef_missing_i_to_undef_seg_head data i n0).
      * dump_pre_spatial. lia.
      * cancel (IntArray.undef_seg data (i + 1) n0).
        apply_sepcon_adjoint.
        elim_emp.
        replace (data + i * sizeof (INT)) with (data + i * sizeof (INT) + 0) by lia.
        cancel.
  - split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p106_f_entail_wit_4 : p106_f_entail_wit_4.
Proof.
  pre_process.
  Exists p_addr_v_2, s_addr_v_2, (prefix ++ p :: nil).
  split_pure_spatial.
  - sep_apply (IntArray.seg_single data i p).
    sep_apply (IntArray.seg_merge_to_seg data 0 i (i + 1) prefix (p :: nil)).
    2: { lia. }
    cancel (IntArray.seg data 0 (i + 1) (prefix ++ p :: nil)).
    cancel (IntArray.undef_seg data (i + 1) n0).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n0).
    cancel (((( &( "s" ) )) # Int  |-> s_addr_v_2)).
    cancel (((( &( "p" ) )) # Int  |-> p_addr_v_2)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + rewrite Zlength_app, Zlength_cons. simpl. lia.
    + intros k Hk.
      rewrite app_Znth1 by (rewrite Zlength_correct in H4; simpl; lia).
      apply H11. lia.
Qed.

Lemma proof_of_p106_f_entail_wit_5 : p106_f_entail_wit_5.
Proof.
  pre_process.
  Exists prefix_2.
  entailer!.
Qed.

Lemma proof_of_p106_f_entail_wit_6 : p106_f_entail_wit_6.
Proof.
  pre_process.
  Exists p_addr_v_2, s_addr_v_2, (prefix ++ s :: nil).
  split_pure_spatial.
  - sep_apply (IntArray.seg_single data i s).
    sep_apply (IntArray.seg_merge_to_seg data 0 i (i + 1) prefix (s :: nil)).
    2: { lia. }
    cancel (IntArray.seg data 0 (i + 1) (prefix ++ s :: nil)).
    cancel (IntArray.undef_seg data (i + 1) n0).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n0).
    cancel (((( &( "s" ) )) # Int  |-> s_addr_v_2)).
    cancel (((( &( "p" ) )) # Int  |-> p_addr_v_2)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + rewrite Zlength_app, Zlength_cons. simpl. lia.
    + intros k Hk.
      rewrite app_Znth1 by (rewrite Zlength_correct in H4; simpl; lia).
      apply H11. lia.
Qed.

Lemma proof_of_p106_f_entail_wit_7_1 : p106_f_entail_wit_7_1.
Proof.
  pre_process.
  Exists prefix1.
  entailer!.
Qed.

Lemma proof_of_p106_f_entail_wit_7_2 : p106_f_entail_wit_7_2.
Proof.
  pre_process.
  Exists prefix1.
  entailer!.
Qed.

Lemma proof_of_p106_f_return_wit_1 : p106_f_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = n0) by lia.
  subst i.
  Exists (f_seq n0), n0, data_2.
  split_pure_spatial.
  - rewrite IntArray.undef_seg_empty.
    sep_apply (IntArray.seg_to_full data_2 0 n0 prefix).
    replace (data_2 + 0 * sizeof (INT)) with data_2 by lia.
    replace (n0 - 0) with n0 by lia.
    rewrite (proj1 (list_eq_ext prefix (f_seq n0) 0)).
    + cancel (IntArray.full data_2 n0 (f_seq n0)).
      cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> data_2).
      cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> n0).
    + split.
      * rewrite H10. reflexivity.
      * intros j Hj. apply H11. lia.
  - split_pures; dump_pre_spatial; firstorder lia.
Qed.
