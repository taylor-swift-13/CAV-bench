Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Lia.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.proof_20260623_2144062851_p044_change_base Require Import p044_change_base_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p044_change_base.
Local Open Scope sac.

Lemma proof_of_p044_change_base_safety_wit_19 : p044_change_base_safety_wit_19.
Proof.
  pre_process.
  entailer!.
  assert (
      Hdigits_bound :
        forall n b,
          0 < n ->
          2 <= b < 10 ->
          Zlength (base_digits n b) <= n
    ).
  {
    intros n b Hn Hb.
    pattern n, b.
    apply (base_digits_ind
      (fun n0 b0 ds =>
         0 < n0 ->
         2 <= b0 < 10 ->
         Zlength ds <= n0)).
    - intros. lia.
    - intros. lia.
    - intros n0 b0 Hb_gt1 Hn_gt0 Hlt Hn0 Hb0.
      apply Z.leb_gt in Hb_gt1.
      apply Z.leb_gt in Hn_gt0.
      apply Z.ltb_lt in Hlt.
      simpl.
      change (Zlength (48 + n0 :: nil)) with 1.
      assert (Hone : 1 <= n0) by lia.
      exact Hone.
    - intros n0 b0 Hb_gt1 Hn_gt0 Hn_ge_b IH Hn0 Hb0.
      apply Z.leb_gt in Hb_gt1.
      apply Z.leb_gt in Hn_gt0.
      apply Z.ltb_ge in Hn_ge_b.
      simpl.
      rewrite Zlength_app.
      simpl.
      change (Zlength (48 + (n0 mod b0) :: nil)) with 1.
      assert (Hdiv_pos : 0 < n0 / b0).
      {
        assert (0 <= n0 / b0) by (apply Z.div_pos; lia).
        destruct (Z.eq_dec (n0 / b0) 0) as [Heq | Hneq].
        - apply Z.div_small_iff in Heq; [lia | lia].
        - lia.
      }
      specialize (IH Hdiv_pos Hb0).
      assert (Hdiv_lt : n0 / b0 < n0) by (apply Z.div_lt; lia).
      lia.
    - exact Hn.
    - exact Hb.
  }
  pose proof (Hdigits_bound x_pre base_pre H0 (conj H2 H3)) as Hbound.
  rewrite <- H5 in Hbound.
  lia.
Qed.

Lemma proof_of_p044_change_base_safety_wit_23 : p044_change_base_safety_wit_23.
Proof.
  pre_process.
  entailer!.
  pose proof (Z.mod_pos_bound x base_pre) as Hmod.
  lia.
Qed.

Lemma proof_of_p044_change_base_entail_wit_1 : p044_change_base_entail_wit_1.
Proof.
  pre_process.
  entailer!.
  unfold base_count_state, base_digits_pos.
  rewrite Z.leb_gt by lia.
  lia.
Qed.

Lemma proof_of_p044_change_base_entail_wit_2 : p044_change_base_entail_wit_2.
Proof.
  pre_process.
  entailer!.
  - assert (
        Hstep :
          forall n b,
            0 < n ->
            2 <= b < 10 ->
            Zlength (base_digits_pos n b) =
            1 + Zlength (base_digits_pos (n / b) b)
      ).
    {
      intros n b Hn Hb.
      unfold base_digits_pos.
      rewrite Z.leb_gt by lia.
      rewrite base_digits_equation.
      rewrite Z.leb_gt by lia.
      rewrite Z.leb_gt by lia.
      destruct (Z.ltb_spec n b).
      + simpl.
        assert (n / b = 0) by (apply Z.div_small; lia).
        rewrite H.
        unfold base_digits_pos.
        rewrite Z.leb_refl.
        simpl.
        lia.
      + assert (Hdiv_nonneg : 0 <= n / b) by (apply Z.div_pos; lia).
        assert (Hdiv_pos : 0 < n / b).
        {
          destruct (Z.eq_dec (n / b) 0) as [Heq | Hneq].
          - apply Z.div_small_iff in Heq; [lia | lia].
          - lia.
        }
        unfold base_digits_pos at 2.
        rewrite Z.leb_gt by lia.
        rewrite Zlength_app.
        simpl.
        lia.
    }
    unfold base_count_state in H10 |- *.
    destruct H10 as [Ht [Hd Hlen]].
    split.
    + apply Z.div_pos; lia.
    + split.
      * lia.
      * rewrite (Hstep t base_pre) in Hlen by lia.
        lia.
  - lia.
  - apply Z.div_pos; lia.
Qed.

Lemma proof_of_p044_change_base_entail_wit_3 : p044_change_base_entail_wit_3.
Proof.
  pre_process.
  sep_apply_l_atomic (CharArray.undef_full_to_undef_seg retval (digits + 1)).
  rewrite (CharArray.full_empty retval 0).
  split_pure_spatial.
  - cancel (CharArray.undef_seg retval 0 (digits + 1)).
  - split_pures.
    + lia.
    + lia.
    + exact H0.
    + exact H1.
    + exact H2.
    + exact H3.
    + exact H4.
    + exact H5.
    + exact H6.
    + exact H7.
    + exact H8.
    + exact H9.
Qed.

Lemma proof_of_p044_change_base_entail_wit_4 : p044_change_base_entail_wit_4.
Proof.
  pre_process.
  rewrite repeat_Z_tail by lia.
  split_pure_spatial.
  - cancel (CharArray.full out (i + 1) (repeat_Z 0 i ++ 0 :: nil)).
    cancel (CharArray.undef_seg out (i + 1) (total + 1)).
  - split_pures; lia.
Qed.

Lemma proof_of_p044_change_base_entail_wit_5 : p044_change_base_entail_wit_5.
Proof.
  pre_process.
  assert (Hi : i = total + 1) by lia.
  subst i.
  Exists (repeat_Z 0 total).
  rewrite (CharArray.undef_seg_empty out (total + 1)).
  rewrite repeat_Z_tail.
  split_pure_spatial.
  - cancel (CharArray.full out (total + 1) (repeat_Z 0 total ++ 0 :: nil)).
  - split_pures.
    + exact H0.
    + exact H1.
    + exact H2.
    + exact H3.
    + exact H4.
    + reflexivity.
    + exact H5.
    + exact H6.
    + unfold repeat_Z.
      rewrite Zlength_correct.
      rewrite repeat_length.
      rewrite Z2Nat.id by (rewrite H5; apply Zlength_nonneg).
      reflexivity.
    + unfold base_fill_full_state, base_fill_state, base_digits_pos.
      exists nil.
      split.
      * split.
        { lia. }
        split.
        { rewrite Z.leb_gt by lia. exact H6. }
        { rewrite Z.leb_gt by lia. rewrite app_nil_r. reflexivity. }
      * rewrite app_nil_r. reflexivity.
  - rewrite H5.
    apply Zlength_nonneg.
Qed.

Lemma proof_of_p044_change_base_entail_wit_6 : p044_change_base_entail_wit_6.
Proof.
  pre_process.
  Exists out_l_2.
  split_pure_spatial.
  - cancel (CharArray.full out (total + 1) (out_l_2 ++ 0 :: nil)).
  - split_pures; lia.
Qed.

Lemma proof_of_p044_change_base_entail_wit_7 : p044_change_base_entail_wit_7.
Proof.
  pre_process.
  Exists out_l_2.
  split_pure_spatial.
  - cancel (CharArray.full out (total + 1) (out_l_2 ++ 0 :: nil)).
  - split_pures; lia.
Qed.

Lemma proof_of_p044_change_base_entail_wit_8 : p044_change_base_entail_wit_8.
Proof. Admitted. 

Lemma proof_of_p044_change_base_return_wit_1 : p044_change_base_return_wit_1.
Proof. Admitted. 

Lemma proof_of_p044_change_base_return_wit_2 : p044_change_base_return_wit_2.
Proof.
  pre_process.
  Exists (48 :: nil).
  Exists 1.
  rewrite (CharArray.undef_seg_empty retval 2).
  sep_apply_l_atomic (CharArray.seg_single retval 1 0).
  sep_apply_l_atomic (CharArray.seg_to_full retval 1 2 (0 :: nil)).
  sep_apply_l_atomic (CharArray.seg_single retval 0 48).
  sep_apply_l_atomic (CharArray.seg_to_full retval 0 1 (48 :: nil)).
  sep_apply_l_atomic (CharArray.full_merge_to_full retval 1 2 (48 :: nil) (0 :: nil)).
  - lia.
  - split_pure_spatial.
    + cancel (CharArray.full retval 2 (48 :: 0 :: nil)).
    + split_pures.
      * intros k Hk.
        assert (k = 0) by lia.
        subst k.
        simpl.
        lia.
      * lia.
      * lia.
      * simpl.
        reflexivity.
      * subst x_pre.
        unfold problem_44_spec.
        split.
        { constructor; [lia | constructor]. }
        { simpl. lia. }
Qed.
