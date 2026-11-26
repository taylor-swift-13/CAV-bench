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
From SimpleC.EE.CAV.proof_20260626_0204433732_p163_generate_integers Require Import p163_generate_integers_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p163_generate_integers.
Local Open Scope sac.

Lemma proof_of_p163_generate_integers_safety_wit_15 : p163_generate_integers_safety_wit_15.
Proof.
  unfold p163_generate_integers_safety_wit_15.
  intros.
  entailer!.
  - destruct H6 as [Ha Hb]. subst. lia.
  - destruct H6 as [Ha Hb]. subst. lia.
Qed.

Lemma proof_of_p163_generate_integers_entail_wit_1_1 : p163_generate_integers_entail_wit_1_1.
Proof.
  pre_process.
  Exists (@nil Z).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 10).
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - cancel (IntArray.undef_seg retval_2 0 10).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval_2).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
  - entailer!.
    + unfold generate_prefix, generate_prefix_list, digit_candidates.
      split; [lia |].
      simpl.
      destruct (andb (Z.leb a_pre 2) (Z.ltb 2 a_pre)) eqn:Ha2; simpl.
      * apply andb_true_iff in Ha2 as [Hle Hlt].
        apply Z.leb_le in Hle.
        apply Z.ltb_lt in Hlt.
        lia.
      * destruct (andb (Z.leb a_pre 4) (Z.ltb 4 a_pre)) eqn:Ha4; simpl.
        { apply andb_true_iff in Ha4 as [Hle Hlt].
          apply Z.leb_le in Hle.
          apply Z.ltb_lt in Hlt.
          lia. }
        destruct (andb (Z.leb a_pre 6) (Z.ltb 6 a_pre)) eqn:Ha6; simpl.
        { apply andb_true_iff in Ha6 as [Hle Hlt].
          apply Z.leb_le in Hle.
          apply Z.ltb_lt in Hlt.
          lia. }
        destruct (andb (Z.leb a_pre 8) (Z.ltb 8 a_pre)) eqn:Ha8; simpl.
        { apply andb_true_iff in Ha8 as [Hle Hlt].
          apply Z.leb_le in Hle.
          apply Z.ltb_lt in Hlt.
          lia. }
        reflexivity.
    + unfold generate_bounds.
      subst.
      split.
      * symmetry. apply Z.min_l. lia.
      * symmetry. apply Z.max_r. lia.
Qed.

Lemma proof_of_p163_generate_integers_entail_wit_1_2 : p163_generate_integers_entail_wit_1_2.
Proof.
  pre_process.
  Exists (@nil Z).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 10).
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - cancel (IntArray.undef_seg retval_2 0 10).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval_2).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
  - entailer!.
    + unfold generate_prefix, generate_prefix_list, digit_candidates.
      split; [lia |].
      simpl.
      destruct (andb (Z.leb b_pre 2) (Z.ltb 2 b_pre)) eqn:Hb2; simpl.
      * apply andb_true_iff in Hb2 as [Hle Hlt].
        apply Z.leb_le in Hle.
        apply Z.ltb_lt in Hlt.
        lia.
      * destruct (andb (Z.leb b_pre 4) (Z.ltb 4 b_pre)) eqn:Hb4; simpl.
        { apply andb_true_iff in Hb4 as [Hle Hlt].
          apply Z.leb_le in Hle.
          apply Z.ltb_lt in Hlt.
          lia. }
        destruct (andb (Z.leb b_pre 6) (Z.ltb 6 b_pre)) eqn:Hb6; simpl.
        { apply andb_true_iff in Hb6 as [Hle Hlt].
          apply Z.leb_le in Hle.
          apply Z.ltb_lt in Hlt.
          lia. }
        destruct (andb (Z.leb b_pre 8) (Z.ltb 8 b_pre)) eqn:Hb8; simpl.
        { apply andb_true_iff in Hb8 as [Hle Hlt].
          apply Z.leb_le in Hle.
          apply Z.ltb_lt in Hlt.
          lia. }
        reflexivity.
    + unfold generate_bounds.
      subst.
      split.
      * symmetry. apply Z.min_r. lia.
      * symmetry. apply Z.max_l. lia.
Qed.

Lemma proof_of_p163_generate_integers_entail_wit_2 : p163_generate_integers_entail_wit_2.
Proof.
  pre_process.
  Exists output_l_2.
  entailer!.
  - subst capacity. cancel.
  - destruct H9 as [Ha Hb]. subst. lia.
  - destruct H9 as [Ha Hb]. subst. lia.
Qed.

Lemma proof_of_p163_generate_integers_entail_wit_3 : p163_generate_integers_entail_wit_3.
Proof.
  pre_process.
  Exists (app output_l_2 (cons i nil)).
  entailer!.
  - rewrite Zlength_app.
    simpl.
    rewrite H18.
    reflexivity.
  - destruct H17 as [Hrange Hout].
    unfold generate_prefix.
    split; [lia |].
    subst output_l_2.
    destruct H6 as [Ha Hb].
    subst a b.
    unfold generate_prefix_list, digit_candidates.
    assert (HiRange : 1 <= i <= 9) by lia.
    destruct (Z.eq_dec i 2) as [-> | Hi2].
    * destruct (Z.leb (Z.min a0 b0) 2) eqn:Hb2.
      { assert (H22 : ((Z.min a0 b0 <=? 2)%Z && (2 <? 2)%Z)%bool = false)
          by (rewrite Hb2; reflexivity).
        assert (H42 : ((Z.min a0 b0 <=? 4)%Z && (4 <? 2)%Z)%bool = false)
          by reflexivity.
        assert (H62 : ((Z.min a0 b0 <=? 6)%Z && (6 <? 2)%Z)%bool = false)
          by reflexivity.
        assert (H82 : ((Z.min a0 b0 <=? 8)%Z && (8 <? 2)%Z)%bool = false)
          by reflexivity.
        assert (H23 : ((Z.min a0 b0 <=? 2)%Z && (2 <? 3)%Z)%bool = true)
          by (rewrite Hb2; reflexivity).
        assert (H43 : ((Z.min a0 b0 <=? 4)%Z && (4 <? 3)%Z)%bool = false)
          by reflexivity.
        assert (H63 : ((Z.min a0 b0 <=? 6)%Z && (6 <? 3)%Z)%bool = false)
          by reflexivity.
        assert (H83 : ((Z.min a0 b0 <=? 8)%Z && (8 <? 3)%Z)%bool = false)
          by reflexivity.
        rewrite H22, H42, H62, H82, H23, H43, H63, H83.
        reflexivity. }
      { apply Z.leb_gt in Hb2. lia. }
    * destruct (Z.eq_dec i 4) as [-> | Hi4].
      { destruct (Z.leb (Z.min a0 b0) 2) eqn:Ha2; simpl;
        replace (Z.leb (Z.min a0 b0) 4) with true by (symmetry; apply Z.leb_le; lia);
        reflexivity. }
      destruct (Z.eq_dec i 6) as [-> | Hi6].
      { destruct (Z.leb (Z.min a0 b0) 2) eqn:Ha2; destruct (Z.leb (Z.min a0 b0) 4) eqn:Ha4; simpl;
        replace (Z.leb (Z.min a0 b0) 6) with true by (symmetry; apply Z.leb_le; lia);
        reflexivity. }
      destruct (Z.eq_dec i 8) as [-> | Hi8].
      { destruct (Z.leb (Z.min a0 b0) 2) eqn:Ha2;
        destruct (Z.leb (Z.min a0 b0) 4) eqn:Ha4;
        destruct (Z.leb (Z.min a0 b0) 6) eqn:Ha6; simpl;
        replace (Z.leb (Z.min a0 b0) 8) with true by (symmetry; apply Z.leb_le; lia);
        reflexivity. }
      assert (HiOdd : i = 1 \/ i = 3 \/ i = 5 \/ i = 7 \/ i = 9) by lia.
      destruct HiOdd as [-> | [-> | [-> | [-> | ->]]]]; simpl in H11; discriminate.
Qed.

Lemma proof_of_p163_generate_integers_entail_wit_4_2 : p163_generate_integers_entail_wit_4_2.
Proof.
  pre_process.
  Exists output_l_2.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.seg data 0 output_size output_l_2).
    cancel (IntArray.undef_seg data output_size 10).
  - repeat split; try lia.
    + match goal with
      | H : generate_bounds _ _ _ _ |- _ => exact H
      end.
    + match goal with
      | H : generate_prefix _ _ _ _ |- _ =>
          destruct H as [Hrange Hout]
      end.
      unfold generate_prefix.
      split; [lia |].
      subst output_l_2.
      unfold generate_prefix_list, digit_candidates.
      replace (Z.ltb 2 i) with true by (symmetry; apply Z.ltb_lt; lia).
      replace (Z.ltb 4 i) with true by (symmetry; apply Z.ltb_lt; lia).
      replace (Z.ltb 6 i) with true by (symmetry; apply Z.ltb_lt; lia).
      replace (Z.ltb 8 i) with true by (symmetry; apply Z.ltb_lt; lia).
      replace (Z.ltb 2 (i + 1)) with true by (symmetry; apply Z.ltb_lt; lia).
      replace (Z.ltb 4 (i + 1)) with true by (symmetry; apply Z.ltb_lt; lia).
      replace (Z.ltb 6 (i + 1)) with true by (symmetry; apply Z.ltb_lt; lia).
      replace (Z.ltb 8 (i + 1)) with true by (symmetry; apply Z.ltb_lt; lia).
      reflexivity.
Qed.

Lemma proof_of_p163_generate_integers_entail_wit_4_3 : p163_generate_integers_entail_wit_4_3.
Proof.
  pre_process.
  Exists output_l_2.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.seg data 0 output_size output_l_2).
    cancel (IntArray.undef_seg data output_size 10).
  - repeat split; try lia.
    + match goal with
      | H : generate_bounds _ _ _ _ |- _ => exact H
      end.
    + match goal with
      | H : generate_prefix _ _ _ _ |- _ =>
          destruct H as [Hrange Hout]
      end.
      unfold generate_prefix.
      split; [lia |].
      subst output_l_2.
      unfold generate_prefix_list, digit_candidates.
      assert (Hi : i = 1 \/ i = 3 \/ i = 5 \/ i = 7 \/ i = 9) by lia.
      destruct Hi as [-> | [-> | [-> | [-> | ->]]]]; simpl; reflexivity.
Qed.

Lemma proof_of_p163_generate_integers_entail_wit_6 : p163_generate_integers_entail_wit_6.
Proof.
  pre_process.
  Exists output_l_2.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> output_size).
    cancel (IntArray.seg data 0 output_size output_l_2).
    cancel (IntArray.undef_seg data output_size 10).
  - repeat split; try lia.
    + match goal with
      | H : generate_bounds _ _ _ _ |- _ => exact H
      end.
    + match goal with
      | H : generate_prefix _ _ _ _ |- _ =>
          destruct H as [Hrange Hout]
      end.
      unfold generate_prefix.
      split; [lia | exact Hout].
    + match goal with
      | H : generate_prefix _ _ _ _ |- _ =>
          destruct H as [_ Hout]
      end.
      subst output_l_2.
      rewrite Zlength_correct.
      pose proof (filter_length (fun d : Z => andb (Z.leb a d) (Z.ltb d i)) digit_candidates) as Hlen.
      simpl in Hlen.
      lia.
Qed.

Lemma proof_of_p163_generate_integers_return_wit_1 : p163_generate_integers_return_wit_1.
Proof.
  pre_process.
  Exists output_l_2, 10, output_size_2, data_2.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data_2).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> output_size_2).
    cancel (IntArray.seg data_2 0 output_size_2 output_l_2).
    cancel (IntArray.undef_seg data_2 output_size_2 10).
  - repeat split; try lia.
    + unfold problem_163_spec.
      match goal with
      | H : generate_bounds _ _ _ _ |- _ =>
          destruct H as [Ha Hb]
      end.
      match goal with
      | H : generate_prefix _ _ _ _ |- _ =>
          destruct H as [_ Hout]
      end.
      subst a b output_l_2.
      split.
      * intros d.
        unfold generate_prefix_list, digit_candidates.
        rewrite filter_In.
        split.
        { intros [Hin Hcond].
          apply andb_true_iff in Hcond as [Hlo Hhi].
          apply Z.leb_le in Hlo.
          apply Z.ltb_lt in Hhi.
          simpl in Hin.
          destruct Hin as [-> | [-> | [-> | [-> | []]]]]; lia. }
        { intros ((Hmin & Hmax) & Hd10 & Heven).
          assert (Hd : d = 2 \/ d = 4 \/ d = 6 \/ d = 8) by lia.
          destruct Hd as [-> | [-> | [-> | ->]]];
            split; simpl; try tauto;
            apply andb_true_intro; split;
            [apply Z.leb_le | apply Z.ltb_lt]; lia. }
      * split.
        { unfold generate_prefix_list, digit_candidates.
          simpl.
          repeat
            match goal with
            | |- Sorted Z.le (if ?b then _ else _) =>
                destruct b; simpl
            end;
          repeat constructor; lia. }
        { unfold generate_prefix_list, digit_candidates.
          apply NoDup_filter.
          repeat constructor; congruence. }
Qed.
