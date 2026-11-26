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
From SimpleC.EE.CAV.verify_20260721_19424032190_p027_filp_case Require Import p027_filp_case_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p027_filp_case.
Local Open Scope sac.
From SimpleC.EE.CAV.verify_20260721_19424032190_p027_filp_case Require Import p027_filp_case_lib.

Lemma proof_of_p027_filp_case_entail_wit_1 : p027_filp_case_entail_wit_1.
Proof.
  pre_process.
  Exists nil.
  subst retval_2.
  sep_apply CharArray.undef_full_to_undef_seg.
  simpl.
  rewrite (CharArray.full_empty retval 0).
  split_pure_spatial.
  - cancel (CharArray.undef_seg retval 0 (len + 1)).
    cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
    cancel (((&("n")) # Int |-> len)).
  - split_pures; dump_pre_spatial;
      try assumption; try lia; try (simpl; reflexivity); try exact I.
Qed.

Lemma proof_of_p027_filp_case_entail_wit_2_1 : p027_filp_case_entail_wit_2_1.
Proof.
  pre_process.
  Exists (app prefix_l_2 (cons (Znth i (app l (cons 0 nil)) 0) nil)).
  split_pure_spatial.
  - cancel (CharArray.full out (i + 1) (app prefix_l_2 (cons (Znth i (app l (cons 0 nil)) 0) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + simpl.
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite map_app.
      rewrite (sublist_single 0 i l) by (rewrite H8; lia).
      simpl.
      assert (Heq : Znth i (app l (cons 0 nil)) 0 = Znth i l 0)
        by (apply app_Znth1; rewrite H8; lia).
      rewrite Heq in H0, H1, H2.
      rewrite Heq.
      assert (Hw : flip_char (Znth i l 0) = Znth i l 0).
      { unfold flip_char.
        destruct (Z.leb 97 (Znth i l 0)) eqn:E1.
        - apply Z.leb_le in E1. lia.
        - destruct (Z.leb 65 (Znth i l 0)) eqn:E2.
          + destruct (Z.leb (Znth i l 0) 90) eqn:E3.
            * apply Z.leb_le in E3. lia.
            * reflexivity.
          + reflexivity. }
      rewrite Hw.
      rewrite H12.
      reflexivity.
Qed.

Lemma proof_of_p027_filp_case_entail_wit_2_2 : p027_filp_case_entail_wit_2_2.
Proof.
  pre_process.
  Exists (app prefix_l_2 (cons (signed_last_nbits (Znth i (app l (cons 0 nil)) 0) 8) nil)).
  split_pure_spatial.
  - cancel (CharArray.full out (i + 1) (app prefix_l_2 (cons (signed_last_nbits (Znth i (app l (cons 0 nil)) 0) 8) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + simpl.
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite map_app.
      rewrite (sublist_single 0 i l) by (rewrite H9; lia).
      simpl.
      assert (Heq : Znth i (app l (cons 0 nil)) 0 = Znth i l 0)
        by (apply app_Znth1; rewrite H9; lia).
      rewrite Heq in H0, H1, H2, H3.
      rewrite Heq.
      assert (Hcr_i : 0 <= Znth i l 0 <= 127) by (apply H10; rewrite H9; lia).
      assert (Hw : flip_char (Znth i l 0) = Znth i l 0).
      { unfold flip_char.
        destruct (Z.leb 97 (Znth i l 0)) eqn:E1.
        - destruct (Z.leb (Znth i l 0) 122) eqn:E2.
          + apply Z.leb_le in E1, E2. lia.
          + simpl. destruct (Z.leb 65 (Znth i l 0)) eqn:E3; simpl.
            * destruct (Z.leb (Znth i l 0) 90) eqn:E4; simpl.
              -- apply Z.leb_le in E3, E4. lia.
              -- reflexivity.
            * reflexivity.
        - apply Z.leb_gt in E1. lia. }
      rewrite Hw.
      rewrite signed_last_nbits_eq_8 by exact Hcr_i.
      rewrite H13.
      reflexivity.
Qed.

Lemma proof_of_p027_filp_case_entail_wit_2_3 : p027_filp_case_entail_wit_2_3.
Proof.
  pre_process.
  Exists (app prefix_l_2 (cons (signed_last_nbits (Znth i (app l (cons 0 nil)) 0) 8) nil)).
  split_pure_spatial.
  - cancel (CharArray.full out (i + 1) (app prefix_l_2 (cons (signed_last_nbits (Znth i (app l (cons 0 nil)) 0) 8) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + simpl.
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite map_app.
      rewrite (sublist_single 0 i l) by (rewrite H7; lia).
      simpl.
      assert (Heq : Znth i (app l (cons 0 nil)) 0 = Znth i l 0)
        by (apply app_Znth1; rewrite H7; lia).
      rewrite Heq in H0, H1.
      rewrite Heq.
      assert (Hcr_i : 0 <= Znth i l 0 <= 127) by (apply H8; rewrite H7; lia).
      assert (Hw : flip_char (Znth i l 0) = Znth i l 0).
      { unfold flip_char.
        destruct (Z.leb 97 (Znth i l 0)) eqn:E1.
        - apply Z.leb_le in E1. lia.
        - simpl. destruct (Z.leb 65 (Znth i l 0)) eqn:E2; simpl.
          + destruct (Z.leb (Znth i l 0) 90) eqn:E3; simpl.
            * apply Z.leb_le in E2, E3. lia.
            * reflexivity.
          + reflexivity. }
      rewrite Hw.
      rewrite signed_last_nbits_eq_8 by exact Hcr_i.
      rewrite H11.
      reflexivity.
Qed.

Lemma proof_of_p027_filp_case_entail_wit_2_4 : p027_filp_case_entail_wit_2_4.
Proof.
  pre_process.
  Exists (app prefix_l_2 (cons (Znth i (app l (cons 0 nil)) 0 + 32) nil)).
  split_pure_spatial.
  - cancel (CharArray.full out (i + 1) (app prefix_l_2 (cons (Znth i (app l (cons 0 nil)) 0 + 32) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + simpl.
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite map_app.
      rewrite (sublist_single 0 i l) by (rewrite H8; lia).
      simpl.
      assert (Heq : Znth i (app l (cons 0 nil)) 0 = Znth i l 0)
        by (apply app_Znth1; rewrite H8; lia).
      rewrite Heq in H0, H1, H2.
      rewrite Heq.
      assert (Hw : flip_char (Znth i l 0) = Znth i l 0 + 32).
      { unfold flip_char.
        destruct (Z.leb 97 (Znth i l 0)) eqn:E1.
        - apply Z.leb_le in E1. lia.
        - simpl. destruct (Z.leb 65 (Znth i l 0)) eqn:E2; simpl.
          + destruct (Z.leb (Znth i l 0) 90) eqn:E3; simpl.
            * reflexivity.
            * apply Z.leb_gt in E3. lia.
          + apply Z.leb_gt in E2. lia. }
      rewrite Hw.
      rewrite H12.
      reflexivity.
Qed.

Lemma proof_of_p027_filp_case_entail_wit_2_5 : p027_filp_case_entail_wit_2_5.
Proof.
  pre_process.
  Exists (app prefix_l_2 (cons (Znth i (app l (cons 0 nil)) 0 - 32) nil)).
  split_pure_spatial.
  - cancel (CharArray.full out (i + 1) (app prefix_l_2 (cons (Znth i (app l (cons 0 nil)) 0 - 32) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + simpl.
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite map_app.
      rewrite (sublist_single 0 i l) by (rewrite H7; lia).
      simpl.
      assert (Heq : Znth i (app l (cons 0 nil)) 0 = Znth i l 0)
        by (apply app_Znth1; rewrite H7; lia).
      rewrite Heq in H0, H1.
      rewrite Heq.
      assert (Hw : flip_char (Znth i l 0) = Znth i l 0 - 32).
      { unfold flip_char.
        destruct (Z.leb 97 (Znth i l 0)) eqn:E1.
        - destruct (Z.leb (Znth i l 0) 122) eqn:E2; simpl.
          + reflexivity.
          + apply Z.leb_gt in E2. lia.
        - apply Z.leb_gt in E1. lia. }
      rewrite Hw.
      rewrite H11.
      reflexivity.
Qed.

Lemma proof_of_p027_filp_case_return_wit_1 : p027_filp_case_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = len) by lia.
  assert (HZlen : Zlength l = len) by assumption.
  assert (Hpre : prefix_l = map flip_char l).
  { rewrite H9. rewrite Hi. f_equal.
    apply sublist_self. symmetry. exact HZlen. }
  Exists prefix_l.
  split_pure_spatial.
  - rewrite Hi.
    cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (len + 1) (app prefix_l (cons 0 nil))).
    apply CharArray.undef_seg_empty.
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + (* forall k, Znth k prefix_l 0 <> 0 *)
      intros k Hk.
      rewrite Hpre.
      rewrite (Znth_map flip_char k l 0 0).
      2: { rewrite HZlen. exact Hk. }
      apply flip_char_nonzero.
      * apply H6. rewrite HZlen. exact Hk.
      * apply H8. exact Hk.
    + (* Zlength prefix_l = len *)
      rewrite Hpre.
      rewrite Zlength_correct.
      rewrite length_map.
      rewrite <- Zlength_correct.
      rewrite HZlen. reflexivity.
    + (* problem_27_spec l prefix_l *)
      rewrite Hpre.
      apply problem_27_spec_flip. assumption.
Qed.
