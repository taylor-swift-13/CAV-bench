Require Import Coq.ZArith.ZArith.
Require Import Coq.NArith.BinNat.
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
From SimpleC.SL Require Import IntLib.
From SimpleC.EE.CAV.verify_20260622_19164312836_p161_solve Require Import p161_solve_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p161_solve.
Local Open Scope sac.

Lemma proof_of_p161_solve_entail_wit_1 : p161_solve_entail_wit_1.
Proof.
  pre_process.
  subst retval_2.
  split_pure_spatial.
  - cancel (((&("n"))) # Int |-> len).
    cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.undef_full retval (len + 1)).
  - split_pures; dump_pre_spatial; try lia; auto.
Qed.

Lemma proof_of_p161_solve_entail_wit_4_1 : p161_solve_entail_wit_4_1.
Proof.
  pre_process.
  repeat match goal with
         | Hx: context[Znth i (app l (cons 0 nil)) 0] |- _ =>
             rewrite (app_Znth1 0 l (0 :: nil) i) in Hx by (rewrite H9; lia)
         end.
  set (c := Znth i (app l (cons 0 nil)) 0).
  Exists (out_l_2 ++ cons (signed_last_nbits c 8) nil).
  assert (Hc_eq : c = Znth i l 0).
  { subst c. rewrite (app_Znth1 0 l (0 :: nil) i) by (rewrite H11; lia). reflexivity. }
  assert (Hci_range : 0 <= c <= 127).
  { rewrite Hc_eq. apply H14. lia. }
  assert (Hsigned : signed_last_nbits c 8 = c).
  { unfold signed_last_nbits, unsigned_last_nbits.
    simpl. rewrite Z.mod_small by lia.
    destruct (Coqlib.zlt c (Z.pow_pos 2 7)); lia. }
  assert (Hflip : flip_char (Znth i l 0) = Znth i l 0).
  { unfold flip_char, is_lower_zb, is_upper_zb.
    replace (andb (Z.leb 97 (Znth i l 0)) (Z.leb (Znth i l 0) 122)) with false.
    - replace (andb (Z.leb 65 (Znth i l 0)) (Z.leb (Znth i l 0) 90)) with false.
      + reflexivity.
      + symmetry. rewrite andb_false_iff. right. apply Z.leb_gt. lia.
    - symmetry. rewrite andb_false_iff. right. apply Z.leb_gt. lia. }
  split_pure_spatial.
  -
    cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.seg out 0 (i + 1)
              (app out_l_2 (cons (signed_last_nbits c 8) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  -
    split_pures; dump_pre_spatial; try lia; auto.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by (rewrite H12; lia).
        apply H16; lia.
      * assert (k = i) by lia. subst k.
        rewrite app_Znth2 by (rewrite H12; lia).
        replace (i - Zlength out_l_2) with 0 by lia.
        simpl. rewrite Hsigned, Hc_eq, Hflip. reflexivity.
    + intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by (rewrite H12; lia).
        apply H17; lia.
      * assert (k = i) by lia. subst k.
        rewrite app_Znth2 by (rewrite H12; lia).
        replace (i - Zlength out_l_2) with 0 by lia.
        unfold Znth; simpl. rewrite Hsigned, Hc_eq. apply H15; lia.
Qed.

Lemma proof_of_p161_solve_entail_wit_4_2 : p161_solve_entail_wit_4_2.
Proof.
  pre_process.
  repeat match goal with
         | Hx: context[Znth i (app l (cons 0 nil)) 0] |- _ =>
             rewrite (app_Znth1 0 l (0 :: nil) i) in Hx by (rewrite H10; lia)
         end.
  set (c := Znth i (app l (cons 0 nil)) 0).
  Exists (out_l_2 ++ cons c nil).
  assert (Hc_eq : c = Znth i l 0).
  { subst c. rewrite (app_Znth1 0 l (0 :: nil) i) by (rewrite H10; lia). reflexivity. }
  assert (Hflip : flip_char (Znth i l 0) = Znth i l 0).
  { unfold flip_char, is_lower_zb, is_upper_zb.
    replace (andb (Z.leb 97 (Znth i l 0)) (Z.leb (Znth i l 0) 122)) with false.
    - replace (andb (Z.leb 65 (Znth i l 0)) (Z.leb (Znth i l 0) 90)) with false.
      + reflexivity.
      + symmetry. rewrite andb_false_iff. right. apply Z.leb_gt. lia.
    - symmetry. rewrite andb_false_iff. left. apply Z.leb_gt. lia. }
  split_pure_spatial.
  -
    cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.seg out 0 (i + 1) (app out_l_2 (cons c nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  -
    split_pures; dump_pre_spatial; try lia; auto.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by (rewrite H11; lia).
        apply H15; lia.
      * assert (k = i) by lia. subst k.
        rewrite app_Znth2 by (rewrite H11; lia).
        replace (i - Zlength out_l_2) with 0 by lia.
        simpl. rewrite Hc_eq, Hflip. reflexivity.
    + intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by (rewrite H11; lia).
        apply H16; lia.
      * assert (k = i) by lia. subst k.
        rewrite app_Znth2 by (rewrite H11; lia).
        replace (i - Zlength out_l_2) with 0 by lia.
        unfold Znth; simpl. rewrite Hc_eq. apply H14; lia.
Qed.

Lemma proof_of_p161_solve_entail_wit_4_3 : p161_solve_entail_wit_4_3.
Proof.
  pre_process.
  repeat match goal with
         | Hx: context[Znth i (app l (cons 0 nil)) 0] |- _ =>
             rewrite (app_Znth1 0 l (0 :: nil) i) in Hx by (rewrite H9; lia)
         end.
  set (c := Znth i (app l (cons 0 nil)) 0).
  Exists (out_l_2 ++ cons (signed_last_nbits c 8) nil).
  assert (Hc_eq : c = Znth i l 0).
  { subst c. rewrite (app_Znth1 0 l (0 :: nil) i) by (rewrite H9; lia). reflexivity. }
  assert (Hci_range : 0 <= c <= 127).
  { rewrite Hc_eq. apply H12. lia. }
  assert (Hsigned : signed_last_nbits c 8 = c).
  { unfold signed_last_nbits, unsigned_last_nbits.
    simpl. rewrite Z.mod_small by lia.
    destruct (Coqlib.zlt c (Z.pow_pos 2 7)); lia. }
  assert (Hflip : flip_char (Znth i l 0) = Znth i l 0).
  { unfold flip_char, is_lower_zb, is_upper_zb.
    replace (andb (Z.leb 97 (Znth i l 0)) (Z.leb (Znth i l 0) 122)) with false.
    - replace (andb (Z.leb 65 (Znth i l 0)) (Z.leb (Znth i l 0) 90)) with false.
      + reflexivity.
      + symmetry. rewrite andb_false_iff. left. apply Z.leb_gt. lia.
    - symmetry. rewrite andb_false_iff. left. apply Z.leb_gt. lia. }
  split_pure_spatial.
  -
    cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.seg out 0 (i + 1)
              (app out_l_2 (cons (signed_last_nbits c 8) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  -
    split_pures; dump_pre_spatial; try lia; auto.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by (rewrite H10; lia).
        apply H14; lia.
      * assert (k = i) by lia. subst k.
        rewrite app_Znth2 by (rewrite H10; lia).
        replace (i - Zlength out_l_2) with 0 by lia.
        simpl. rewrite Hsigned, Hc_eq, Hflip. reflexivity.
    + intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by (rewrite H10; lia).
        apply H15; lia.
      * assert (k = i) by lia. subst k.
        rewrite app_Znth2 by (rewrite H10; lia).
        replace (i - Zlength out_l_2) with 0 by lia.
        unfold Znth; simpl. rewrite Hsigned, Hc_eq. apply H13; lia.
Qed.

Lemma proof_of_p161_solve_entail_wit_4_4 : p161_solve_entail_wit_4_4.
Proof.
  pre_process.
  repeat match goal with
         | Hx: context[Znth i (app l (cons 0 nil)) 0] |- _ =>
             rewrite (app_Znth1 0 l (0 :: nil) i) in Hx by (rewrite H9; lia)
         end.
  set (c := Znth i (app l (cons 0 nil)) 0).
  Exists (out_l_2 ++ cons (c - 32) nil).
  assert (Hc_eq : c = Znth i l 0).
  { subst c. rewrite (app_Znth1 0 l (0 :: nil) i) by (rewrite H11; lia). reflexivity. }
  assert (Hflip : flip_char (Znth i l 0) = Znth i l 0 - 32).
  { unfold flip_char, is_lower_zb.
    replace (andb (Z.leb 97 (Znth i l 0)) (Z.leb (Znth i l 0) 122)) with true.
    - reflexivity.
    - symmetry. rewrite andb_true_iff. split; apply Z.leb_le; lia. }
  split_pure_spatial.
  -
    cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.seg out 0 (i + 1) (app out_l_2 (cons (c - 32) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  -
    split_pures; dump_pre_spatial; try lia; auto.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by (rewrite H12; lia).
        apply H16; lia.
      * assert (k = i) by lia. subst k.
        rewrite app_Znth2 by (rewrite H12; lia).
        replace (i - Zlength out_l_2) with 0 by lia.
        simpl. rewrite Hc_eq, Hflip. reflexivity.
    + intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by (rewrite H12; lia).
        apply H17; lia.
      * assert (k = i) by lia. subst k.
        rewrite app_Znth2 by (rewrite H12; lia).
        replace (i - Zlength out_l_2) with 0 by lia.
        unfold Znth; simpl. subst c.
        rewrite (app_Znth1 0 l (0 :: nil) i) by (rewrite H11; lia).
        lia.
Qed.

Lemma proof_of_p161_solve_entail_wit_4_5 : p161_solve_entail_wit_4_5.
Proof.
  pre_process.
  repeat match goal with
         | Hx: context[Znth i (app l (cons 0 nil)) 0] |- _ =>
             rewrite (app_Znth1 0 l (0 :: nil) i) in Hx by (rewrite H9; lia)
         end.
  set (c := Znth i (app l (cons 0 nil)) 0).
  Exists (out_l_2 ++ cons (c + 32) nil).
  assert (Hc_eq : c = Znth i l 0).
  { subst c. rewrite (app_Znth1 0 l (0 :: nil) i) by (rewrite H9; lia). reflexivity. }
  assert (Hflip : flip_char (Znth i l 0) = Znth i l 0 + 32).
  { unfold flip_char, is_lower_zb, is_upper_zb.
    replace (andb (Z.leb 97 (Znth i l 0)) (Z.leb (Znth i l 0) 122)) with false.
    - replace (andb (Z.leb 65 (Znth i l 0)) (Z.leb (Znth i l 0) 90)) with true.
      + reflexivity.
      + symmetry. rewrite andb_true_iff. split; apply Z.leb_le; lia.
    - symmetry. rewrite andb_false_iff. left. apply Z.leb_gt. lia. }
  split_pure_spatial.
  -
    cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.seg out 0 (i + 1) (app out_l_2 (cons (c + 32) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  -
    split_pures; dump_pre_spatial; try lia; auto.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by (rewrite H10; lia).
        apply H14; lia.
      * assert (k = i) by lia. subst k.
        rewrite app_Znth2 by (rewrite H10; lia).
        replace (i - Zlength out_l_2) with 0 by lia.
        simpl. rewrite Hc_eq, Hflip. reflexivity.
    + intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by (rewrite H10; lia).
        apply H15; lia.
      * assert (k = i) by lia. subst k.
        rewrite app_Znth2 by (rewrite H10; lia).
        replace (i - Zlength out_l_2) with 0 by lia.
        unfold Znth; simpl. subst c.
        rewrite (app_Znth1 0 l (0 :: nil) i) by (rewrite H9; lia).
        lia.
Qed.

Lemma proof_of_p161_solve_entail_wit_2_1 : p161_solve_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.undef_full out (len + 1)).
  - split_pures; dump_pre_spatial; try lia; auto.
    unfold contains_letter_prefix.
    assert (Hin : In (Znth i l 0) (firstn (Z.to_nat (i + 1)) l)).
    { unfold Znth.
      rewrite <- (nth_firstn l (Z.to_nat i) (Z.to_nat (i + 1)) 0) by lia.
      apply nth_In.
      rewrite length_firstn.
      rewrite Zlength_correct in H10.
      lia. }
    repeat match goal with
           | Hx: context[Znth i (app l (cons 0 nil)) 0] |- _ =>
               rewrite (app_Znth1 0 l (0 :: nil) i) in Hx by (rewrite H10; lia)
           end.
    assert (Hletter : is_letter_zb (Znth i l 0) = true).
    { unfold is_letter_zb, is_lower_zb, is_upper_zb.
      rewrite Bool.orb_true_iff. left.
      rewrite andb_true_iff. split; apply Z.leb_le; lia. }
    assert (Hcontains : contains_letter_list (firstn (Z.to_nat (i + 1)) l) = true).
    { generalize (firstn (Z.to_nat (i + 1)) l) Hin. clear Hin.
      intros xs Hin. induction xs as [|a xs IH]; simpl in *.
      - contradiction.
      - destruct Hin as [Heq|Hin].
        + subst a. rewrite Hletter. reflexivity.
        + destruct (is_letter_zb a); simpl; auto. }
    rewrite Hcontains. reflexivity.
Qed.

Lemma proof_of_p161_solve_entail_wit_2_2 : p161_solve_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.undef_full out (len + 1)).
  - split_pures; dump_pre_spatial; try lia; auto.
    unfold contains_letter_prefix.
    assert (Hin : In (Znth i l 0) (firstn (Z.to_nat (i + 1)) l)).
    { unfold Znth.
      rewrite <- (nth_firstn l (Z.to_nat i) (Z.to_nat (i + 1)) 0) by lia.
      apply nth_In.
      rewrite length_firstn.
      rewrite Zlength_correct in H8.
      lia. }
    repeat match goal with
           | Hx: context[Znth i (app l (cons 0 nil)) 0] |- _ =>
               rewrite (app_Znth1 0 l (0 :: nil) i) in Hx by (rewrite H8; lia)
           end.
    assert (Hletter : is_letter_zb (Znth i l 0) = true).
    { unfold is_letter_zb, is_lower_zb, is_upper_zb.
      rewrite Bool.orb_true_iff. right.
      rewrite andb_true_iff. split; apply Z.leb_le; lia. }
    assert (Hcontains : contains_letter_list (firstn (Z.to_nat (i + 1)) l) = true).
    { generalize (firstn (Z.to_nat (i + 1)) l) Hin. clear Hin.
      intros xs Hin. induction xs as [|a xs IH]; simpl in *.
      - contradiction.
      - destruct Hin as [Heq|Hin].
        + subst a. rewrite Hletter. reflexivity.
        + destruct (is_letter_zb a); simpl; auto. }
    rewrite Hcontains. reflexivity.
Qed.

Lemma proof_of_p161_solve_entail_wit_2_3 : p161_solve_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.undef_full out (len + 1)).
  - split_pures; dump_pre_spatial; try lia; auto.
    repeat match goal with
           | Hx: context[Znth i (app l (cons 0 nil)) 0] |- _ =>
               rewrite (app_Znth1 0 l (0 :: nil) i) in Hx by (rewrite H10; lia)
           end.
    assert (Hsnoc : firstn (Z.to_nat (i + 1)) l =
                    firstn (Z.to_nat i) l ++ cons (Znth i l 0) nil).
    { pose proof (firstn_skipSn 0 (Z.to_nat i) l) as Hsplit.
      assert (Z.to_nat i < length l)%nat as Hlt by (rewrite Zlength_correct in H10; lia).
      specialize (Hsplit Hlt).
      unfold Znth.
      rewrite Hsplit at 1.
      replace (Z.to_nat (i + 1)) with (length (firstn (Z.to_nat i) l) + 1)%nat.
      - rewrite firstn_app_2. simpl. reflexivity.
      - rewrite length_firstn. rewrite Zlength_correct in H10. lia. }
    assert (Happ : forall xs c,
      contains_letter_list (xs ++ cons c nil) = orb (contains_letter_list xs) (is_letter_zb c)).
    { induction xs as [|a xs IHxs]; intros c; simpl.
      - destruct (is_letter_zb c); reflexivity.
      - rewrite IHxs. destruct (is_letter_zb a); reflexivity. }
    assert (Hnon : is_letter_zb (Znth i l 0) = false).
    { unfold is_letter_zb, is_lower_zb, is_upper_zb.
      rewrite Bool.orb_false_iff. split; rewrite andb_false_iff.
      - right. apply Z.leb_gt. lia.
      - right. apply Z.leb_gt. lia. }
    unfold contains_letter_prefix.
    rewrite Hsnoc, Happ, Hnon, Bool.orb_false_r.
    exact H7.
Qed.

Lemma proof_of_p161_solve_entail_wit_2_4 : p161_solve_entail_wit_2_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.undef_full out (len + 1)).
  - split_pures; dump_pre_spatial; try lia; auto.
    repeat match goal with
           | Hx: context[Znth i (app l (cons 0 nil)) 0] |- _ =>
               rewrite (app_Znth1 0 l (0 :: nil) i) in Hx by (rewrite H9; lia)
           end.
    assert (Hsnoc : firstn (Z.to_nat (i + 1)) l =
                    firstn (Z.to_nat i) l ++ cons (Znth i l 0) nil).
    { pose proof (firstn_skipSn 0 (Z.to_nat i) l) as Hsplit.
      assert (Z.to_nat i < length l)%nat as Hlt by (rewrite Zlength_correct in H9; lia).
      specialize (Hsplit Hlt).
      unfold Znth.
      rewrite Hsplit at 1.
      replace (Z.to_nat (i + 1)) with (length (firstn (Z.to_nat i) l) + 1)%nat.
      - rewrite firstn_app_2. simpl. reflexivity.
      - rewrite length_firstn. rewrite Zlength_correct in H9. lia. }
    assert (Happ : forall xs c,
      contains_letter_list (xs ++ cons c nil) = orb (contains_letter_list xs) (is_letter_zb c)).
    { induction xs as [|a xs IHxs]; intros c; simpl.
      - destruct (is_letter_zb c); reflexivity.
      - rewrite IHxs. destruct (is_letter_zb a); reflexivity. }
    assert (Hnon : is_letter_zb (Znth i l 0) = false).
    { unfold is_letter_zb, is_lower_zb, is_upper_zb.
      rewrite Bool.orb_false_iff. split; rewrite andb_false_iff.
      - left. apply Z.leb_gt. lia.
      - right. apply Z.leb_gt. lia. }
    unfold contains_letter_prefix.
    rewrite Hsnoc, Happ, Hnon, Bool.orb_false_r.
    exact H6.
Qed.

Lemma proof_of_p161_solve_entail_wit_2_5 : p161_solve_entail_wit_2_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.undef_full out (len + 1)).
  - split_pures; dump_pre_spatial; try lia; auto.
    repeat match goal with
           | Hx: context[Znth i (app l (cons 0 nil)) 0] |- _ =>
               rewrite (app_Znth1 0 l (0 :: nil) i) in Hx by (rewrite H8; lia)
           end.
    assert (Hsnoc : firstn (Z.to_nat (i + 1)) l =
                    firstn (Z.to_nat i) l ++ cons (Znth i l 0) nil).
    { pose proof (firstn_skipSn 0 (Z.to_nat i) l) as Hsplit.
      assert (Z.to_nat i < length l)%nat as Hlt by (rewrite Zlength_correct in H8; lia).
      specialize (Hsplit Hlt).
      unfold Znth.
      rewrite Hsplit at 1.
      replace (Z.to_nat (i + 1)) with (length (firstn (Z.to_nat i) l) + 1)%nat.
      - rewrite firstn_app_2. simpl. reflexivity.
      - rewrite length_firstn. rewrite Zlength_correct in H8. lia. }
    assert (Happ : forall xs c,
      contains_letter_list (xs ++ cons c nil) = orb (contains_letter_list xs) (is_letter_zb c)).
    { induction xs as [|a xs IHxs]; intros c; simpl.
      - destruct (is_letter_zb c); reflexivity.
      - rewrite IHxs. destruct (is_letter_zb a); reflexivity. }
    assert (Hnon : is_letter_zb (Znth i l 0) = false).
    { unfold is_letter_zb, is_lower_zb, is_upper_zb.
      rewrite Bool.orb_false_iff. split; rewrite andb_false_iff.
      - left. apply Z.leb_gt. lia.
      - left. apply Z.leb_gt. lia. }
    unfold contains_letter_prefix.
    rewrite Hsnoc, Happ, Hnon, Bool.orb_false_r.
    exact H5.
Qed.

Lemma proof_of_p161_solve_entail_wit_3 : p161_solve_entail_wit_3.
Proof.
  pre_process.
  Exists (@nil Z).
  sep_apply CharArray.undef_full_to_undef_seg.
  rewrite (CharArray.seg_empty out 0 0).
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.undef_seg out 0 (len + 1)).
  - split_pures; dump_pre_spatial; try lia; auto.
    + unfold contains_letter, contains_letter_prefix in *.
      assert (i = len) by lia. subst i.
      rewrite firstn_all2 in H4.
      * rewrite H in H4. symmetry. exact H4.
      * rewrite Zlength_correct in H7. lia.
Qed.

Lemma proof_of_p161_solve_entail_wit_5 : p161_solve_entail_wit_5.
Proof.
  pre_process.
  Exists (@nil Z).
  sep_apply CharArray.undef_full_to_undef_seg.
  rewrite (CharArray.seg_empty out 0 0).
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.undef_seg out 0 (len + 1)).
  - assert (Hi : i = len) by lia.
    subst i.
    split_pures; dump_pre_spatial; try lia; auto;
    unfold contains_letter, contains_letter_prefix in *;
    rewrite firstn_all2 in H4 by (rewrite Zlength_correct in H7; lia);
    destruct (contains_letter_list l); simpl in *; lia.
Qed.

Lemma proof_of_p161_solve_entail_wit_6 : p161_solve_entail_wit_6.
Proof.
  pre_process.
  set (j := (len - 1) - i).
  Exists (out_l_2 ++ cons (Znth j l 0) nil).
  assert (Hj_app : Znth j (app l (cons 0 nil)) 0 = Znth j l 0).
  { subst j. rewrite (app_Znth1 0 l (0 :: nil) ((len - 1) - i)) by (rewrite H7; lia).
    reflexivity. }
  split_pure_spatial.
  -
    cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    rewrite Hj_app.
    cancel (CharArray.seg out 0 (i + 1) (app out_l_2 (cons (Znth j l 0) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  -
    split_pures; dump_pre_spatial; try lia; auto.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by (rewrite H8; lia).
        apply H12; lia.
      * assert (k = i) by lia. subst k.
        rewrite app_Znth2 by (rewrite H8; lia).
        replace (i - Zlength out_l_2) with 0 by lia.
        simpl. subst j. reflexivity.
    + intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by (rewrite H8; lia).
        apply H13; lia.
      * assert (k = i) by lia. subst k.
        rewrite app_Znth2 by (rewrite H8; lia).
        replace (i - Zlength out_l_2) with 0 by lia.
        unfold Znth; simpl. subst j. apply H11; lia.
Qed.

Lemma proof_of_p161_solve_return_wit_1 : p161_solve_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = len) by lia.
  subst i.
  Exists out_l_2.
  replace (Zlength out_l_2 + 1) with (len + 1) by lia.
  rewrite (CharArray.undef_seg_empty out (len + 1)).
  sep_apply_l_atomic (CharArray.seg_to_full out 0 (len + 1) (app out_l_2 (cons 0 nil))).
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    replace (out + 0 * sizeof(CHAR)) with out by lia.
    replace (len + 1 - 0) with (len + 1) by lia.
    cancel (CharArray.full out (len + 1) (app out_l_2 (cons 0 nil))).
  - assert (Hstr_map : forall xs,
        string_of_list xs = string_of_list_ascii (map ascii_of xs)).
    { induction xs as [|a xs IH]; simpl; congruence. }
    assert (Hlist_ascii_map : forall xs,
        list_ascii_of_string (string_of_list xs) = map ascii_of xs).
    { induction xs as [|a xs IH]; simpl; congruence. }
    assert (Hchar_leb : forall a c,
        0 <= a <= 127 -> 0 <= c <= 127 ->
        (ascii_of a <=? ascii_of c)%char = (a <=? c)%Z).
    { intros a c Ha Hc.
      unfold ascii_of, Ascii.leb, Ascii.compare, ascii_of_nat.
      rewrite (N_ascii_embedding (N.of_nat (Z.to_nat a))).
      2:{ rewrite Z_nat_N.
          apply (proj1 (Z2N.inj_lt a 256 ltac:(lia) ltac:(lia))). lia. }
      rewrite (N_ascii_embedding (N.of_nat (Z.to_nat c))).
      2:{ rewrite Z_nat_N.
          apply (proj1 (Z2N.inj_lt c 256 ltac:(lia) ltac:(lia))). lia. }
      rewrite !Z_nat_N.
      rewrite (Z2N.inj_compare a c) by lia.
      destruct (Z.compare_spec a c); subst; simpl; symmetry.
      - apply Z.leb_le; lia.
      - apply Z.leb_le; lia.
      - apply Z.leb_gt; lia. }
    assert (His_letter : forall c,
        0 <= c <= 127 -> is_letter_dec (ascii_of c) = is_letter_zb c).
    { intros c Hc.
      unfold is_letter_dec, is_letter_zb, is_lower_alpha, is_upper_alpha,
             is_lower_zb, is_upper_zb.
      change "a"%char with (ascii_of 97).
      change "z"%char with (ascii_of 122).
      change "A"%char with (ascii_of 65).
      change "Z"%char with (ascii_of 90).
      rewrite !Hchar_leb by lia.
      reflexivity. }
    assert (Hcontains_bridge : forall xs,
        ascii_range xs ->
        contains_letter_dec (map ascii_of xs) = contains_letter_list xs).
    { induction xs as [|a xs IH]; intros Hr; simpl; auto.
      rewrite His_letter.
      2:{ specialize (Hr 0).
          assert (0 <= 0 < Zlength (a :: xs)).
          { rewrite Zlength_cons.
            pose proof (Zlength_nonneg xs); lia. }
          exact (Hr H8). }
      rewrite IH; auto.
      intros k Hk.
      specialize (Hr (k + 1)).
      rewrite Zlength_cons in Hr.
      assert (0 <= k + 1 < Z.succ (Zlength xs)) by lia.
      specialize (Hr H8).
      unfold Znth in *.
      replace (Z.to_nat (k + 1)) with (S (Z.to_nat k)) in Hr by lia.
      simpl in Hr. exact Hr. }
    assert (Hout_rev : out_l_2 = rev l).
    { apply (proj2 (list_eq_ext out_l_2 (rev l) 0)).
      split.
      - rewrite (Zlength_correct (rev l)), length_rev, <- (Zlength_correct l). lia.
      - intros k Hk.
        rewrite H12 by lia.
        unfold Znth.
        rewrite rev_nth by (rewrite Zlength_correct in H7; lia).
        replace (length l - S (Z.to_nat k))%nat with (Z.to_nat (len - 1 - k)).
        + reflexivity.
        + rewrite Zlength_correct in H7. lia. }
    split_pures; dump_pre_spatial; try lia; auto.
    + intros k Hk. apply H13. lia.
    + unfold problem_161_spec, solve_impl.
      rewrite Hlist_ascii_map.
      assert (Hcontains_ascii : contains_letter_dec (map ascii_of l) = false).
      { rewrite Hcontains_bridge by exact H10.
        unfold contains_letter in H4.
        destruct (contains_letter_list l); simpl in *; lia. }
      rewrite Hcontains_ascii.
      rewrite Hout_rev.
      rewrite Hstr_map.
      rewrite map_rev.
      reflexivity.
Qed.

Lemma proof_of_p161_solve_return_wit_2 : p161_solve_return_wit_2.
Proof.
  pre_process.
  assert (Hi : i = len) by lia.
  subst i.
  Exists out_l_2.
  replace (Zlength out_l_2 + 1) with (len + 1) by lia.
  rewrite (CharArray.undef_seg_empty out (len + 1)).
  sep_apply_l_atomic (CharArray.seg_to_full out 0 (len + 1) (app out_l_2 (cons 0 nil))).
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    replace (out + 0 * sizeof(CHAR)) with out by lia.
    replace (len + 1 - 0) with (len + 1) by lia.
    cancel (CharArray.full out (len + 1) (app out_l_2 (cons 0 nil))).
  - assert (Hstr_map : forall xs,
        string_of_list xs = string_of_list_ascii (map ascii_of xs)).
    { induction xs as [|a xs IH]; simpl; congruence. }
    assert (Hlist_ascii_map : forall xs,
        list_ascii_of_string (string_of_list xs) = map ascii_of xs).
    { induction xs as [|a xs IH]; simpl; congruence. }
    assert (Hchar_leb : forall a c,
        0 <= a <= 127 -> 0 <= c <= 127 ->
        (ascii_of a <=? ascii_of c)%char = (a <=? c)%Z).
    { intros a c Ha Hc.
      unfold ascii_of, Ascii.leb, Ascii.compare, ascii_of_nat.
      rewrite (N_ascii_embedding (N.of_nat (Z.to_nat a))).
      2:{ rewrite Z_nat_N.
          apply (proj1 (Z2N.inj_lt a 256 ltac:(lia) ltac:(lia))). lia. }
      rewrite (N_ascii_embedding (N.of_nat (Z.to_nat c))).
      2:{ rewrite Z_nat_N.
          apply (proj1 (Z2N.inj_lt c 256 ltac:(lia) ltac:(lia))). lia. }
      rewrite !Z_nat_N.
      rewrite (Z2N.inj_compare a c) by lia.
      destruct (Z.compare_spec a c); subst; simpl; symmetry.
      - apply Z.leb_le; lia.
      - apply Z.leb_le; lia.
      - apply Z.leb_gt; lia. }
    assert (Hlower_eq : forall c,
        0 <= c <= 127 -> is_lower_alpha (ascii_of c) = is_lower_zb c).
    { intros c Hc.
      unfold is_lower_alpha, is_lower_zb.
      change "a"%char with (ascii_of 97).
      change "z"%char with (ascii_of 122).
      rewrite !Hchar_leb by lia. reflexivity. }
    assert (Hupper_eq : forall c,
        0 <= c <= 127 -> is_upper_alpha (ascii_of c) = is_upper_zb c).
    { intros c Hc.
      unfold is_upper_alpha, is_upper_zb.
      change "A"%char with (ascii_of 65).
      change "Z"%char with (ascii_of 90).
      rewrite !Hchar_leb by lia. reflexivity. }
    assert (His_letter : forall c,
        0 <= c <= 127 -> is_letter_dec (ascii_of c) = is_letter_zb c).
    { intros c Hc.
      unfold is_letter_dec, is_letter_zb.
      rewrite Hlower_eq by lia.
      rewrite Hupper_eq by lia.
      reflexivity. }
    assert (Hcontains_bridge : forall xs,
        ascii_range xs ->
        contains_letter_dec (map ascii_of xs) = contains_letter_list xs).
    { induction xs as [|a xs IH]; intros Hr; simpl; auto.
      rewrite His_letter.
      2:{ specialize (Hr 0).
          assert (0 <= 0 < Zlength (a :: xs)).
          { rewrite Zlength_cons.
            pose proof (Zlength_nonneg xs); lia. }
          exact (Hr H8). }
      rewrite IH; auto.
      intros k Hk.
      specialize (Hr (k + 1)).
      rewrite Zlength_cons in Hr.
      assert (0 <= k + 1 < Z.succ (Zlength xs)) by lia.
      specialize (Hr H8).
      unfold Znth in *.
      replace (Z.to_nat (k + 1)) with (S (Z.to_nat k)) in Hr by lia.
      simpl in Hr. exact Hr. }
    assert (Hchange_flip : forall c,
        0 <= c <= 127 -> change_case (ascii_of c) = ascii_of (flip_char c)).
    { intros c Hc.
      unfold change_case, my_uppercase, my_lowercase, flip_char.
      rewrite Hlower_eq by lia.
      rewrite Hupper_eq by lia.
      destruct (is_lower_zb c) eqn:HL.
      - unfold ascii_of. rewrite nat_ascii_embedding by lia.
        replace (Z.to_nat c - 32)%nat with (Z.to_nat (c - 32)) by lia.
        reflexivity.
      - destruct (is_upper_zb c) eqn:HU.
        + unfold ascii_of. rewrite nat_ascii_embedding by lia.
          replace (Z.to_nat c + 32)%nat with (Z.to_nat (c + 32)) by lia.
          reflexivity.
        + reflexivity. }
    assert (Hout_flip : out_l_2 = map flip_char l).
    { apply (proj2 (list_eq_ext out_l_2 (map flip_char l) 0)).
      split.
      - rewrite (Zlength_correct (map flip_char l)), length_map, <- (Zlength_correct l). lia.
      - intros k Hk.
        rewrite H12 by lia.
        rewrite (Znth_indep (map flip_char l) k 0 (flip_char 0)).
        2:{ rewrite (Zlength_correct (map flip_char l)), length_map, <- (Zlength_correct l). lia. }
        unfold Znth. rewrite map_nth. reflexivity. }
    assert (Hmap_change_all : forall xs,
        ascii_range xs ->
        map ascii_of (map flip_char xs) = map change_case (map ascii_of xs)).
    { induction xs as [|a xs IH]; intros Hr; simpl; auto.
      assert (Ha : 0 <= a <= 127).
      { apply (Hr 0). rewrite Zlength_cons.
        pose proof (Zlength_nonneg xs); lia. }
      rewrite <- Hchange_flip by exact Ha.
      f_equal.
      apply IH.
      intros k Hk.
      specialize (Hr (k + 1)).
      rewrite Zlength_cons in Hr.
      assert (0 <= k + 1 < Z.succ (Zlength xs)) by lia.
      specialize (Hr H8).
      unfold Znth in *.
      replace (Z.to_nat (k + 1)) with (S (Z.to_nat k)) in Hr by lia.
      simpl in Hr. exact Hr. }
    assert (Hmap_change : map ascii_of (map flip_char l) =
                          map change_case (map ascii_of l))
      by (apply Hmap_change_all; exact H10).
    split_pures; dump_pre_spatial; try lia; auto.
    + intros k Hk. apply H13. lia.
    + unfold problem_161_spec, solve_impl.
      rewrite Hlist_ascii_map.
      assert (Hcontains_ascii : contains_letter_dec (map ascii_of l) = true).
      { rewrite Hcontains_bridge by exact H10.
        unfold contains_letter in H4.
        destruct (contains_letter_list l); simpl in *; lia. }
      rewrite Hcontains_ascii.
      rewrite Hout_flip.
      rewrite Hstr_map.
      rewrite Hmap_change.
      reflexivity.
Qed.
