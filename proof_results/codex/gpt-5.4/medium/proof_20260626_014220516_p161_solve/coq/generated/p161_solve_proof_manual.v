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
From SimpleC.EE.CAV.proof_20260626_014220516_p161_solve Require Import p161_solve_goal.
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
  entailer!.
Qed.

Lemma proof_of_p161_solve_entail_wit_2_1 : p161_solve_entail_wit_2_1.
Proof.
  pre_process.
  entailer!.
  assert (Hprefix :
    firstn (Z.to_nat (i + 1)) l = firstn (Z.to_nat i) l ++ Znth i l 0 :: nil).
  {
    assert (Hlen : length (firstn (Z.to_nat i) l) = Z.to_nat i).
    { rewrite length_firstn. rewrite Zlength_correct in H4. lia. }
    pose proof (firstn_skipSn 0 (Z.to_nat i) l) as Hsplit.
    rewrite Zlength_correct in H4.
    specialize (Hsplit ltac:(lia)).
    rewrite Hsplit at 1.
    rewrite firstn_app.
    rewrite firstn_all2 by lia.
    replace (Z.to_nat (i + 1) - length (firstn (Z.to_nat i) l))%nat with 1%nat by lia.
    simpl. reflexivity.
  }
  assert (Happend :
    forall pref c, contains_letter_list (pref ++ c :: nil) = orb (is_letter_zb c) (contains_letter_list pref)).
  {
    induction pref as [|a pref IH]; intros c; simpl; [reflexivity|].
    rewrite IH, <- orb_assoc. reflexivity.
  }
  unfold contains_letter_prefix.
  rewrite Hprefix, Happend.
  unfold is_letter_zb, is_lower_zb.
  rewrite !Z.leb_le by lia.
  simpl. reflexivity.
Qed.

Lemma proof_of_p161_solve_entail_wit_2_2 : p161_solve_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.undef_full out (len + 1)).
  - split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Hprefix :
        firstn (Z.to_nat (i + 1)) l = firstn (Z.to_nat i) l ++ Znth i l 0 :: nil).
      {
        rewrite (firstn_skipSn 0 (Z.to_nat i) l) at 1.
        2: { rewrite Zlength_correct in H2. lia. }
        rewrite firstn_app.
        assert (Hlen : length (firstn (Z.to_nat i) l) = Z.to_nat i)
          by (rewrite length_firstn, Zlength_correct in H2; lia).
        rewrite firstn_all2 by lia.
        replace (Z.to_nat (i + 1) - length (firstn (Z.to_nat i) l))%nat with 1%nat by lia.
        rewrite skipn_app.
        replace (Z.to_nat i - length (firstn (Z.to_nat i) l))%nat with 0%nat by lia.
        rewrite skipn_all2 by lia.
        simpl. reflexivity.
      }
      assert (Happend :
        forall pref c, contains_letter_list (pref ++ c :: nil) = orb (is_letter_zb c) (contains_letter_list pref)).
      {
        induction pref as [|a pref IH]; intros c; simpl; [reflexivity|].
        rewrite IH, <- orb_assoc. reflexivity.
      }
      unfold contains_letter_prefix.
      rewrite Hprefix, Happend.
      unfold is_letter_zb, is_upper_zb.
      rewrite !Z.leb_le by lia.
      simpl. destruct contains_letter_list (firstn (Z.to_nat i) l); reflexivity.
Qed.

Lemma proof_of_p161_solve_entail_wit_2_3 : p161_solve_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.undef_full out (len + 1)).
  - split_pures.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Hprefix :
        firstn (Z.to_nat (i + 1)) l = firstn (Z.to_nat i) l ++ Znth i l 0 :: nil).
      {
        rewrite (firstn_skipSn 0 (Z.to_nat i) l) at 1.
        2: { rewrite Zlength_correct in H4. lia. }
        rewrite firstn_app.
        assert (Hlen : length (firstn (Z.to_nat i) l) = Z.to_nat i)
          by (rewrite length_firstn, Zlength_correct in H4; lia).
        rewrite firstn_all2 by lia.
        replace (Z.to_nat (i + 1) - length (firstn (Z.to_nat i) l))%nat with 1%nat by lia.
        rewrite skipn_app.
        replace (Z.to_nat i - length (firstn (Z.to_nat i) l))%nat with 0%nat by lia.
        rewrite skipn_all2 by lia.
        simpl. reflexivity.
      }
      assert (Happend :
        forall pref c, contains_letter_list (pref ++ c :: nil) = orb (is_letter_zb c) (contains_letter_list pref)).
      {
        induction pref as [|a pref IH]; intros c; simpl; [reflexivity|].
        rewrite IH, <- orb_assoc. reflexivity.
      }
      unfold contains_letter_prefix.
      rewrite Hprefix, Happend, H8.
      unfold is_letter_zb, is_lower_zb, is_upper_zb.
      rewrite !Z.leb_le by lia.
      rewrite Z.leb_gt by lia.
      simpl. reflexivity.
Qed.

Lemma proof_of_p161_solve_entail_wit_2_4 : p161_solve_entail_wit_2_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.undef_full out (len + 1)).
  - split_pures.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Hprefix :
        firstn (Z.to_nat (i + 1)) l = firstn (Z.to_nat i) l ++ Znth i l 0 :: nil).
      {
        rewrite (firstn_skipSn 0 (Z.to_nat i) l) at 1.
        2: { rewrite Zlength_correct in H3. lia. }
        rewrite firstn_app.
        assert (Hlen : length (firstn (Z.to_nat i) l) = Z.to_nat i)
          by (rewrite length_firstn, Zlength_correct in H3; lia).
        rewrite firstn_all2 by lia.
        replace (Z.to_nat (i + 1) - length (firstn (Z.to_nat i) l))%nat with 1%nat by lia.
        rewrite skipn_app.
        replace (Z.to_nat i - length (firstn (Z.to_nat i) l))%nat with 0%nat by lia.
        rewrite skipn_all2 by lia.
        simpl. reflexivity.
      }
      assert (Happend :
        forall pref c, contains_letter_list (pref ++ c :: nil) = orb (is_letter_zb c) (contains_letter_list pref)).
      {
        induction pref as [|a pref IH]; intros c; simpl; [reflexivity|].
        rewrite IH, <- orb_assoc. reflexivity.
      }
      unfold contains_letter_prefix.
      rewrite Hprefix, Happend, H7.
      unfold is_letter_zb, is_lower_zb, is_upper_zb.
      rewrite Z.leb_gt by lia.
      rewrite !Z.leb_le by lia.
      simpl. destruct contains_letter_list (firstn (Z.to_nat i) l); reflexivity.
Qed.

Lemma proof_of_p161_solve_entail_wit_2_5 : p161_solve_entail_wit_2_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.undef_full out (len + 1)).
  - split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Hprefix :
        firstn (Z.to_nat (i + 1)) l = firstn (Z.to_nat i) l ++ Znth i l 0 :: nil).
      {
        rewrite (firstn_skipSn 0 (Z.to_nat i) l) at 1.
        2: { rewrite Zlength_correct in H2. lia. }
        rewrite firstn_app.
        assert (Hlen : length (firstn (Z.to_nat i) l) = Z.to_nat i)
          by (rewrite length_firstn, Zlength_correct in H2; lia).
        rewrite firstn_all2 by lia.
        replace (Z.to_nat (i + 1) - length (firstn (Z.to_nat i) l))%nat with 1%nat by lia.
        rewrite skipn_app.
        replace (Z.to_nat i - length (firstn (Z.to_nat i) l))%nat with 0%nat by lia.
        rewrite skipn_all2 by lia.
        simpl. reflexivity.
      }
      assert (Happend :
        forall pref c, contains_letter_list (pref ++ c :: nil) = orb (is_letter_zb c) (contains_letter_list pref)).
      {
        induction pref as [|a pref IH]; intros c; simpl; [reflexivity|].
        rewrite IH, <- orb_assoc. reflexivity.
      }
      unfold contains_letter_prefix.
      rewrite Hprefix, Happend, H6.
      unfold is_letter_zb, is_lower_zb, is_upper_zb.
      rewrite !Z.leb_gt by lia.
      simpl. destruct contains_letter_list (firstn (Z.to_nat i) l); reflexivity.
Qed.

Lemma proof_of_p161_solve_entail_wit_3 : p161_solve_entail_wit_3.
Proof.
  pre_process.
  Exists nil.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out 0 nil).
    cancel (CharArray.undef_seg out 0 (len + 1)).
  - split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial.
      assert (Hi : i = len) by lia.
      subst i.
      unfold contains_letter_prefix, contains_letter.
      rewrite firstn_all2 by (rewrite Zlength_correct in H2; lia).
      reflexivity.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite Zlength_nil. reflexivity.
    + dump_pre_spatial. lia.
Qed.

Lemma proof_of_p161_solve_entail_wit_4_1 : p161_solve_entail_wit_4_1.
Proof.
  pre_process.
  Exists (app out_l_2 (cons (signed_last_nbits (Znth i (app l (cons 0 nil)) 0) 8) nil)).
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (i + 1) (app out_l_2 (cons (signed_last_nbits (Znth i (app l (cons 0 nil)) 0) 8) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - split_pures.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil, H11. lia.
    + dump_pre_spatial.
      intros k Hk.
      assert (Hcase : k < i \/ k = i) by lia.
      destruct Hcase as [Hlt | ->].
      * rewrite Znth_app1 by (rewrite H11; lia).
        apply H12. lia.
      * rewrite Znth_app2 by (rewrite H11; lia).
        rewrite Zlength_cons, Zlength_nil.
        replace (i - Zlength out_l_2) with 0 by lia.
        rewrite Znth_0_cons.
        unfold flip_char, is_lower_zb, is_upper_zb.
        assert (Hrange : 0 <= Znth i l 0 <= 127).
        { apply H7. lia. }
        rewrite (signed_last_nbits_eq (Znth i (app l (cons 0 nil)) 0) 8) by lia.
        rewrite Znth_app1 by lia.
        rewrite Z.leb_le by lia.
        rewrite Z.leb_gt by lia.
        rewrite Z.leb_gt by lia.
        simpl. lia.
Qed.

Lemma proof_of_p161_solve_entail_wit_4_2 : p161_solve_entail_wit_4_2.
Proof.
  pre_process.
  Exists (app out_l_2 (cons (Znth i (app l (cons 0 nil)) 0) nil)).
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (i + 1) (app out_l_2 (cons (Znth i (app l (cons 0 nil)) 0) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - split_pures.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil, H10. lia.
    + dump_pre_spatial.
      intros k Hk.
      assert (Hcase : k < i \/ k = i) by lia.
      destruct Hcase as [Hlt | ->].
      * rewrite Znth_app1 by (rewrite H10; lia).
        apply H11. lia.
      * rewrite Znth_app2 by (rewrite H10; lia).
        rewrite Zlength_cons, Zlength_nil.
        replace (i - Zlength out_l_2) with 0 by lia.
        rewrite Znth_0_cons.
        rewrite Znth_app1 by lia.
        unfold flip_char, is_lower_zb, is_upper_zb.
        rewrite Z.leb_gt by lia.
        rewrite Z.leb_le by lia.
        rewrite Z.leb_gt by lia.
        simpl. reflexivity.
Qed.

Lemma proof_of_p161_solve_entail_wit_4_3 : p161_solve_entail_wit_4_3.
Proof.
  pre_process.
  Exists (app out_l_2 (cons (signed_last_nbits (Znth i (app l (cons 0 nil)) 0) 8) nil)).
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (i + 1) (app out_l_2 (cons (signed_last_nbits (Znth i (app l (cons 0 nil)) 0) 8) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - split_pures.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil, H10. lia.
    + dump_pre_spatial.
      intros k Hk.
      assert (Hcase : k < i \/ k = i) by lia.
      destruct Hcase as [Hlt | ->].
      * rewrite Znth_app1 by (rewrite H10; lia).
        apply H11. lia.
      * rewrite Znth_app2 by (rewrite H10; lia).
        rewrite Zlength_cons, Zlength_nil.
        replace (i - Zlength out_l_2) with 0 by lia.
        rewrite Znth_0_cons.
        unfold flip_char, is_lower_zb, is_upper_zb.
        assert (Hrange : 0 <= Znth i l 0 <= 127).
        { apply H6. lia. }
        rewrite (signed_last_nbits_eq (Znth i (app l (cons 0 nil)) 0) 8) by lia.
        rewrite Znth_app1 by lia.
        rewrite Z.leb_gt by lia.
        rewrite Z.leb_gt by lia.
        simpl. lia.
Qed.

Lemma proof_of_p161_solve_entail_wit_4_4 : p161_solve_entail_wit_4_4.
Proof.
  pre_process.
  Exists (app out_l_2 (cons (Znth i (app l (cons 0 nil)) 0 - 32) nil)).
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (i + 1) (app out_l_2 (cons (Znth i (app l (cons 0 nil)) 0 - 32) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - split_pures.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil, H11. lia.
    + dump_pre_spatial.
      intros k Hk.
      assert (Hcase : k < i \/ k = i) by lia.
      destruct Hcase as [Hlt | ->].
      * rewrite Znth_app1 by (rewrite H11; lia).
        apply H12. lia.
      * rewrite Znth_app2 by (rewrite H11; lia).
        rewrite Zlength_cons, Zlength_nil.
        replace (i - Zlength out_l_2) with 0 by lia.
        rewrite Znth_0_cons.
        rewrite Znth_app1 by lia.
        unfold flip_char, is_lower_zb.
        rewrite Z.leb_le by lia.
        rewrite Z.leb_le by lia.
        simpl. reflexivity.
Qed.

Lemma proof_of_p161_solve_entail_wit_4_5 : p161_solve_entail_wit_4_5.
Proof.
  pre_process.
  Exists (app out_l_2 (cons (Znth i (app l (cons 0 nil)) 0 + 32) nil)).
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (i + 1) (app out_l_2 (cons (Znth i (app l (cons 0 nil)) 0 + 32) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - split_pures.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil, H9. lia.
    + dump_pre_spatial.
      intros k Hk.
      assert (Hcase : k < i \/ k = i) by lia.
      destruct Hcase as [Hlt | ->].
      * rewrite Znth_app1 by (rewrite H9; lia).
        apply H10. lia.
      * rewrite Znth_app2 by (rewrite H9; lia).
        rewrite Zlength_cons, Zlength_nil.
        replace (i - Zlength out_l_2) with 0 by lia.
        rewrite Znth_0_cons.
        rewrite Znth_app1 by lia.
        unfold flip_char, is_lower_zb, is_upper_zb.
        rewrite Z.leb_gt by lia.
        rewrite Z.leb_le by lia.
        rewrite Z.leb_le by lia.
        simpl. reflexivity.
Qed.

Lemma proof_of_p161_solve_entail_wit_5 : p161_solve_entail_wit_5.
Proof.
  pre_process.
  Exists nil.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out 0 nil).
    cancel (CharArray.undef_seg out 0 (len + 1)).
  - split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial.
      assert (Hi : i = len) by lia.
      subst i.
      unfold contains_letter_prefix, contains_letter in H5 |- *.
      rewrite firstn_all2 in H5 by (rewrite Zlength_correct in H2; lia).
      exact H5.
    + dump_pre_spatial.
      assert (Hi : i = len) by lia.
      subst i.
      unfold contains_letter_prefix, contains_letter in H5 |- *.
      rewrite firstn_all2 in H5 by (rewrite Zlength_correct in H2; lia).
      destruct (contains_letter_list l); lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite Zlength_nil. reflexivity.
    + dump_pre_spatial. lia.
Qed.

Lemma proof_of_p161_solve_entail_wit_6 : p161_solve_entail_wit_6.
Proof.
  pre_process.
  Exists (app out_l_2 (cons (Znth ((len - 1) - i) l 0) nil)).
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (i + 1) (app out_l_2 (cons (Znth ((len - 1) - i) l 0) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil, H8. lia.
    + dump_pre_spatial.
      intros k Hk.
      assert (Hcase : k < i \/ k = i) by lia.
      destruct Hcase as [Hlt | ->].
      * rewrite Znth_app1 by (rewrite H8; lia).
        apply H9. lia.
      * rewrite Znth_app2 by (rewrite H8; lia).
        rewrite Zlength_cons, Zlength_nil.
        replace (i - Zlength out_l_2) with 0 by lia.
        rewrite Znth_0_cons.
        reflexivity.
Qed.

Lemma proof_of_p161_solve_return_wit_1 : p161_solve_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = len) by lia.
  subst i.
  Exists out_l_2.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (len + 1) (app out_l_2 (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial.
      intros k Hk.
      rewrite H10 in Hk.
      specialize (H11 k Hk).
      rewrite H11.
      exact H4.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial.
      unfold problem_161_spec.
      assert (Hout_rev : out_l_2 = rev l).
      {
        apply (proj2 (list_eq_ext out_l_2 (rev l) 0)).
        split.
        - rewrite Zlength_rev. exact H10.
        - intros k Hk.
          rewrite Znth_rev by lia.
          apply H11. lia.
      }
      subst out_l_2.
      unfold solve_impl, contains_letter.
      rewrite firstn_all2 in H7 by (rewrite Zlength_correct in H2; lia).
      unfold contains_letter in H7.
      destruct (contains_letter_list l); [lia|].
      simpl.
      induction l as [|a l IH]; simpl; auto.
      rewrite map_rev. simpl. reflexivity.
Qed.

Lemma proof_of_p161_solve_return_wit_2 : p161_solve_return_wit_2.
Proof.
  pre_process.
  assert (Hi : i = len) by lia.
  subst i.
  Exists out_l_2.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (len + 1) (app out_l_2 (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial.
      intros k Hk.
      specialize (H11 k Hk).
      rewrite H11.
      unfold flip_char, is_lower_zb, is_upper_zb.
      assert (Hrange : 0 <= Znth k l 0 <= 127) by (apply H3; lia).
      destruct (Z.leb 97 (Znth k l 0) && Z.leb (Znth k l 0) 122) eqn:Hl.
      * apply andb_true_iff in Hl as [Hl1 Hl2].
        apply Z.leb_le in Hl1.
        apply Z.leb_le in Hl2.
        lia.
      * destruct (Z.leb 65 (Znth k l 0) && Z.leb (Znth k l 0) 90) eqn:Hu.
        -- apply andb_true_iff in Hu as [Hu1 Hu2].
           apply Z.leb_le in Hu1.
           apply Z.leb_le in Hu2.
           lia.
        -- exact H4 _ Hk.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial.
      unfold problem_161_spec.
      assert (Hout_map : out_l_2 = map flip_char l).
      {
        apply (proj2 (list_eq_ext out_l_2 (map flip_char l) 0)).
        split.
        - rewrite Zlength_map. exact H10.
        - intros k Hk.
          rewrite Znth_map by lia.
          apply H11. lia.
      }
      subst out_l_2.
      unfold solve_impl, contains_letter in H7 |- *.
      destruct (contains_letter_list l); [|lia].
      simpl.
      induction l as [|a l IH]; simpl; auto.
      unfold change_case, my_uppercase, my_lowercase, ascii_of, flip_char, is_letter_zb, is_lower_zb, is_upper_zb in *.
      rewrite IH. reflexivity.
Qed.
