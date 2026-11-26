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
From SimpleC.EE.CAV.verify_20260623_23542022373_p011_string_xor Require Import p011_string_xor_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p011_string_xor_entail_wit_2_1 : p011_string_xor_entail_wit_2_1.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength retval (na + 1) l).
  Intros_p Hlen.
  Right.
  Exists l (@nil Z).
  split_pure_spatial.
  - change (nil ++ l) with l.
    cancel (CharArray.full retval (na + 1) l).
    cancel (CharArray.full a_pre (na + 1) (l1 ++ 0 :: nil)).
    cancel (CharArray.full b_pre (nb + 1) (l2 ++ 0 :: nil)).
    cancel (((&("n"))) # Int |-> na).
  - pre_process.
Qed.

Lemma proof_of_p011_string_xor_entail_wit_2_2 : p011_string_xor_entail_wit_2_2.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength retval (nb + 1) l).
  Intros_p Hlen.
  Left.
  Exists l (@nil Z).
  split_pure_spatial.
  - change (nil ++ l) with l.
    cancel (CharArray.full retval (nb + 1) l).
    cancel (CharArray.full a_pre (na + 1) (l1 ++ 0 :: nil)).
    cancel (CharArray.full b_pre (nb + 1) (l2 ++ 0 :: nil)).
    cancel (((&("n"))) # Int |-> nb).
  - pre_process.
Qed.

Lemma proof_of_p011_string_xor_entail_wit_3_1 : p011_string_xor_entail_wit_3_1.
Proof.
  pre_process.
  Left.
  Exists (sublist 1 (nb + 1 - i) rest_l_2) (out_l_2 ++ 48 :: nil).
  assert (Harr:
    replace_Znth i 48 (out_l_2 ++ rest_l_2) =
    (out_l_2 ++ 48 :: nil) ++ sublist 1 (nb + 1 - i) rest_l_2).
  {
    rewrite replace_Znth_app_r by lia.
    rewrite replace_Znth_nothing by lia.
    replace (i - Zlength out_l_2) with 0 by lia.
    destruct rest_l_2 as [| r rs].
    - rewrite Zlength_nil in H8. lia.
    - change (replace_Znth 0 48 (r :: rs)) with (48 :: rs).
      rewrite <- app_assoc. simpl.
      f_equal.
      rewrite sublist_cons2.
      2: lia.
      2: rewrite <- H8; lia.
      replace (1 - 1) with 0 by lia.
      replace (nb + 1 - i - 1) with (Zlength rs) by (rewrite Zlength_cons in H8; lia).
      rewrite sublist_self by reflexivity.
      reflexivity.
  }
  rewrite Harr.
  split_pure_spatial.
  - cancel (CharArray.full output (nb + 1) ((out_l_2 ++ 48 :: nil) ++ sublist 1 (nb + 1 - i) rest_l_2)).
    cancel (CharArray.full a_pre (na + 1) (l1 ++ 0 :: nil)).
    cancel (CharArray.full b_pre (nb + 1) (l2 ++ 0 :: nil)).
    cancel (((&("n"))) # Int |-> nb).
  - split_pures; dump_pre_spatial; simpl; try lia; try assumption.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + rewrite Zlength_sublist; lia.
    + intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        apply H12; lia.
      * assert (k = i) by lia. subst k.
        rewrite app_Znth2 by lia.
        replace (i - Zlength out_l_2) with 0 by lia.
        change (Znth 0 (48 :: nil) 0) with 48. lia.
    + intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        apply H13; lia.
      * assert (k = i) by lia. subst k.
        rewrite app_Znth2 by lia.
        replace (i - Zlength out_l_2) with 0 by lia.
        change (Znth 0 (48 :: nil) 0) with 48.
        assert (Heq : Znth i l1 0 = Znth i l2 0).
        {
          assert (Hi_l1 : i < Zlength l1).
          {
            destruct (Z_lt_ge_dec i (Zlength l1)) as [Hlt_l1 | Hge_l1]; [lia |].
            exfalso.
            pose proof (H10 i ltac:(lia)) as Hnz.
            unfold Znth in Hnz.
            rewrite nth_overflow in Hnz by (rewrite Zlength_correct in Hge_l1; lia).
            contradiction.
          }
          assert (Hi_l2 : i < Zlength l2).
          {
            destruct (Z_lt_ge_dec i (Zlength l2)) as [Hlt_l2 | Hge_l2]; [lia |].
            exfalso.
            pose proof (H11 i ltac:(lia)) as Hnz.
            unfold Znth in Hnz.
            rewrite nth_overflow in Hnz by (rewrite Zlength_correct in Hge_l2; lia).
            contradiction.
          }
          rewrite <- (app_Znth1 0 l1 (0 :: nil) i) by lia.
          rewrite <- (app_Znth1 0 l2 (0 :: nil) i) by lia.
          exact H.
        }
        left. split; [exact Heq | reflexivity].
Qed.

Lemma proof_of_p011_string_xor_entail_wit_3_2 : p011_string_xor_entail_wit_3_2.
Proof.
  pre_process.
  Right.
  Exists (sublist 1 (na + 1 - i) rest_l_2) (out_l_2 ++ 48 :: nil).
  assert (Harr:
    replace_Znth i 48 (out_l_2 ++ rest_l_2) =
    (out_l_2 ++ 48 :: nil) ++ sublist 1 (na + 1 - i) rest_l_2).
  {
    rewrite replace_Znth_app_r by lia.
    rewrite replace_Znth_nothing by lia.
    replace (i - Zlength out_l_2) with 0 by lia.
    destruct rest_l_2 as [| r rs].
    - rewrite Zlength_nil in H8. lia.
    - change (replace_Znth 0 48 (r :: rs)) with (48 :: rs).
      rewrite <- app_assoc. simpl.
      f_equal.
      rewrite sublist_cons2.
      2: lia.
      2: rewrite <- H8; lia.
      replace (1 - 1) with 0 by lia.
      replace (na + 1 - i - 1) with (Zlength rs) by (rewrite Zlength_cons in H8; lia).
      rewrite sublist_self by reflexivity.
      reflexivity.
  }
  rewrite Harr.
  split_pure_spatial.
  - cancel (CharArray.full output (na + 1) ((out_l_2 ++ 48 :: nil) ++ sublist 1 (na + 1 - i) rest_l_2)).
    cancel (CharArray.full a_pre (na + 1) (l1 ++ 0 :: nil)).
    cancel (CharArray.full b_pre (nb + 1) (l2 ++ 0 :: nil)).
    cancel (((&("n"))) # Int |-> na).
  - split_pures; dump_pre_spatial; simpl; try lia; try assumption.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + rewrite Zlength_sublist; lia.
    + intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        apply H12; lia.
      * assert (k = i) by lia. subst k.
        rewrite app_Znth2 by lia.
        replace (i - Zlength out_l_2) with 0 by lia.
        change (Znth 0 (48 :: nil) 0) with 48. lia.
    + intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        apply H13; lia.
      * assert (k = i) by lia. subst k.
        rewrite app_Znth2 by lia.
        replace (i - Zlength out_l_2) with 0 by lia.
        change (Znth 0 (48 :: nil) 0) with 48.
        assert (Heq : Znth i l1 0 = Znth i l2 0).
        {
          assert (Hi_l1 : i < Zlength l1).
          {
            destruct (Z_lt_ge_dec i (Zlength l1)) as [Hlt_l1 | Hge_l1]; [lia |].
            exfalso.
            pose proof (H10 i ltac:(lia)) as Hnz.
            unfold Znth in Hnz.
            rewrite nth_overflow in Hnz by (rewrite Zlength_correct in Hge_l1; lia).
            contradiction.
          }
          assert (Hi_l2 : i < Zlength l2).
          {
            destruct (Z_lt_ge_dec i (Zlength l2)) as [Hlt_l2 | Hge_l2]; [lia |].
            exfalso.
            pose proof (H11 i ltac:(lia)) as Hnz.
            unfold Znth in Hnz.
            rewrite nth_overflow in Hnz by (rewrite Zlength_correct in Hge_l2; lia).
            contradiction.
          }
          rewrite <- (app_Znth1 0 l1 (0 :: nil) i) by lia.
          rewrite <- (app_Znth1 0 l2 (0 :: nil) i) by lia.
          exact H.
        }
        left. split; [exact Heq | reflexivity].
Qed.

Lemma proof_of_p011_string_xor_entail_wit_3_3 : p011_string_xor_entail_wit_3_3.
Proof.
  pre_process.
  Left.
  Exists (sublist 1 (nb + 1 - i) rest_l_2) (out_l_2 ++ 49 :: nil).
  assert (Harr:
    replace_Znth i 49 (out_l_2 ++ rest_l_2) =
    (out_l_2 ++ 49 :: nil) ++ sublist 1 (nb + 1 - i) rest_l_2).
  {
    rewrite replace_Znth_app_r by lia.
    rewrite replace_Znth_nothing by lia.
    replace (i - Zlength out_l_2) with 0 by lia.
    destruct rest_l_2 as [| r rs].
    - rewrite Zlength_nil in H8. lia.
    - change (replace_Znth 0 49 (r :: rs)) with (49 :: rs).
      rewrite <- app_assoc. simpl.
      f_equal.
      rewrite sublist_cons2.
      2: lia.
      2: rewrite <- H8; lia.
      replace (1 - 1) with 0 by lia.
      replace (nb + 1 - i - 1) with (Zlength rs) by (rewrite Zlength_cons in H8; lia).
      rewrite sublist_self by reflexivity.
      reflexivity.
  }
  rewrite Harr.
  split_pure_spatial.
  - cancel (CharArray.full output (nb + 1) ((out_l_2 ++ 49 :: nil) ++ sublist 1 (nb + 1 - i) rest_l_2)).
    cancel (CharArray.full a_pre (na + 1) (l1 ++ 0 :: nil)).
    cancel (CharArray.full b_pre (nb + 1) (l2 ++ 0 :: nil)).
    cancel (((&("n"))) # Int |-> nb).
  - split_pures; dump_pre_spatial; simpl; try lia; try assumption.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + rewrite Zlength_sublist; lia.
    + intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        apply H12; lia.
      * assert (k = i) by lia. subst k.
        rewrite app_Znth2 by lia.
        replace (i - Zlength out_l_2) with 0 by lia.
        change (Znth 0 (49 :: nil) 0) with 49. lia.
    + intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        apply H13; lia.
      * assert (k = i) by lia. subst k.
        rewrite app_Znth2 by lia.
        replace (i - Zlength out_l_2) with 0 by lia.
        change (Znth 0 (49 :: nil) 0) with 49.
        assert (Hneq : Znth i l1 0 <> Znth i l2 0).
        {
          assert (Hi_l1 : i < Zlength l1).
          {
            destruct (Z_lt_ge_dec i (Zlength l1)) as [Hlt_l1 | Hge_l1]; [lia |].
            exfalso.
            pose proof (H10 i ltac:(lia)) as Hnz.
            unfold Znth in Hnz.
            rewrite nth_overflow in Hnz by (rewrite Zlength_correct in Hge_l1; lia).
            contradiction.
          }
          assert (Hi_l2 : i < Zlength l2).
          {
            destruct (Z_lt_ge_dec i (Zlength l2)) as [Hlt_l2 | Hge_l2]; [lia |].
            exfalso.
            pose proof (H11 i ltac:(lia)) as Hnz.
            unfold Znth in Hnz.
            rewrite nth_overflow in Hnz by (rewrite Zlength_correct in Hge_l2; lia).
            contradiction.
          }
          intro Heq.
          apply H.
          rewrite app_Znth1 by lia.
          rewrite app_Znth1 by lia.
          exact Heq.
        }
        right. split; [exact Hneq | reflexivity].
Qed.

Lemma proof_of_p011_string_xor_entail_wit_3_4 : p011_string_xor_entail_wit_3_4.
Proof.
  pre_process.
  Right.
  Exists (sublist 1 (na + 1 - i) rest_l_2) (out_l_2 ++ 49 :: nil).
  assert (Harr:
    replace_Znth i 49 (out_l_2 ++ rest_l_2) =
    (out_l_2 ++ 49 :: nil) ++ sublist 1 (na + 1 - i) rest_l_2).
  {
    rewrite replace_Znth_app_r by lia.
    rewrite replace_Znth_nothing by lia.
    replace (i - Zlength out_l_2) with 0 by lia.
    destruct rest_l_2 as [| r rs].
    - rewrite Zlength_nil in H8. lia.
    - change (replace_Znth 0 49 (r :: rs)) with (49 :: rs).
      rewrite <- app_assoc. simpl.
      f_equal.
      rewrite sublist_cons2.
      2: lia.
      2: rewrite <- H8; lia.
      replace (1 - 1) with 0 by lia.
      replace (na + 1 - i - 1) with (Zlength rs) by (rewrite Zlength_cons in H8; lia).
      rewrite sublist_self by reflexivity.
      reflexivity.
  }
  rewrite Harr.
  split_pure_spatial.
  - cancel (CharArray.full output (na + 1) ((out_l_2 ++ 49 :: nil) ++ sublist 1 (na + 1 - i) rest_l_2)).
    cancel (CharArray.full a_pre (na + 1) (l1 ++ 0 :: nil)).
    cancel (CharArray.full b_pre (nb + 1) (l2 ++ 0 :: nil)).
    cancel (((&("n"))) # Int |-> na).
  - split_pures; dump_pre_spatial; simpl; try lia; try assumption.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + rewrite Zlength_sublist; lia.
    + intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        apply H12; lia.
      * assert (k = i) by lia. subst k.
        rewrite app_Znth2 by lia.
        replace (i - Zlength out_l_2) with 0 by lia.
        change (Znth 0 (49 :: nil) 0) with 49. lia.
    + intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * rewrite app_Znth1 by lia.
        apply H13; lia.
      * assert (k = i) by lia. subst k.
        rewrite app_Znth2 by lia.
        replace (i - Zlength out_l_2) with 0 by lia.
        change (Znth 0 (49 :: nil) 0) with 49.
        assert (Hneq : Znth i l1 0 <> Znth i l2 0).
        {
          assert (Hi_l1 : i < Zlength l1).
          {
            destruct (Z_lt_ge_dec i (Zlength l1)) as [Hlt_l1 | Hge_l1]; [lia |].
            exfalso.
            pose proof (H10 i ltac:(lia)) as Hnz.
            unfold Znth in Hnz.
            rewrite nth_overflow in Hnz by (rewrite Zlength_correct in Hge_l1; lia).
            contradiction.
          }
          assert (Hi_l2 : i < Zlength l2).
          {
            destruct (Z_lt_ge_dec i (Zlength l2)) as [Hlt_l2 | Hge_l2]; [lia |].
            exfalso.
            pose proof (H11 i ltac:(lia)) as Hnz.
            unfold Znth in Hnz.
            rewrite nth_overflow in Hnz by (rewrite Zlength_correct in Hge_l2; lia).
            contradiction.
          }
          intro Heq.
          apply H.
          rewrite app_Znth1 by lia.
          rewrite app_Znth1 by lia.
          exact Heq.
        }
        right. split; [exact Hneq | reflexivity].
Qed.

Lemma proof_of_p011_string_xor_entail_wit_4_1 : p011_string_xor_entail_wit_4_1.
Proof.
  pre_process.
  assert (Hi : i = na) by lia.
  subst i.
  Right.
  Exists out_l_2.
  assert (Harr:
    replace_Znth na 0 (out_l_2 ++ rest_l) = out_l_2 ++ 0 :: nil).
  {
    rewrite replace_Znth_app_r by lia.
    rewrite replace_Znth_nothing by lia.
    replace (na - Zlength out_l_2) with 0 by lia.
    destruct rest_l as [| r rs].
    - rewrite Zlength_nil in H7. lia.
    - change (replace_Znth 0 0 (r :: rs)) with (0 :: rs).
      f_equal.
      f_equal.
      assert (Hrs_nil : Zlength rs = 0) by (rewrite Zlength_cons in H7; lia).
      apply Zlength_nil_inv in Hrs_nil.
      exact Hrs_nil.
  }
  rewrite Harr.
  split_pure_spatial.
  - cancel (CharArray.full output (na + 1) (out_l_2 ++ 0 :: nil)).
    cancel (CharArray.full a_pre (na + 1) (l1 ++ 0 :: nil)).
    cancel (CharArray.full b_pre (nb + 1) (l2 ++ 0 :: nil)).
    cancel (((&("n"))) # Int |-> na).
  - split_pures; dump_pre_spatial; simpl; try lia; try assumption.
    + intros k Hk. apply H11. lia.
    + intros k Hk. apply H12. lia.
Qed.

Lemma proof_of_p011_string_xor_entail_wit_4_2 : p011_string_xor_entail_wit_4_2.
Proof.
  pre_process.
  assert (Hi : i = nb) by lia.
  subst i.
  assert (Harr:
    replace_Znth nb 0 (out_l_2 ++ rest_l) = out_l_2 ++ 0 :: nil).
  {
    rewrite replace_Znth_app_r by lia.
    rewrite replace_Znth_nothing by lia.
    replace (nb - Zlength out_l_2) with 0 by lia.
    destruct rest_l as [| r rs].
    - rewrite Zlength_nil in H7. lia.
    - change (replace_Znth 0 0 (r :: rs)) with (0 :: rs).
      f_equal.
      f_equal.
      assert (Hrs_nil : Zlength rs = 0) by (rewrite Zlength_cons in H7; lia).
      apply Zlength_nil_inv in Hrs_nil.
      exact Hrs_nil.
  }
  rewrite Harr.
  destruct (Z_lt_ge_dec nb na) as [Hlt | Hge].
  - Left.
    Exists out_l_2.
    split_pure_spatial.
    + cancel (CharArray.full output (nb + 1) (out_l_2 ++ 0 :: nil)).
      cancel (CharArray.full a_pre (na + 1) (l1 ++ 0 :: nil)).
      cancel (CharArray.full b_pre (nb + 1) (l2 ++ 0 :: nil)).
      cancel (((&("n"))) # Int |-> nb).
    + split_pures; dump_pre_spatial; simpl; try lia; try assumption.
      * intros k Hk. apply H11. lia.
      * intros k Hk. apply H12. lia.
  - assert (Hneq : nb = na) by lia.
    subst na.
    Right.
    Exists out_l_2.
    split_pure_spatial.
    + cancel (CharArray.full output (nb + 1) (out_l_2 ++ 0 :: nil)).
      cancel (CharArray.full a_pre (nb + 1) (l1 ++ 0 :: nil)).
      cancel (CharArray.full b_pre (nb + 1) (l2 ++ 0 :: nil)).
      cancel (((&("n"))) # Int |-> nb).
    + split_pures; dump_pre_spatial; simpl; try lia; try assumption.
      * intros k Hk. apply H11. lia.
      * intros k Hk. apply H12. lia.
Qed.
