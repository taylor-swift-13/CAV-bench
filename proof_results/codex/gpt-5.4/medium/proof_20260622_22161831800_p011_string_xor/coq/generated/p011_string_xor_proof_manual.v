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
From SimpleC.EE.CAV.proof_20260622_22161831800_p011_string_xor Require Import p011_string_xor_goal.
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
  subst retval_2 retval_3.
  Right.
  Exists (nil : list Z).
  sep_apply_l_atomic (CharArray.full_split_to_full retval 0 (na + 1) l).
  { split; lia. }
  split_pure_spatial.
  - change (sublist 0 0 l) with (@nil Z).
    cancel (CharArray.full retval 0 nil).
    cancel (CharArray.full a_pre (na + 1) (app l1 (cons 0 nil))).
    cancel (CharArray.full b_pre (nb + 1) (app l2 (cons 0 nil))).
    cancel (&( "n") # Int |-> na).
    cancel (&( "n1") # Int |-> na).
    cancel (&( "n2") # Int |-> nb).
    replace (retval + 0 * sizeof ( CHAR )) with retval by lia.
    replace (na + 1 - 0) with (na + 1) by lia.
    sep_apply_l_atomic (CharArray.full_to_undef_full retval (na + 1) (sublist 0 (na + 1) l)).
    sep_apply_l_atomic (CharArray.undef_full_to_undef_seg retval (na + 1)).
    cancel (CharArray.undef_seg retval 0 (na + 1)).
  - split_pures.
    + dump_pre_spatial. exact H13.
    + dump_pre_spatial. exact H14.
    + dump_pre_spatial. exact H15.
    + dump_pre_spatial. exact H16.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. intros. lia.
Qed.

Lemma proof_of_p011_string_xor_entail_wit_2_2 : p011_string_xor_entail_wit_2_2.
Proof.
  pre_process.
  subst retval_2 retval_3.
  destruct (Z_lt_ge_dec nb na) as [Hlt | Hge].
  - Left.
    Exists (nil : list Z).
    sep_apply_l_atomic (CharArray.full_split_to_full retval 0 (nb + 1) l).
    { split; lia. }
    split_pure_spatial.
    + change (sublist 0 0 l) with (@nil Z).
      cancel (CharArray.full retval 0 nil).
      cancel (CharArray.full a_pre (na + 1) (app l1 (cons 0 nil))).
      cancel (CharArray.full b_pre (nb + 1) (app l2 (cons 0 nil))).
      cancel (&( "n") # Int |-> nb).
      cancel (&( "n1") # Int |-> na).
      cancel (&( "n2") # Int |-> nb).
      replace (retval + 0 * sizeof ( CHAR )) with retval by lia.
      replace (nb + 1 - 0) with (nb + 1) by lia.
      sep_apply_l_atomic (CharArray.full_to_undef_full retval (nb + 1) (sublist 0 (nb + 1) l)).
      sep_apply_l_atomic (CharArray.undef_full_to_undef_seg retval (nb + 1)).
      cancel (CharArray.undef_seg retval 0 (nb + 1)).
    + split_pures.
      * dump_pre_spatial. exact H13.
      * dump_pre_spatial. exact H14.
      * dump_pre_spatial. exact H15.
      * dump_pre_spatial. exact H16.
      * dump_pre_spatial. exact Hlt.
      * dump_pre_spatial. lia.
      * dump_pre_spatial. lia.
      * dump_pre_spatial. lia.
      * dump_pre_spatial. lia.
      * dump_pre_spatial. reflexivity.
      * dump_pre_spatial. intros. lia.
  - assert (Heq : na = nb) by lia.
    subst nb.
    replace (Zlength l2) with na in * by lia.
    Right.
    Exists (nil : list Z).
    sep_apply_l_atomic (CharArray.full_split_to_full retval 0 (na + 1) l).
    { split; lia. }
    split_pure_spatial.
    + change (sublist 0 0 l) with (@nil Z).
      cancel (CharArray.full retval 0 nil).
      cancel (CharArray.full a_pre (na + 1) (app l1 (cons 0 nil))).
      cancel (CharArray.full b_pre (na + 1) (app l2 (cons 0 nil))).
      cancel (&( "n") # Int |-> na).
      cancel (&( "n1") # Int |-> na).
      cancel (&( "n2") # Int |-> na).
      replace (retval + 0 * sizeof ( CHAR )) with retval by lia.
      replace (na + 1 - 0) with (na + 1) by lia.
      sep_apply_l_atomic (CharArray.full_to_undef_full retval (na + 1) (sublist 0 (na + 1) l)).
      sep_apply_l_atomic (CharArray.undef_full_to_undef_seg retval (na + 1)).
      cancel (CharArray.undef_seg retval 0 (na + 1)).
    + split_pures.
      * dump_pre_spatial. exact H13.
      * dump_pre_spatial. reflexivity.
      * dump_pre_spatial. exact H15.
      * dump_pre_spatial. exact H16.
      * dump_pre_spatial. lia.
      * dump_pre_spatial. lia.
      * dump_pre_spatial. lia.
      * dump_pre_spatial. lia.
      * dump_pre_spatial. lia.
      * dump_pre_spatial. reflexivity.
      * dump_pre_spatial. intros. lia.
Qed.

Lemma proof_of_p011_string_xor_entail_wit_3_1 : p011_string_xor_entail_wit_3_1.
Proof.
  pre_process.
  Left.
  Exists (out_l_2 ++ 48 :: nil).
  split_pure_spatial.
  - cancel (CharArray.full output (i + 1) (out_l_2 ++ 48 :: nil)).
    cancel (CharArray.undef_seg output (i + 1) (nb + 1)).
    cancel (CharArray.full a_pre (na + 1) (app l1 (cons 0 nil))).
    cancel (CharArray.full b_pre (nb + 1) (app l2 (cons 0 nil))).
    cancel (&( "n") # Int |-> nb).
  - split_pures.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial. exact H11.
    + dump_pre_spatial. rewrite Zlength_app, H12, Zlength_cons, Zlength_nil. lia.
    + dump_pre_spatial.
      intros k Hk.
      assert (k < i \/ k = i) by lia.
      destruct H14 as [Hlt | Heq].
      * specialize (H13 k). assert (Hki : 0 <= k < i) by lia. specialize (H13 Hki).
        destruct H13 as [[Heq Hout] | [Hneq Hout]].
        -- left. split; [exact Heq |].
           rewrite app_Znth1; try (rewrite H12; lia). exact Hout.
        -- right. split; [exact Hneq |].
           rewrite app_Znth1; try (rewrite H12; lia). exact Hout.
      * left. split.
        -- subst k.
           rewrite app_Znth1 in H; try (rewrite H3; lia).
           rewrite app_Znth1 in H; try (rewrite H4; lia).
           exact H.
        -- subst k.
           rewrite app_Znth2; try (rewrite H12; lia).
           rewrite H12. simpl. replace (i - i) with 0 by lia. reflexivity.
Qed.

Lemma proof_of_p011_string_xor_entail_wit_3_2 : p011_string_xor_entail_wit_3_2.
Proof.
  pre_process.
  Right.
  Exists (out_l_2 ++ 48 :: nil).
  split_pure_spatial.
  - cancel (CharArray.full output (i + 1) (out_l_2 ++ 48 :: nil)).
    cancel (CharArray.undef_seg output (i + 1) (na + 1)).
    cancel (CharArray.full a_pre (na + 1) (app l1 (cons 0 nil))).
    cancel (CharArray.full b_pre (nb + 1) (app l2 (cons 0 nil))).
    cancel (&( "n") # Int |-> na).
  - split_pures.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial. exact H11.
    + dump_pre_spatial. rewrite Zlength_app, H12, Zlength_cons, Zlength_nil. lia.
    + dump_pre_spatial.
      intros k Hk.
      assert (k < i \/ k = i) by lia.
      destruct H14 as [Hlt | Heq].
      * specialize (H13 k). assert (Hki : 0 <= k < i) by lia. specialize (H13 Hki).
        destruct H13 as [[Heq Hout] | [Hneq Hout]].
        -- left. split; [exact Heq |].
           rewrite app_Znth1; try (rewrite H12; lia). exact Hout.
        -- right. split; [exact Hneq |].
           rewrite app_Znth1; try (rewrite H12; lia). exact Hout.
      * left. split.
        -- subst k.
           rewrite app_Znth1 in H; try (rewrite H3; lia).
           rewrite app_Znth1 in H; try (rewrite H4; lia).
           exact H.
        -- subst k.
           rewrite app_Znth2; try (rewrite H12; lia).
           rewrite H12. simpl. replace (i - i) with 0 by lia. reflexivity.
Qed.

Lemma proof_of_p011_string_xor_entail_wit_3_3 : p011_string_xor_entail_wit_3_3.
Proof.
  pre_process.
  Left.
  Exists (out_l_2 ++ 49 :: nil).
  split_pure_spatial.
  - cancel (CharArray.full output (i + 1) (out_l_2 ++ 49 :: nil)).
    cancel (CharArray.undef_seg output (i + 1) (nb + 1)).
    cancel (CharArray.full a_pre (na + 1) (app l1 (cons 0 nil))).
    cancel (CharArray.full b_pre (nb + 1) (app l2 (cons 0 nil))).
    cancel (&( "n") # Int |-> nb).
  - split_pures.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial. exact H11.
    + dump_pre_spatial. rewrite Zlength_app, H12, Zlength_cons, Zlength_nil. lia.
    + dump_pre_spatial.
      intros k Hk.
      assert (k < i \/ k = i) by lia.
      destruct H14 as [Hlt | Heq].
      * specialize (H13 k). assert (Hki : 0 <= k < i) by lia. specialize (H13 Hki).
        destruct H13 as [[Heq Hout] | [Hneq Hout]].
        -- left. split; [exact Heq |].
           rewrite app_Znth1; try (rewrite H12; lia). exact Hout.
        -- right. split; [exact Hneq |].
           rewrite app_Znth1; try (rewrite H12; lia). exact Hout.
      * right. split.
        -- subst k.
           rewrite app_Znth1 in H; try (rewrite H3; lia).
           rewrite app_Znth1 in H; try (rewrite H4; lia).
           exact H.
        -- subst k.
           rewrite app_Znth2; try (rewrite H12; lia).
           rewrite H12. simpl. replace (i - i) with 0 by lia. reflexivity.
Qed.

Lemma proof_of_p011_string_xor_entail_wit_3_4 : p011_string_xor_entail_wit_3_4.
Proof.
  pre_process.
  Right.
  Exists (out_l_2 ++ 49 :: nil).
  split_pure_spatial.
  - cancel (CharArray.full output (i + 1) (out_l_2 ++ 49 :: nil)).
    cancel (CharArray.undef_seg output (i + 1) (na + 1)).
    cancel (CharArray.full a_pre (na + 1) (app l1 (cons 0 nil))).
    cancel (CharArray.full b_pre (nb + 1) (app l2 (cons 0 nil))).
    cancel (&( "n") # Int |-> na).
  - split_pures.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial. exact H11.
    + dump_pre_spatial. rewrite Zlength_app, H12, Zlength_cons, Zlength_nil. lia.
    + dump_pre_spatial.
      intros k Hk.
      assert (k < i \/ k = i) by lia.
      destruct H14 as [Hlt | Heq].
      * specialize (H13 k). assert (Hki : 0 <= k < i) by lia. specialize (H13 Hki).
        destruct H13 as [[Heq Hout] | [Hneq Hout]].
        -- left. split; [exact Heq |].
           rewrite app_Znth1; try (rewrite H12; lia). exact Hout.
        -- right. split; [exact Hneq |].
           rewrite app_Znth1; try (rewrite H12; lia). exact Hout.
      * right. split.
        -- subst k.
           rewrite app_Znth1 in H; try (rewrite H3; lia).
           rewrite app_Znth1 in H; try (rewrite H4; lia).
           exact H.
        -- subst k.
           rewrite app_Znth2; try (rewrite H12; lia).
           rewrite H12. simpl. replace (i - i) with 0 by lia. reflexivity.
Qed.

Lemma proof_of_p011_string_xor_return_wit_1 : p011_string_xor_return_wit_1.
Proof.
  pre_process.
  Right.
  Exists out_l_2.
  Exists na.
  assert (Hi : i = na) by lia.
  subst i.
  rewrite (CharArray.undef_seg_empty output (na + 1)).
  asrt_simpl.
  assert (Houtlen : Zlength out_l_2 = na) by lia.
  rewrite Houtlen in H12.
  rewrite Houtlen.
  split_pure_spatial.
  - cancel (CharArray.full output (na + 1) (out_l_2 ++ 0 :: nil)).
    cancel (CharArray.full a_pre (na + 1) (app l1 (cons 0 nil))).
    cancel (CharArray.full b_pre (nb + 1) (app l2 (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial.
      intros k Hk.
      specialize (H12 k). assert (Hki : 0 <= k < na) by lia. specialize (H12 Hki).
      destruct H12 as [[_ Hout] | [_ Hout]]; lia.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      intros k Hk.
      specialize (H12 k). assert (Hki : 0 <= k < na) by lia. specialize (H12 Hki).
      exact H12.
Qed.

Lemma proof_of_p011_string_xor_return_wit_2 : p011_string_xor_return_wit_2.
Proof.
  pre_process.
  Left.
  Exists out_l_2.
  Exists nb.
  assert (Hi : i = nb) by lia.
  subst i.
  rewrite (CharArray.undef_seg_empty output (nb + 1)).
  asrt_simpl.
  assert (Houtlen : Zlength out_l_2 = nb) by lia.
  rewrite Houtlen in H12.
  rewrite Houtlen.
  split_pure_spatial.
  - cancel (CharArray.full output (nb + 1) (out_l_2 ++ 0 :: nil)).
    cancel (CharArray.full a_pre (na + 1) (app l1 (cons 0 nil))).
    cancel (CharArray.full b_pre (nb + 1) (app l2 (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial.
      intros k Hk.
      specialize (H12 k). assert (Hki : 0 <= k < nb) by lia. specialize (H12 Hki).
      destruct H12 as [[_ Hout] | [_ Hout]]; lia.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      intros k Hk.
      specialize (H12 k). assert (Hki : 0 <= k < nb) by lia. specialize (H12 Hki).
      exact H12.
Qed.
