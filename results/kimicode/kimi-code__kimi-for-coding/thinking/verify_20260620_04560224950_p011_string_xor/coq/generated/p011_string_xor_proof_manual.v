Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.Setoids.Setoid.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260620_04560224950_p011_string_xor Require Import p011_string_xor_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p011_string_xor_entail_wit_1_1 : p011_string_xor_entail_wit_1_1.
Proof.
  pre_process.
  subst retval_3 retval_2.
  assert (na > nb \/ na = nb) as Hcase by lia.
  destruct Hcase as [Hgt | Heq].
  - Left.
    Exists l.
    prop_apply (CharArray.full_Zlength retval (nb + 1) l).
    Intros.
    entailer!.
  - Right.
    subst na.
    Exists l.
    prop_apply (CharArray.full_Zlength retval (nb + 1) l).
    Intros.
    entailer!.
    rewrite Heq.
    cancel.
Qed.

Lemma proof_of_p011_string_xor_entail_wit_1_2 : p011_string_xor_entail_wit_1_2.
Proof.
  pre_process.
  subst retval_3 retval_2.
  Right.
  Exists l.
  prop_apply (CharArray.full_Zlength retval (na + 1) l).
  Intros.
  entailer!.
Qed.

Lemma proof_of_p011_string_xor_entail_wit_2_1 : p011_string_xor_entail_wit_2_1.
Proof.
  pre_process.
  Left.
  Exists (replace_Znth i 48 out_l_2).
  split_pure_spatial.
  - cancel (CharArray.full output (nb + 1) (replace_Znth i 48 out_l_2)).
    cancel (CharArray.full a_pre (na + 1) (l1 ++ 0 :: nil)).
    cancel (CharArray.full b_pre (nb + 1) (l2 ++ 0 :: nil)).
    cancel.
  - prop_apply (CharArray.full_Zlength a_pre (na + 1) (l1 ++ 0 :: nil)).
    Intros.
    prop_apply (CharArray.full_Zlength b_pre (nb + 1) (l2 ++ 0 :: nil)).
    Intros.
    assert (Zlength l1 = na) as Hlen1
      by (rewrite Zlength_app in H10; rewrite Zlength_cons in H10; simpl in H10; lia).
    assert (Zlength l2 = nb) as Hlen2
      by (rewrite Zlength_app in H11; rewrite Zlength_cons in H11; simpl in H11; lia).
    split_pures.
    all: dump_pre_spatial;
         try lia;
         try (rewrite Zlength_replace_Znth; lia).
    intros k Hk.
    destruct (Z.eq_dec k i) as [Hki | Hki].
    + subst k. rewrite Znth_replace_Znth_Same by lia.
      rewrite (app_Znth1 0 l1 (0 :: nil)) in H by lia.
      rewrite (app_Znth1 0 l2 (0 :: nil)) in H by lia.
      left. split; [exact H | reflexivity].
    + assert (0 <= k < i) as Hki2 by lia.
      specialize (H9 k Hki2).
      rewrite Znth_replace_Znth_Diff by lia.
      tauto.
Qed.

Lemma proof_of_p011_string_xor_entail_wit_2_2 : p011_string_xor_entail_wit_2_2.
Proof.
  pre_process.
  Right.
  Exists (replace_Znth i 48 out_l_2).
  split_pure_spatial.
  - cancel (CharArray.full output (na + 1) (replace_Znth i 48 out_l_2)).
    cancel (CharArray.full a_pre (na + 1) (l1 ++ 0 :: nil)).
    cancel (CharArray.full b_pre (nb + 1) (l2 ++ 0 :: nil)).
    cancel.
  - prop_apply (CharArray.full_Zlength a_pre (na + 1) (l1 ++ 0 :: nil)).
    Intros.
    prop_apply (CharArray.full_Zlength b_pre (nb + 1) (l2 ++ 0 :: nil)).
    Intros.
    assert (Zlength l1 = na) as Hlen1
      by (rewrite Zlength_app in H10; rewrite Zlength_cons in H10; simpl in H10; lia).
    assert (Zlength l2 = nb) as Hlen2
      by (rewrite Zlength_app in H11; rewrite Zlength_cons in H11; simpl in H11; lia).
    split_pures.
    all: dump_pre_spatial;
         try lia;
         try (rewrite Zlength_replace_Znth; lia).
    intros k Hk.
    destruct (Z.eq_dec k i) as [Hki | Hki].
    + subst k. rewrite Znth_replace_Znth_Same by lia.
      rewrite (app_Znth1 0 l1 (0 :: nil)) in H by lia.
      rewrite (app_Znth1 0 l2 (0 :: nil)) in H by lia.
      left. split; [exact H | reflexivity].
    + assert (0 <= k < i) as Hki2 by lia.
      specialize (H9 k Hki2).
      rewrite Znth_replace_Znth_Diff by lia.
      tauto.
Qed.

Lemma proof_of_p011_string_xor_entail_wit_2_3 : p011_string_xor_entail_wit_2_3.
Proof.
  pre_process.
  Left.
  Exists (replace_Znth i 49 out_l_2).
  split_pure_spatial.
  - cancel (CharArray.full output (nb + 1) (replace_Znth i 49 out_l_2)).
    cancel (CharArray.full a_pre (na + 1) (l1 ++ 0 :: nil)).
    cancel (CharArray.full b_pre (nb + 1) (l2 ++ 0 :: nil)).
    cancel.
  - prop_apply (CharArray.full_Zlength a_pre (na + 1) (l1 ++ 0 :: nil)).
    Intros.
    prop_apply (CharArray.full_Zlength b_pre (nb + 1) (l2 ++ 0 :: nil)).
    Intros.
    assert (Zlength l1 = na) as Hlen1
      by (rewrite Zlength_app in H10; rewrite Zlength_cons in H10; simpl in H10; lia).
    assert (Zlength l2 = nb) as Hlen2
      by (rewrite Zlength_app in H11; rewrite Zlength_cons in H11; simpl in H11; lia).
    split_pures.
    all: dump_pre_spatial;
         try lia;
         try (rewrite Zlength_replace_Znth; lia).
    intros k Hk.
    destruct (Z.eq_dec k i) as [Hki | Hki].
    + subst k. rewrite Znth_replace_Znth_Same by lia.
      rewrite (app_Znth1 0 l1 (0 :: nil)) in H by lia.
      rewrite (app_Znth1 0 l2 (0 :: nil)) in H by lia.
      right. split; [exact H | reflexivity].
    + assert (0 <= k < i) as Hki2 by lia.
      specialize (H9 k Hki2).
      rewrite Znth_replace_Znth_Diff by lia.
      tauto.
Qed.

Lemma proof_of_p011_string_xor_entail_wit_2_4 : p011_string_xor_entail_wit_2_4.
Proof.
  pre_process.
  Right.
  Exists (replace_Znth i 49 out_l_2).
  split_pure_spatial.
  - cancel (CharArray.full output (na + 1) (replace_Znth i 49 out_l_2)).
    cancel (CharArray.full a_pre (na + 1) (l1 ++ 0 :: nil)).
    cancel (CharArray.full b_pre (nb + 1) (l2 ++ 0 :: nil)).
    cancel.
  - prop_apply (CharArray.full_Zlength a_pre (na + 1) (l1 ++ 0 :: nil)).
    Intros.
    prop_apply (CharArray.full_Zlength b_pre (nb + 1) (l2 ++ 0 :: nil)).
    Intros.
    assert (Zlength l1 = na) as Hlen1
      by (rewrite Zlength_app in H10; rewrite Zlength_cons in H10; simpl in H10; lia).
    assert (Zlength l2 = nb) as Hlen2
      by (rewrite Zlength_app in H11; rewrite Zlength_cons in H11; simpl in H11; lia).
    split_pures.
    all: dump_pre_spatial;
         try lia;
         try (rewrite Zlength_replace_Znth; lia).
    intros k Hk.
    destruct (Z.eq_dec k i) as [Hki | Hki].
    + subst k. rewrite Znth_replace_Znth_Same by lia.
      rewrite (app_Znth1 0 l1 (0 :: nil)) in H by lia.
      rewrite (app_Znth1 0 l2 (0 :: nil)) in H by lia.
      right. split; [exact H | reflexivity].
    + assert (0 <= k < i) as Hki2 by lia.
      specialize (H9 k Hki2).
      rewrite Znth_replace_Znth_Diff by lia.
      tauto.
Qed.

Lemma proof_of_p011_string_xor_return_wit_1 : p011_string_xor_return_wit_1.
Proof.
  pre_process.
  assert (i = na) by lia. subst i.
  Right.
  Exists (sublist 0 na out_l_2) na.
  split_pure_spatial.
  - assert (replace_Znth na 0 out_l_2 = sublist 0 na out_l_2 ++ 0 :: nil).
    { assert (out_l_2 = sublist 0 na out_l_2 ++ Znth na out_l_2 0 :: nil).
      { rewrite <- (sublist_self out_l_2 (na + 1)) at 1 by lia.
        assert (sublist 0 (na + 1) out_l_2 = sublist 0 na out_l_2 ++ sublist na (na + 1) out_l_2).
        { apply sublist_split.
          - lia.
          - rewrite H7. lia. }
        rewrite H.
        rewrite (sublist_single na out_l_2) by lia.
        reflexivity. }
      rewrite H.
      rewrite replace_Znth_app_r.
      + rewrite replace_Znth_nothing.
        * simpl. reflexivity.
        * rewrite Zlength_sublist0; lia.
      + rewrite Zlength_sublist0; lia. }
    replace (replace_Znth na 0 out_l_2) with (sublist 0 na out_l_2 ++ 0 :: nil) by (exact H).
    cancel (CharArray.full output (na + 1) (sublist 0 na out_l_2 ++ 0 :: nil)).
    cancel (CharArray.full a_pre (na + 1) (l1 ++ 0 :: nil)).
    cancel (CharArray.full b_pre (nb + 1) (l2 ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial.
      intros k Hk.
      rewrite Znth_sublist by lia.
      destruct (H8 k Hk) as [Hl | Hl]; try tauto.
      * destruct Hl as [Heq Hv]. left. split; [exact Heq | rewrite Hv; discriminate].
      * destruct Hl as [Hne Hv]. right. split; [exact Hne | rewrite Hv; discriminate].
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      intros k Hk.
      rewrite Znth_sublist by lia.
      apply H8. lia.
Qed.

Lemma proof_of_p011_string_xor_return_wit_2 : p011_string_xor_return_wit_2.
Proof.
  pre_process.
  assert (i = nb) by lia. subst i.
  Left.
  Exists (sublist 0 nb out_l_2) nb.
  split_pure_spatial.
  - assert (replace_Znth nb 0 out_l_2 = sublist 0 nb out_l_2 ++ 0 :: nil).
    { assert (out_l_2 = sublist 0 nb out_l_2 ++ Znth nb out_l_2 0 :: nil).
      { rewrite <- (sublist_self out_l_2 (nb + 1)) at 1 by lia.
        assert (sublist 0 (nb + 1) out_l_2 = sublist 0 nb out_l_2 ++ sublist nb (nb + 1) out_l_2).
        { apply sublist_split.
          - lia.
          - rewrite H7. lia. }
        rewrite H.
        rewrite (sublist_single nb out_l_2) by lia.
        reflexivity. }
      rewrite H.
      rewrite replace_Znth_app_r.
      + rewrite replace_Znth_nothing.
        * simpl. reflexivity.
        * rewrite Zlength_sublist0; lia.
      + rewrite Zlength_sublist0; lia. }
    replace (replace_Znth nb 0 out_l_2) with (sublist 0 nb out_l_2 ++ 0 :: nil) by (exact H).
    cancel (CharArray.full output (nb + 1) (sublist 0 nb out_l_2 ++ 0 :: nil)).
    cancel (CharArray.full a_pre (na + 1) (l1 ++ 0 :: nil)).
    cancel (CharArray.full b_pre (nb + 1) (l2 ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial.
      intros k Hk.
      rewrite Znth_sublist by lia.
      destruct (H8 k Hk) as [Hl | Hl]; try tauto.
      * destruct Hl as [Heq Hv]. left. split; [exact Heq | rewrite Hv; discriminate].
      * destruct Hl as [Hne Hv]. right. split; [exact Hne | rewrite Hv; discriminate].
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      intros k Hk.
      rewrite Znth_sublist by lia.
      apply H8. lia.
Qed.
