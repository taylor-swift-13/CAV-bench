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
From SimpleC.EE.CAV.verify_20260620_16124928096_p089_encrypt Require Import p089_encrypt_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p089_encrypt.
Local Open Scope sac.

Lemma proof_of_p089_encrypt_safety_wit_4 : p089_encrypt_safety_wit_4.
Proof.
  pre_process.
  split_pures; dump_pre_spatial; rewrite app_Znth1 by lia;
    assert (0 <= Znth i l 0 < 256) by (apply H6; lia);
    destruct (Z_le_gt_dec 0 (Znth i l 0 + 4 - 97)) as [Hpos | Hneg].
  - pose proof (Z.rem_bound_pos (Znth i l 0 + 4 - 97) 26 Hpos ltac:(lia)) as Hrem; lia.
  - pose proof (Z.rem_bound_pos_neg (Znth i l 0 + 4 - 97) 26 ltac:(lia) ltac:(lia)) as Hrem; lia.
  - pose proof (Z.rem_bound_pos (Znth i l 0 + 4 - 97) 26 Hpos ltac:(lia)) as Hrem; lia.
  - pose proof (Z.rem_bound_pos_neg (Znth i l 0 + 4 - 97) 26 ltac:(lia) ltac:(lia)) as Hrem; lia.
Qed. 

Lemma proof_of_p089_encrypt_safety_wit_6 : p089_encrypt_safety_wit_6.
Proof.
  pre_process.
  split_pures; dump_pre_spatial; rewrite app_Znth1 by lia;
    assert (0 <= Znth i l 0 < 256) by (apply H6; lia); lia.
Qed. 

Lemma proof_of_p089_encrypt_safety_wit_7 : p089_encrypt_safety_wit_7.
Proof.
  pre_process.
  split_pures; dump_pre_spatial; rewrite app_Znth1 by lia;
    assert (0 <= Znth i l 0 < 256) by (apply H6; lia); lia.
Qed. 

Lemma proof_of_p089_encrypt_entail_wit_1 : p089_encrypt_entail_wit_1.
Proof.
  pre_process.
  subst retval_2.
  Exists (@nil Z).
  split_pure_spatial.
  - sep_apply_l_atomic (CharArray.undef_full_to_undef_seg retval (len + 1)).
    rewrite CharArray.seg_empty.
    cancel.
    split_pure_spatial.
    + cancel.
    + dump_pre_spatial. reflexivity.
  - split_pures; dump_pre_spatial; try lia; try reflexivity; try assumption.
    unfold problem_89_spec. simpl. constructor.
Qed. 

Lemma proof_of_p089_encrypt_entail_wit_2 : p089_encrypt_entail_wit_2.
Proof.
  pre_process.
  assert (Hmap_string:
            forall xs,
              string_bridge.list_ascii_of_string (string_bridge.string_of_list xs) =
              List.map string_bridge.ascii_of xs).
  {
    induction xs; simpl; congruence.
  }
  assert (Hlower_Znth:
            forall xs j,
              problem_89_pre xs ->
              string_bridge.ascii_range xs ->
              0 <= j < Zlength xs ->
              97 <= Znth j xs 0 <= 122).
  {
    induction xs as [|a tl IH]; intros j Hpre Har Hj.
    - rewrite Zlength_nil in Hj; lia.
    - simpl in Hpre. destruct Hpre as [Ha Htl].
      destruct (Z.eq_dec j 0) as [-> | Hjne].
      + rewrite Znth0_cons.
        assert (Ha_range : 0 <= a < 256).
        {
          specialize (Har 0).
          rewrite Zlength_cons in Har.
          rewrite Znth0_cons in Har.
          apply Har.
          pose proof (Zlength_nonneg tl); lia.
        }
        unfold is_lowercase_ascii in Ha.
        unfold string_bridge.ascii_of in Ha.
        rewrite nat_ascii_embedding in Ha by lia.
        change (nat_of_ascii "a") with 97%nat in Ha.
        change (nat_of_ascii "z") with 122%nat in Ha.
        lia.
      + rewrite Znth_cons by lia.
        apply IH.
        * exact Htl.
        * intros k Hk.
          specialize (Har (k + 1)).
          rewrite Zlength_cons in Har.
          rewrite Znth_cons in Har by lia.
          replace (k + 1 - 1) with k in Har by lia.
          apply Har.
          pose proof (Zlength_nonneg tl); lia.
        * rewrite Zlength_cons in Hj. lia.
  }
  assert (Hchar_rel:
            forall c,
              97 <= c <= 122 ->
              char_relation (string_bridge.ascii_of c) (string_bridge.ascii_of (encrypt_char c))).
  {
    intros c Hc.
    assert (c = 97 \/ c = 98 \/ c = 99 \/ c = 100 \/ c = 101 \/
            c = 102 \/ c = 103 \/ c = 104 \/ c = 105 \/ c = 106 \/
            c = 107 \/ c = 108 \/ c = 109 \/ c = 110 \/ c = 111 \/
            c = 112 \/ c = 113 \/ c = 114 \/ c = 115 \/ c = 116 \/
            c = 117 \/ c = 118 \/ c = 119 \/ c = 120 \/ c = 121 \/
            c = 122) by lia.
    repeat match goal with
           | H : _ \/ _ |- _ => destruct H as [-> | H]
           | H : _ = _ |- _ => rewrite H; clear H
           end; reflexivity.
  }
  assert (Henc_range : 97 <= encrypt_char (Znth i l 0) <= 122).
  {
    unfold encrypt_char.
    pose proof (Hlower_Znth l i H6 H7 ltac:(lia)) as Hlow.
    pose proof (Z.rem_bound_pos (Znth i l 0 + 4 - 97) 26 ltac:(lia) ltac:(lia)) as Hrem.
    lia.
  }
  assert (Hsigned :
            signed_last_nbits ((Znth i (l ++ 0 :: nil) 0 + 4 - 97) % 26 + 97) 8 =
            encrypt_char (Znth i l 0)).
  {
    rewrite app_Znth1 by lia.
    unfold encrypt_char in Henc_range |- *.
    rewrite signed_last_nbits_eq; lia.
  }
  Exists (out_l_2 ++ encrypt_char (Znth i l 0) :: nil).
  split_pure_spatial.
  - rewrite Hsigned.
    cancel.
    cancel.
  - split_pures; dump_pre_spatial; try lia; try reflexivity; try assumption.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + unfold problem_89_spec in *.
      repeat rewrite Hmap_string in *.
      rewrite (sublist_split 0 (i + 1) i l) by lia.
      rewrite (sublist_single 0 i l) by lia.
      repeat rewrite map_app. simpl.
      apply Forall2_app; [exact H10 |].
      constructor; [apply Hchar_rel; apply Hlower_Znth; auto; lia | constructor].
    + intros k Hk.
      destruct (Z_lt_ge_dec k i) as [Hki | Hki].
      * rewrite app_Znth1 by lia.
        apply H11; lia.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        rewrite H9.
        replace (i - i) with 0 by lia.
        rewrite Znth0_cons.
        reflexivity.
    + intros k Hk.
      destruct (Z_lt_ge_dec k i) as [Hki | Hki].
      * rewrite app_Znth1 by lia.
        apply H12; lia.
      * assert (k = i) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        rewrite H9.
        replace (i - i) with 0 by lia.
        rewrite Znth0_cons.
        pose proof Henc_range; lia.
Qed. 

Lemma proof_of_p089_encrypt_return_wit_1 : p089_encrypt_return_wit_1.
Proof.
  pre_process.
  assert (i = len) by lia.
  subst i.
  Exists out_l_2.
  split_pure_spatial.
  - rewrite H13.
    sep_apply_l_atomic (CharArray.seg_to_full out 0 (len + 1) (out_l_2 ++ 0 :: nil)).
    replace (out + 0 * sizeof (CHAR)) with out by lia.
    replace (len + 1 - 0) with (len + 1) by lia.
    rewrite CharArray.undef_seg_empty.
    elim_emp.
    cancel.
  - split_pures; dump_pre_spatial; try lia; try reflexivity; try assumption.
    + intros k Hk. apply H12. lia.
    + replace l with (sublist 0 (Zlength out_l_2) l).
      * exact H10.
      * rewrite (sublist_self l (Zlength out_l_2)) by lia.
        reflexivity.
Qed. 
