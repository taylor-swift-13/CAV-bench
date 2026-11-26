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
From SimpleC.EE.CAV.verify_20260616_00342226664_p093_encode Require Import p093_encode_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p093_encode.
Local Open Scope sac.

Lemma proof_of_p093_encode_entail_wit_1 : p093_encode_entail_wit_1.
Proof.
  pre_process.
  entailer!.
  - entailer!.
    apply CharArray.undef_full_to_undef_seg.
  - apply Zlength_nil.
Qed. 

Lemma proof_of_p093_encode_entail_wit_2_1 : p093_encode_entail_wit_2_1.
Proof.
  pre_process.
  Exists out_l_2.
  split_pure_spatial.
  - cancel (CharArray.full message_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out i out_l_2).
    cancel (CharArray.undef_seg out i (len + 1)).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold encode_char, swap_case, is_vowel.
    assert (Hc : Znth i (app l (cons 0 nil)) 0 = 85) by lia.
    rewrite Hc. reflexivity.
Qed. 

Lemma proof_of_p093_encode_entail_wit_2_2 : p093_encode_entail_wit_2_2.
Proof.
  pre_process.
  Exists out_l_2.
  split_pure_spatial.
  - cancel (CharArray.full message_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out i out_l_2).
    cancel (CharArray.undef_seg out i (len + 1)).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold encode_char, swap_case, is_vowel.
    assert (Hc : Znth i (app l (cons 0 nil)) 0 = 73) by lia.
    rewrite Hc. reflexivity.
Qed. 

Lemma proof_of_p093_encode_entail_wit_2_3 : p093_encode_entail_wit_2_3.
Proof.
  pre_process.
  Exists out_l_2.
  split_pure_spatial.
  - cancel (CharArray.full message_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out i out_l_2).
    cancel (CharArray.undef_seg out i (len + 1)).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold encode_char, swap_case, is_vowel.
    assert (Hc : Znth i (app l (cons 0 nil)) 0 = 65) by lia.
    rewrite Hc. reflexivity.
Qed. 

Lemma proof_of_p093_encode_entail_wit_2_4 : p093_encode_entail_wit_2_4.
Proof.
  pre_process.
  Exists out_l_2.
  split_pure_spatial.
  - cancel (CharArray.full message_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out i out_l_2).
    cancel (CharArray.undef_seg out i (len + 1)).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold encode_char, swap_case, is_vowel.
    assert (Hc : Znth i (app l (cons 0 nil)) 0 = 111) by lia.
    rewrite Hc. reflexivity.
Qed. 

Lemma proof_of_p093_encode_entail_wit_2_5 : p093_encode_entail_wit_2_5.
Proof.
  pre_process.
  Exists out_l_2.
  split_pure_spatial.
  - cancel (CharArray.full message_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out i out_l_2).
    cancel (CharArray.undef_seg out i (len + 1)).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold encode_char, swap_case, is_vowel.
    assert (Hc : Znth i (app l (cons 0 nil)) 0 = 101) by lia.
    rewrite Hc. reflexivity.
Qed. 

Lemma proof_of_p093_encode_entail_wit_2_6 : p093_encode_entail_wit_2_6.
Proof.
  pre_process.
  Exists out_l_2.
  split_pure_spatial.
  - cancel (CharArray.full message_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out i out_l_2).
    cancel (CharArray.undef_seg out i (len + 1)).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold encode_char, swap_case, is_vowel.
    assert (Hc : Znth i (app l (cons 0 nil)) 0 = 97) by lia.
    rewrite Hc. reflexivity.
Qed. 

Lemma proof_of_p093_encode_entail_wit_2_7 : p093_encode_entail_wit_2_7.
Proof.
  pre_process.
  Exists out_l_2.
  split_pure_spatial.
  - cancel (CharArray.full message_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out i out_l_2).
    cancel (CharArray.undef_seg out i (len + 1)).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold encode_char, swap_case, is_vowel.
    assert (Hc : Znth i (app l (cons 0 nil)) 0 = 105) by lia.
    rewrite Hc. reflexivity.
Qed. 

Lemma proof_of_p093_encode_entail_wit_2_8 : p093_encode_entail_wit_2_8.
Proof.
  pre_process.
  Exists out_l_2.
  split_pure_spatial.
  - cancel (CharArray.full message_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out i out_l_2).
    cancel (CharArray.undef_seg out i (len + 1)).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold encode_char, swap_case, is_vowel.
    assert (Hc : Znth i (app l (cons 0 nil)) 0 = 117) by lia.
    rewrite Hc. reflexivity.
Qed. 

Lemma proof_of_p093_encode_entail_wit_2_9 : p093_encode_entail_wit_2_9.
Proof.
  pre_process.
  Exists out_l_2.
  split_pure_spatial.
  - cancel (CharArray.full message_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out i out_l_2).
    cancel (CharArray.undef_seg out i (len + 1)).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold encode_char, swap_case, is_vowel.
    assert (Hc : Znth i (app l (cons 0 nil)) 0 = 69) by lia.
    rewrite Hc. reflexivity.
Qed. 

Lemma proof_of_p093_encode_entail_wit_2_10 : p093_encode_entail_wit_2_10.
Proof.
  pre_process.
  Exists out_l_2.
  split_pure_spatial.
  - cancel (CharArray.full message_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out i out_l_2).
    cancel (CharArray.undef_seg out i (len + 1)).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold encode_char, swap_case, is_vowel.
    assert (Hc : Znth i (app l (cons 0 nil)) 0 = 79) by lia.
    rewrite Hc. reflexivity.
Qed. 

Lemma proof_of_p093_encode_entail_wit_2_11 : p093_encode_entail_wit_2_11.
Proof.
  pre_process.
  Exists out_l_2.
  split_pure_spatial.
  - cancel (CharArray.full message_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out i out_l_2).
    cancel (CharArray.undef_seg out i (len + 1)).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold encode_char, swap_case, is_vowel.
    assert (Hc : 90 < Znth i (app l (cons 0 nil)) 0 < 97) by lia.
    destruct Hc as [Hgt Hlt].
    rewrite Z.leb_gt by lia.
    rewrite Z.leb_gt by lia.
    rewrite Z.eqb_neq by lia.
    rewrite Z.eqb_neq by lia.
    rewrite Z.eqb_neq by lia.
    rewrite Z.eqb_neq by lia.
    rewrite Z.eqb_neq by lia.
    rewrite Z.eqb_neq by lia.
    rewrite Z.eqb_neq by lia.
    rewrite Z.eqb_neq by lia.
    rewrite Z.eqb_neq by lia.
    rewrite Z.eqb_neq by lia.
    reflexivity.
Qed. 

Lemma proof_of_p093_encode_entail_wit_2_12 : p093_encode_entail_wit_2_12.
Proof.
  pre_process.
  exfalso.
  dump_pre_spatial.
  lia.
Qed. 

Lemma proof_of_p093_encode_entail_wit_2_13 : p093_encode_entail_wit_2_13.
Proof.
  pre_process.
  Exists out_l_2.
  split_pure_spatial.
  - cancel (CharArray.full message_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out i out_l_2).
    cancel (CharArray.undef_seg out i (len + 1)).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    assert (Hc : Znth i (app l (cons 0 nil)) 0 = 32) by lia.
    unfold encode_char, swap_case, is_vowel.
    rewrite Hc. reflexivity.
Qed. 

Lemma proof_of_p093_encode_entail_wit_2_14 : p093_encode_entail_wit_2_14.
Proof.
  pre_process.
  Exists out_l_2.
  split_pure_spatial.
  - cancel (CharArray.full message_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out i out_l_2).
    cancel (CharArray.undef_seg out i (len + 1)).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold encode_char, swap_case, is_vowel.
    rewrite Z.leb_gt by lia.
    rewrite Z.leb_le by lia.
    rewrite Z.eqb_neq by lia.
    rewrite Z.eqb_neq by lia.
    rewrite Z.eqb_neq by lia.
    rewrite Z.eqb_neq by lia.
    rewrite Z.eqb_neq by lia.
    rewrite Z.eqb_neq by lia.
    rewrite Z.eqb_neq by lia.
    rewrite Z.eqb_neq by lia.
    rewrite Z.eqb_neq by lia.
    rewrite Z.eqb_neq by lia.
    reflexivity.
Qed. 

Lemma proof_of_p093_encode_entail_wit_2_15 : p093_encode_entail_wit_2_15.
Proof.
  pre_process.
  Exists out_l_2.
  split_pure_spatial.
  - cancel (CharArray.full message_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out i out_l_2).
    cancel (CharArray.undef_seg out i (len + 1)).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold encode_char, swap_case, is_vowel.
    rewrite Z.leb_le by lia.
    rewrite Z.leb_le by lia.
    rewrite Z.eqb_neq by lia.
    rewrite Z.eqb_neq by lia.
    rewrite Z.eqb_neq by lia.
    rewrite Z.eqb_neq by lia.
    rewrite Z.eqb_neq by lia.
    rewrite Z.eqb_neq by lia.
    rewrite Z.eqb_neq by lia.
    rewrite Z.eqb_neq by lia.
    rewrite Z.eqb_neq by lia.
    rewrite Z.eqb_neq by lia.
    reflexivity.
Qed. 

Lemma proof_of_p093_encode_entail_wit_3 : p093_encode_entail_wit_3.
Proof.
  pre_process.
  Exists (app out_l_2 (cons (signed_last_nbits w 8) nil)).
  split_pure_spatial.
  - cancel (CharArray.full message_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (i + 1) (app out_l_2 (cons (signed_last_nbits w 8) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - split_pures.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial.
      rewrite Zlength_app. simpl. lia.
    + dump_pre_spatial.
      intros k Hk.
      assert (Hcase : k < i \/ k = i) by lia.
      destruct Hcase as [Hlt | Heq].
      * rewrite Znth_app1 by lia. apply H10. lia.
      * subst k.
        rewrite Znth_app2 by lia.
        rewrite H9 by lia.
        simpl.
        rewrite signed_last_nbits_eq; try lia.
        rewrite H11.
        assert (Hrange : 0 <= encode_char (Znth i l 0) < 128).
        {
          unfold encode_char, swap_case, is_vowel.
          destruct (Z.leb 97 (Znth i l 0) && Z.leb (Znth i l 0) 122)%bool eqn:Hs;
          destruct (Z.leb 65 (Znth i l 0) && Z.leb (Znth i l 0) 90)%bool eqn:Hu; simpl; lia.
        }
        lia.
    + dump_pre_spatial.
      intros k Hk.
      assert (Hcase : k < i \/ k = i) by lia.
      destruct Hcase as [Hlt | Heq].
      * rewrite Znth_app1 by lia. apply H11. lia.
      * subst k.
        rewrite Znth_app2 by lia.
        rewrite H10 by lia.
        simpl.
        rewrite signed_last_nbits_eq; try lia.
        rewrite H11.
        assert (Hrange : 0 <= encode_char (Znth i l 0) < 128).
        {
          unfold encode_char, swap_case, is_vowel.
          destruct (Z.leb 97 (Znth i l 0) && Z.leb (Znth i l 0) 122)%bool eqn:Hs;
          destruct (Z.leb 65 (Znth i l 0) && Z.leb (Znth i l 0) 90)%bool eqn:Hu; simpl; lia.
        }
        lia.
Qed. 

Lemma proof_of_p093_encode_return_wit_1 : p093_encode_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = len) by lia.
  subst i.
  rewrite (CharArray.undef_seg_empty out (len + 1)).
  Exists out_l_2.
  split_pure_spatial.
  - cancel (CharArray.full message_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (len + 1) (app out_l_2 (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial.
      split.
      * exact H3.
      * intros k Hk. apply H5. lia.
Qed. 
