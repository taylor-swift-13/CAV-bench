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
From SimpleC.EE.CAV.proof_20260623_22515211504_p051_remove_vowels Require Import p051_remove_vowels_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p051_remove_vowels.
Require Import string_bridge.
Local Open Scope sac.

Lemma proof_of_p051_remove_vowels_entail_wit_1 : p051_remove_vowels_entail_wit_1.
Proof.
  pre_process.
  subst retval_2.
  Exists (@nil Z).
  sep_apply CharArray.undef_full_to_undef_seg.
  rewrite CharArray.full_empty.
  split_pure_spatial.
  - cancel (CharArray.undef_seg retval 0 (len + 1)).
    cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel ((&( "n")) # Int |-> len).
  - split_pures; dump_pre_spatial; simpl in *;
      try assumption; try lia;
      try (unfold remove_vowels_prefix; reflexivity);
      try (intros ? ?; lia).
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_1 : p051_remove_vowels_entail_wit_2_1.
Proof.
  pre_process.
  assert (Hzlen : Zlength l = len) by match goal with Hlen : Zlength l = len |- _ => exact Hlen end.
  assert (Hcur : Znth i l 0 = 111).
  { rewrite app_Znth1 in H by (rewrite Hzlen; lia). exact H. }
  Exists out_l_2.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out j out_l_2).
    cancel (CharArray.undef_seg out j (len + 1)).
  - split_pures.
    all: try solve [dump_pre_spatial; assumption | dump_pre_spatial; lia].
    + dump_pre_spatial.
      subst out_l_2.
      unfold remove_vowels_prefix.
      assert (Hstep :
        firstn (Z.to_nat (i + 1)) l =
        app (firstn (Z.to_nat i) l) (cons (Znth i l 0) nil)).
      {
        replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
        assert (Hlen_nat : length l = Z.to_nat len).
        { pose proof Hzlen as HlenZ. rewrite Zlength_correct in HlenZ. lia. }
        assert (Hle_nat : (S (Z.to_nat i) <= length l)%nat) by (rewrite Hlen_nat; lia).
        rewrite (firstn_skipSn 0 (Z.to_nat i) l) at 1 by exact Hle_nat.
        rewrite firstn_app.
        assert (Hlen_first : length (firstn (Z.to_nat i) l) = Z.to_nat i) by (rewrite length_firstn; lia).
        rewrite firstn_all2 by lia.
        rewrite Hlen_first.
        replace (S (Z.to_nat i) - Z.to_nat i)%nat with 1%nat by lia.
        simpl.
        reflexivity.
      }
      rewrite Hstep.
      clear Hstep.
      rewrite Hcur.
      induction (firstn (Z.to_nat i) l) as [|a pref IH]; simpl.
      * reflexivity.
      * destruct (is_vowel a); simpl; rewrite IH; reflexivity.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_2 : p051_remove_vowels_entail_wit_2_2.
Proof.
  pre_process.
  assert (Hzlen : Zlength l = len) by match goal with Hlen : Zlength l = len |- _ => exact Hlen end.
  assert (Hcur : Znth i l 0 = 101).
  { rewrite app_Znth1 in H by (rewrite Hzlen; lia). exact H. }
  Exists out_l_2.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out j out_l_2).
    cancel (CharArray.undef_seg out j (len + 1)).
  - split_pures.
    all: try solve [dump_pre_spatial; assumption | dump_pre_spatial; lia].
    + dump_pre_spatial.
      subst out_l_2.
      unfold remove_vowels_prefix.
      assert (Hstep :
        firstn (Z.to_nat (i + 1)) l =
        app (firstn (Z.to_nat i) l) (cons (Znth i l 0) nil)).
      {
        replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
        assert (Hlen_nat : length l = Z.to_nat len).
        { pose proof Hzlen as HlenZ. rewrite Zlength_correct in HlenZ. lia. }
        assert (Hle_nat : (S (Z.to_nat i) <= length l)%nat) by (rewrite Hlen_nat; lia).
        rewrite (firstn_skipSn 0 (Z.to_nat i) l) at 1 by exact Hle_nat.
        rewrite firstn_app.
        assert (Hlen_first : length (firstn (Z.to_nat i) l) = Z.to_nat i) by (rewrite length_firstn; lia).
        rewrite firstn_all2 by lia.
        rewrite Hlen_first.
        replace (S (Z.to_nat i) - Z.to_nat i)%nat with 1%nat by lia.
        simpl.
        reflexivity.
      }
      rewrite Hstep.
      clear Hstep.
      rewrite Hcur.
      induction (firstn (Z.to_nat i) l) as [|a pref IH]; simpl.
      * reflexivity.
      * destruct (is_vowel a); simpl; rewrite IH; reflexivity.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_3 : p051_remove_vowels_entail_wit_2_3.
Proof.
  pre_process.
  assert (Hzlen : Zlength l = len) by match goal with Hlen : Zlength l = len |- _ => exact Hlen end.
  assert (Hcur : Znth i l 0 = 85).
  { rewrite app_Znth1 in H by (rewrite Hzlen; lia). exact H. }
  Exists out_l_2.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out j out_l_2).
    cancel (CharArray.undef_seg out j (len + 1)).
  - split_pures.
    all: try solve [dump_pre_spatial; assumption | dump_pre_spatial; lia].
    + dump_pre_spatial.
      subst out_l_2.
      unfold remove_vowels_prefix.
      assert (Hstep :
        firstn (Z.to_nat (i + 1)) l =
        app (firstn (Z.to_nat i) l) (cons (Znth i l 0) nil)).
      {
        replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
        assert (Hlen_nat : length l = Z.to_nat len).
        { pose proof Hzlen as HlenZ. rewrite Zlength_correct in HlenZ. lia. }
        assert (Hle_nat : (S (Z.to_nat i) <= length l)%nat) by (rewrite Hlen_nat; lia).
        rewrite (firstn_skipSn 0 (Z.to_nat i) l) at 1 by exact Hle_nat.
        rewrite firstn_app.
        assert (Hlen_first : length (firstn (Z.to_nat i) l) = Z.to_nat i) by (rewrite length_firstn; lia).
        rewrite firstn_all2 by lia.
        rewrite Hlen_first.
        replace (S (Z.to_nat i) - Z.to_nat i)%nat with 1%nat by lia.
        simpl.
        reflexivity.
      }
      rewrite Hstep.
      clear Hstep.
      rewrite Hcur.
      induction (firstn (Z.to_nat i) l) as [|a pref IH]; simpl.
      * reflexivity.
      * destruct (is_vowel a); simpl; rewrite IH; reflexivity.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_4 : p051_remove_vowels_entail_wit_2_4.
Proof.
  pre_process.
  assert (Hzlen : Zlength l = len) by match goal with Hlen : Zlength l = len |- _ => exact Hlen end.
  assert (Hcur : Znth i l 0 = 73).
  { rewrite app_Znth1 in H by (rewrite Hzlen; lia). exact H. }
  Exists out_l_2.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out j out_l_2).
    cancel (CharArray.undef_seg out j (len + 1)).
  - split_pures.
    all: try solve [dump_pre_spatial; assumption | dump_pre_spatial; lia].
    + dump_pre_spatial.
      subst out_l_2.
      unfold remove_vowels_prefix.
      assert (Hstep :
        firstn (Z.to_nat (i + 1)) l =
        app (firstn (Z.to_nat i) l) (cons (Znth i l 0) nil)).
      {
        replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
        assert (Hlen_nat : length l = Z.to_nat len).
        { pose proof Hzlen as HlenZ. rewrite Zlength_correct in HlenZ. lia. }
        assert (Hle_nat : (S (Z.to_nat i) <= length l)%nat) by (rewrite Hlen_nat; lia).
        rewrite (firstn_skipSn 0 (Z.to_nat i) l) at 1 by exact Hle_nat.
        rewrite firstn_app.
        assert (Hlen_first : length (firstn (Z.to_nat i) l) = Z.to_nat i) by (rewrite length_firstn; lia).
        rewrite firstn_all2 by lia.
        rewrite Hlen_first.
        replace (S (Z.to_nat i) - Z.to_nat i)%nat with 1%nat by lia.
        simpl.
        reflexivity.
      }
      rewrite Hstep.
      clear Hstep.
      rewrite Hcur.
      induction (firstn (Z.to_nat i) l) as [|a pref IH]; simpl.
      * reflexivity.
      * destruct (is_vowel a); simpl; rewrite IH; reflexivity.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_5 : p051_remove_vowels_entail_wit_2_5.
Proof.
  pre_process.
  assert (Hzlen : Zlength l = len) by match goal with Hlen : Zlength l = len |- _ => exact Hlen end.
  assert (Hcur : Znth i l 0 = 65).
  { rewrite app_Znth1 in H by (rewrite Hzlen; lia). exact H. }
  Exists out_l_2.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out j out_l_2).
    cancel (CharArray.undef_seg out j (len + 1)).
  - split_pures.
    all: try solve [dump_pre_spatial; assumption | dump_pre_spatial; lia].
    + dump_pre_spatial.
      subst out_l_2.
      unfold remove_vowels_prefix.
      assert (Hstep :
        firstn (Z.to_nat (i + 1)) l =
        app (firstn (Z.to_nat i) l) (cons (Znth i l 0) nil)).
      {
        replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
        assert (Hlen_nat : length l = Z.to_nat len).
        { pose proof Hzlen as HlenZ. rewrite Zlength_correct in HlenZ. lia. }
        assert (Hle_nat : (S (Z.to_nat i) <= length l)%nat) by (rewrite Hlen_nat; lia).
        rewrite (firstn_skipSn 0 (Z.to_nat i) l) at 1 by exact Hle_nat.
        rewrite firstn_app.
        assert (Hlen_first : length (firstn (Z.to_nat i) l) = Z.to_nat i) by (rewrite length_firstn; lia).
        rewrite firstn_all2 by lia.
        rewrite Hlen_first.
        replace (S (Z.to_nat i) - Z.to_nat i)%nat with 1%nat by lia.
        simpl.
        reflexivity.
      }
      rewrite Hstep.
      clear Hstep.
      rewrite Hcur.
      induction (firstn (Z.to_nat i) l) as [|a pref IH]; simpl.
      * reflexivity.
      * destruct (is_vowel a); simpl; rewrite IH; reflexivity.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_6 : p051_remove_vowels_entail_wit_2_6.
Proof.
  pre_process.
  assert (Hzlen : Zlength l = len) by match goal with Hlen : Zlength l = len |- _ => exact Hlen end.
  assert (Hcur : Znth i l 0 = 69).
  { rewrite app_Znth1 in H by (rewrite Hzlen; lia). exact H. }
  Exists out_l_2.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out j out_l_2).
    cancel (CharArray.undef_seg out j (len + 1)).
  - split_pures.
    all: try solve [dump_pre_spatial; assumption | dump_pre_spatial; lia].
    + dump_pre_spatial.
      subst out_l_2.
      unfold remove_vowels_prefix.
      assert (Hstep :
        firstn (Z.to_nat (i + 1)) l =
        app (firstn (Z.to_nat i) l) (cons (Znth i l 0) nil)).
      {
        replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
        assert (Hlen_nat : length l = Z.to_nat len).
        { pose proof Hzlen as HlenZ. rewrite Zlength_correct in HlenZ. lia. }
        assert (Hle_nat : (S (Z.to_nat i) <= length l)%nat) by (rewrite Hlen_nat; lia).
        rewrite (firstn_skipSn 0 (Z.to_nat i) l) at 1 by exact Hle_nat.
        rewrite firstn_app.
        assert (Hlen_first : length (firstn (Z.to_nat i) l) = Z.to_nat i) by (rewrite length_firstn; lia).
        rewrite firstn_all2 by lia.
        rewrite Hlen_first.
        replace (S (Z.to_nat i) - Z.to_nat i)%nat with 1%nat by lia.
        simpl.
        reflexivity.
      }
      rewrite Hstep.
      clear Hstep.
      rewrite Hcur.
      induction (firstn (Z.to_nat i) l) as [|a pref IH]; simpl.
      * reflexivity.
      * destruct (is_vowel a); simpl; rewrite IH; reflexivity.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_7 : p051_remove_vowels_entail_wit_2_7.
Proof.
  pre_process.
  assert (Hzlen : Zlength l = len) by match goal with Hlen : Zlength l = len |- _ => exact Hlen end.
  assert (Hcur : Znth i l 0 = 79).
  { rewrite app_Znth1 in H by (rewrite Hzlen; lia). exact H. }
  Exists out_l_2.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out j out_l_2).
    cancel (CharArray.undef_seg out j (len + 1)).
  - split_pures.
    all: try solve [dump_pre_spatial; assumption | dump_pre_spatial; lia].
    + dump_pre_spatial.
      subst out_l_2.
      unfold remove_vowels_prefix.
      assert (Hstep :
        firstn (Z.to_nat (i + 1)) l =
        app (firstn (Z.to_nat i) l) (cons (Znth i l 0) nil)).
      {
        replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
        assert (Hlen_nat : length l = Z.to_nat len).
        { pose proof Hzlen as HlenZ. rewrite Zlength_correct in HlenZ. lia. }
        assert (Hle_nat : (S (Z.to_nat i) <= length l)%nat) by (rewrite Hlen_nat; lia).
        rewrite (firstn_skipSn 0 (Z.to_nat i) l) at 1 by exact Hle_nat.
        rewrite firstn_app.
        assert (Hlen_first : length (firstn (Z.to_nat i) l) = Z.to_nat i) by (rewrite length_firstn; lia).
        rewrite firstn_all2 by lia.
        rewrite Hlen_first.
        replace (S (Z.to_nat i) - Z.to_nat i)%nat with 1%nat by lia.
        simpl.
        reflexivity.
      }
      rewrite Hstep.
      clear Hstep.
      rewrite Hcur.
      induction (firstn (Z.to_nat i) l) as [|a pref IH]; simpl.
      * reflexivity.
      * destruct (is_vowel a); simpl; rewrite IH; reflexivity.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_8 : p051_remove_vowels_entail_wit_2_8.
Proof.
  pre_process.
  assert (Hzlen : Zlength l = len) by match goal with Hlen : Zlength l = len |- _ => exact Hlen end.
  assert (Hcur : Znth i l 0 = 97).
  { rewrite app_Znth1 in H by (rewrite Hzlen; lia). exact H. }
  Exists out_l_2.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out j out_l_2).
    cancel (CharArray.undef_seg out j (len + 1)).
  - split_pures.
    all: try solve [dump_pre_spatial; assumption | dump_pre_spatial; lia].
    + dump_pre_spatial.
      subst out_l_2.
      unfold remove_vowels_prefix.
      assert (Hstep :
        firstn (Z.to_nat (i + 1)) l =
        app (firstn (Z.to_nat i) l) (cons (Znth i l 0) nil)).
      {
        replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
        assert (Hlen_nat : length l = Z.to_nat len).
        { pose proof Hzlen as HlenZ. rewrite Zlength_correct in HlenZ. lia. }
        assert (Hle_nat : (S (Z.to_nat i) <= length l)%nat) by (rewrite Hlen_nat; lia).
        rewrite (firstn_skipSn 0 (Z.to_nat i) l) at 1 by exact Hle_nat.
        rewrite firstn_app.
        assert (Hlen_first : length (firstn (Z.to_nat i) l) = Z.to_nat i) by (rewrite length_firstn; lia).
        rewrite firstn_all2 by lia.
        rewrite Hlen_first.
        replace (S (Z.to_nat i) - Z.to_nat i)%nat with 1%nat by lia.
        simpl.
        reflexivity.
      }
      rewrite Hstep.
      clear Hstep.
      rewrite Hcur.
      induction (firstn (Z.to_nat i) l) as [|a pref IH]; simpl.
      * reflexivity.
      * destruct (is_vowel a); simpl; rewrite IH; reflexivity.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_9 : p051_remove_vowels_entail_wit_2_9.
Proof.
  pre_process.
  assert (Hzlen : Zlength l = len) by match goal with Hlen : Zlength l = len |- _ => exact Hlen end.
  assert (Hcur : Znth i l 0 = 105).
  { rewrite app_Znth1 in H by (rewrite Hzlen; lia). exact H. }
  Exists out_l_2.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out j out_l_2).
    cancel (CharArray.undef_seg out j (len + 1)).
  - split_pures.
    all: try solve [dump_pre_spatial; assumption | dump_pre_spatial; lia].
    + dump_pre_spatial.
      subst out_l_2.
      unfold remove_vowels_prefix.
      assert (Hstep :
        firstn (Z.to_nat (i + 1)) l =
        app (firstn (Z.to_nat i) l) (cons (Znth i l 0) nil)).
      {
        replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
        assert (Hlen_nat : length l = Z.to_nat len).
        { pose proof Hzlen as HlenZ. rewrite Zlength_correct in HlenZ. lia. }
        assert (Hle_nat : (S (Z.to_nat i) <= length l)%nat) by (rewrite Hlen_nat; lia).
        rewrite (firstn_skipSn 0 (Z.to_nat i) l) at 1 by exact Hle_nat.
        rewrite firstn_app.
        assert (Hlen_first : length (firstn (Z.to_nat i) l) = Z.to_nat i) by (rewrite length_firstn; lia).
        rewrite firstn_all2 by lia.
        rewrite Hlen_first.
        replace (S (Z.to_nat i) - Z.to_nat i)%nat with 1%nat by lia.
        simpl.
        reflexivity.
      }
      rewrite Hstep.
      clear Hstep.
      rewrite Hcur.
      induction (firstn (Z.to_nat i) l) as [|a pref IH]; simpl.
      * reflexivity.
      * destruct (is_vowel a); simpl; rewrite IH; reflexivity.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_10 : p051_remove_vowels_entail_wit_2_10.
Proof.
  pre_process.
  assert (Hzlen : Zlength l = len) by match goal with Hlen : Zlength l = len |- _ => exact Hlen end.
  assert (Hcur : Znth i l 0 = 117).
  { rewrite app_Znth1 in H by (rewrite Hzlen; lia). exact H. }
  Exists out_l_2.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out j out_l_2).
    cancel (CharArray.undef_seg out j (len + 1)).
  - split_pures.
    all: try solve [dump_pre_spatial; assumption | dump_pre_spatial; lia].
    + dump_pre_spatial.
      subst out_l_2.
      unfold remove_vowels_prefix.
      assert (Hstep :
        firstn (Z.to_nat (i + 1)) l =
        app (firstn (Z.to_nat i) l) (cons (Znth i l 0) nil)).
      {
        replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
        assert (Hlen_nat : length l = Z.to_nat len).
        { pose proof Hzlen as HlenZ. rewrite Zlength_correct in HlenZ. lia. }
        assert (Hle_nat : (S (Z.to_nat i) <= length l)%nat) by (rewrite Hlen_nat; lia).
        rewrite (firstn_skipSn 0 (Z.to_nat i) l) at 1 by exact Hle_nat.
        rewrite firstn_app.
        assert (Hlen_first : length (firstn (Z.to_nat i) l) = Z.to_nat i) by (rewrite length_firstn; lia).
        rewrite firstn_all2 by lia.
        rewrite Hlen_first.
        replace (S (Z.to_nat i) - Z.to_nat i)%nat with 1%nat by lia.
        simpl.
        reflexivity.
      }
      rewrite Hstep.
      clear Hstep.
      rewrite Hcur.
      induction (firstn (Z.to_nat i) l) as [|a pref IH]; simpl.
      * reflexivity.
      * destruct (is_vowel a); simpl; rewrite IH; reflexivity.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_11 : p051_remove_vowels_entail_wit_2_11.
Proof.
  pre_process.
  assert (Hzlen : Zlength l = len) by match goal with Hlen : Zlength l = len |- _ => exact Hlen end.
  repeat match goal with
  | Hneq : context[Znth i (app l (cons 0 nil)) 0] |- _ =>
      rewrite app_Znth1 in Hneq by (rewrite Hzlen; lia)
  end.
  assert (Hrange_i : 0 <= Znth i l 0 <= 127).
  { match goal with Hrange : char_range l |- _ => apply Hrange end; lia. }
  Exists (app out_l_2 (cons (signed_last_nbits (Znth i (app l (cons 0 nil)) 0) 8) nil)).
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (j + 1) (app out_l_2 (cons (signed_last_nbits (Znth i (app l (cons 0 nil)) 0) 8) nil))).
    cancel (CharArray.undef_seg out (j + 1) (len + 1)).
  - split_pures.
    all: try solve [dump_pre_spatial; assumption | dump_pre_spatial; lia].
    + dump_pre_spatial.
      rewrite Zlength_app.
      rewrite Zlength_cons.
      rewrite Zlength_nil.
      lia.
    + dump_pre_spatial.
      subst out_l_2.
      unfold remove_vowels_prefix.
      assert (Hstep :
        firstn (Z.to_nat (i + 1)) l =
        app (firstn (Z.to_nat i) l) (cons (Znth i l 0) nil)).
      {
        replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
        assert (Hlen_nat : length l = Z.to_nat len).
        { pose proof Hzlen as HlenZ. rewrite Zlength_correct in HlenZ. lia. }
        assert (Hle_nat : (S (Z.to_nat i) <= length l)%nat) by (rewrite Hlen_nat; lia).
        rewrite (firstn_skipSn 0 (Z.to_nat i) l) at 1 by exact Hle_nat.
        rewrite firstn_app.
        assert (Hlen_first : length (firstn (Z.to_nat i) l) = Z.to_nat i) by (rewrite length_firstn; lia).
        rewrite firstn_all2 by lia.
        rewrite Hlen_first.
        replace (S (Z.to_nat i) - Z.to_nat i)%nat with 1%nat by lia.
        simpl.
        reflexivity.
      }
      rewrite Hstep.
      clear Hstep.
      assert (Hsigned :
        signed_last_nbits (Znth i (app l (cons 0 nil)) 0) 8 = Znth i l 0).
      {
        rewrite app_Znth1 by (rewrite Hzlen; lia).
        rewrite signed_last_nbits_eq by lia.
        lia.
      }
      rewrite Hsigned.
      assert (His_vowel_false : is_vowel (Znth i l 0) = false).
      {
        unfold is_vowel.
        repeat rewrite Bool.orb_false_iff.
        repeat split.
        all: apply Z.eqb_neq; assumption.
      }
      induction (firstn (Z.to_nat i) l) as [|a pref IH]; simpl.
      * rewrite His_vowel_false. reflexivity.
      * destruct (is_vowel a); simpl; rewrite IH; reflexivity.
    + dump_pre_spatial.
      intros k Hk.
      destruct Hk as [Hk0 Hklt].
      destruct (Z_lt_ge_dec k j).
      * rewrite app_Znth1 by lia.
        match goal with
        | Hnz : forall k_2 : Z, 0 <= k_2 < j -> Znth k_2 out_l_2 0 <> 0 |- _ =>
            exact (Hnz k (conj Hk0 l0))
        end.
      * assert (k = j) by lia.
        subst k.
        rewrite app_Znth2 by lia.
        rewrite H19.
        rewrite Z.sub_diag.
        simpl.
        assert (Hsigned : signed_last_nbits (Znth i (app l (cons 0 nil)) 0) 8 = Znth i l 0).
        {
          rewrite app_Znth1 by (rewrite Hzlen; lia).
          rewrite signed_last_nbits_eq by lia.
          lia.
        }
        rewrite Hsigned.
        apply H14.
        lia.
Qed.

Lemma proof_of_p051_remove_vowels_return_wit_1 : p051_remove_vowels_return_wit_1.
Proof.
  pre_process.
  assert (Hzlen : Zlength l = len) by match goal with Hlen : Zlength l = len |- _ => exact Hlen end.
  assert (Hi : i = len) by lia.
  subst i.
  Exists out_l_2.
  Exists j.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (j + 1) (app out_l_2 (cons 0 nil))).
    cancel (CharArray.undef_seg out (j + 1) (len + 1)).
  - split_pures.
    all: try solve [dump_pre_spatial; assumption | dump_pre_spatial; lia].
    + dump_pre_spatial.
      subst out_l_2.
      unfold problem_51_spec, remove_vowels_prefix.
      assert (Hlen_nat : length l = Z.to_nat len).
      { pose proof Hzlen as HlenZ. rewrite Zlength_correct in HlenZ. lia. }
      rewrite firstn_all2 by (rewrite Hlen_nat; lia).
      assert (Hvowel_bridge : forall c, 0 <= c <= 127 -> is_vowel_nat (ascii_of_nat (Z.to_nat c)) = is_vowel c).
      {
        intros c Hrange.
        unfold is_vowel_nat, is_vowel.
        destruct (Z.eq_dec c 65) as [->|H65].
        { reflexivity. }
        destruct (Z.eq_dec c 69) as [->|H69].
        { reflexivity. }
        destruct (Z.eq_dec c 73) as [->|H73].
        { reflexivity. }
        destruct (Z.eq_dec c 79) as [->|H79].
        { reflexivity. }
        destruct (Z.eq_dec c 85) as [->|H85].
        { reflexivity. }
        destruct (Z.eq_dec c 97) as [->|H97].
        { reflexivity. }
        destruct (Z.eq_dec c 101) as [->|H101].
        { reflexivity. }
        destruct (Z.eq_dec c 105) as [->|H105].
        { reflexivity. }
        destruct (Z.eq_dec c 111) as [->|H111].
        { reflexivity. }
        destruct (Z.eq_dec c 117) as [->|H117].
        { reflexivity. }
        assert (Hascii :
          forall a, is_vowel_nat a = is_vowel (Z.of_nat (nat_of_ascii a))).
        {
          intros [b b0 b1 b2 b3 b4 b5 b6].
          vm_compute.
          destruct b, b0, b1, b2, b3, b4, b5, b6;
          reflexivity.
        }
        specialize (Hascii (ascii_of_nat (Z.to_nat c))).
        assert (Hnat : nat_of_ascii (ascii_of_nat (Z.to_nat c)) = Z.to_nat c).
        { apply nat_ascii_embedding. lia. }
        rewrite Hnat in Hascii.
        replace (Z.of_nat (Z.to_nat c)) with c in Hascii by lia.
        exact Hascii.
      }
      assert (Hspec_list :
        forall s, char_range s ->
          string_of_list (remove_vowels_list s) =
          filter_string (fun c => negb (is_vowel_nat c)) (string_of_list s)).
      {
        intros s Hchar.
        induction s as [|c rest IH]; simpl.
        - reflexivity.
        - assert (Hc_range : 0 <= c <= 127).
          {
            specialize (Hchar 0).
            assert (Hhead_idx : 0 <= 0 < Zlength (c :: rest)).
            {
              rewrite Zlength_cons.
              pose proof (Zlength_nonneg rest).
              lia.
            }
            specialize (Hchar Hhead_idx).
            simpl in Hchar.
            apply Hchar.
          }
          assert (Hrest_range : char_range rest).
          {
            intros idx Hidx.
            specialize (Hchar (idx + 1)).
            rewrite Znth_cons in Hchar by lia.
            replace (idx + 1 - 1) with idx in Hchar by lia.
            apply Hchar.
            rewrite Zlength_cons.
            pose proof (Zlength_nonneg rest).
            lia.
          }
          specialize (IH Hrest_range).
          rewrite <- IH.
          unfold ascii_of.
          rewrite Hvowel_bridge by exact Hc_range.
          destruct (is_vowel c); reflexivity.
      }
      apply Hspec_list.
      exact H3.
Qed.
