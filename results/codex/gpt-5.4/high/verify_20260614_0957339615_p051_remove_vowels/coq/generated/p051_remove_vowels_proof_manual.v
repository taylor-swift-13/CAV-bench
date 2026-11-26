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
From SimpleC.EE.CAV.verify_20260614_0957339615_p051_remove_vowels Require Import p051_remove_vowels_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p051_remove_vowels.
Require Import string_bridge.
From SimpleC.EE.QCP_demos_LLM Require Import majorityElement_lib.
Local Open Scope sac.

Lemma proof_of_p051_remove_vowels_entail_wit_1 : p051_remove_vowels_entail_wit_1.
Proof.
  pre_process.
  subst retval_2.
  Exists nil.
  sep_apply CharArray.undef_full_to_undef_seg.
  rewrite (CharArray.full_empty retval 0).
  split_pure_spatial.
  - cancel (CharArray.undef_seg retval 0 (len + 1)).
    cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel ((( &( "n" ) )) # Int  |-> len).
  - split_pures.
    all: dump_pre_spatial;
      try assumption;
      try lia;
      try (unfold remove_vowels_prefix; simpl; reflexivity);
      try reflexivity;
      try (intros ? []).
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_1 : p051_remove_vowels_entail_wit_2_1.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength text_pre (len + 1) (app l (cons 0 nil))).
  Intros_p Hlen_app.
  assert (Hlen : Zlength l = len).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_app. lia. }
  set (l1 := firstn (Z.to_nat i) l).
  set (l2 := skipn (Z.to_nat i) l).
  assert (Hl : l = (l1 ++ l2)%list).
  { subst l1 l2. symmetry. apply firstn_skipn. }
  assert (Hlen1 : i = Zlength l1).
  {
    subst l1.
    rewrite Zlength_correct.
    rewrite firstn_length_le.
    - lia.
    - rewrite Zlength_correct in Hlen. lia.
  }
  assert (Hlt : i < Zlength (l1 ++ l2)).
  { rewrite <- Hl, Hlen. lia. }
  destruct (app_Znth_suffix_cons l1 l2 i 0 Hlen1 Hlt) as [a [rest [Hl2 Hz]]].
  subst l2.
  assert (Hza : Znth i l 0 = a).
  { rewrite Hl. exact Hz. }
  rewrite app_Znth1 in H by (rewrite Hlen; lia).
  rewrite Hza in H.
  subst a.
  Exists out_prefix_2.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out j out_prefix_2).
    cancel (CharArray.undef_seg out j (len + 1)).
  - split_pures.
    all: dump_pre_spatial; try assumption; try lia.
    + match goal with
      | Hpref : out_prefix_2 = remove_vowels_prefix i l |- _ => rewrite Hpref
      end.
      rewrite Hl.
      rewrite Hl2.
      unfold remove_vowels_prefix.
      rewrite Hlen1.
      replace (Z.to_nat (Zlength l1 + 1)) with (length l1 + 1)%nat by (rewrite Zlength_correct; lia).
      replace (Z.to_nat (Zlength l1)) with (length l1) by (rewrite Zlength_correct; lia).
      rewrite firstn_app_2.
      replace (length l1) with (length l1 + 0)%nat by lia.
      rewrite firstn_app_2.
      simpl.
      rewrite app_nil_r.
      clear Hl Hlen1 Hlt Hza Hz Hl2 Hlen Hlen_app.
      induction l1 as [|x xs IH]; simpl.
      * vm_compute. reflexivity.
      * destruct (is_vowel x); simpl; rewrite IH; reflexivity.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_2 : p051_remove_vowels_entail_wit_2_2.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength text_pre (len + 1) (app l (cons 0 nil))).
  Intros_p Hlen_app.
  assert (Hlen : Zlength l = len).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_app. lia. }
  set (l1 := firstn (Z.to_nat i) l).
  set (l2 := skipn (Z.to_nat i) l).
  assert (Hl : l = (l1 ++ l2)%list).
  { subst l1 l2. symmetry. apply firstn_skipn. }
  assert (Hlen1 : i = Zlength l1).
  {
    subst l1.
    rewrite Zlength_correct.
    rewrite firstn_length_le.
    - lia.
    - rewrite Zlength_correct in Hlen. lia.
  }
  assert (Hlt : i < Zlength (l1 ++ l2)).
  { rewrite <- Hl, Hlen. lia. }
  destruct (app_Znth_suffix_cons l1 l2 i 0 Hlen1 Hlt) as [a [rest [Hl2 Hz]]].
  subst l2.
  assert (Hza : Znth i l 0 = a).
  { rewrite Hl. exact Hz. }
  rewrite app_Znth1 in H by (rewrite Hlen; lia).
  rewrite Hza in H.
  subst a.
  Exists out_prefix_2.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out j out_prefix_2).
    cancel (CharArray.undef_seg out j (len + 1)).
  - split_pures.
    all: dump_pre_spatial; try assumption; try lia.
    + match goal with
      | Hpref : out_prefix_2 = remove_vowels_prefix i l |- _ => rewrite Hpref
      end.
      rewrite Hl.
      rewrite Hl2.
      unfold remove_vowels_prefix.
      rewrite Hlen1.
      replace (Z.to_nat (Zlength l1 + 1)) with (length l1 + 1)%nat by (rewrite Zlength_correct; lia).
      replace (Z.to_nat (Zlength l1)) with (length l1) by (rewrite Zlength_correct; lia).
      rewrite firstn_app_2 by lia.
      replace (length l1) with (length l1 + 0)%nat by lia.
      rewrite firstn_app_2 by lia.
      simpl.
      rewrite app_nil_r.
      clear Hl Hlen1 Hlt Hza Hz Hl2 Hlen Hlen_app.
      induction l1 as [|x xs IH]; simpl.
      * vm_compute. reflexivity.
      * destruct (is_vowel x); simpl; rewrite IH; reflexivity.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_3 : p051_remove_vowels_entail_wit_2_3.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength text_pre (len + 1) (app l (cons 0 nil))).
  Intros_p Hlen_app.
  assert (Hlen : Zlength l = len).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_app. lia. }
  set (l1 := firstn (Z.to_nat i) l).
  set (l2 := skipn (Z.to_nat i) l).
  assert (Hl : l = (l1 ++ l2)%list).
  { subst l1 l2. symmetry. apply firstn_skipn. }
  assert (Hlen1 : i = Zlength l1).
  {
    subst l1.
    rewrite Zlength_correct.
    rewrite firstn_length_le.
    - lia.
    - rewrite Zlength_correct in Hlen. lia.
  }
  assert (Hlt : i < Zlength (l1 ++ l2)).
  { rewrite <- Hl, Hlen. lia. }
  destruct (app_Znth_suffix_cons l1 l2 i 0 Hlen1 Hlt) as [a [rest [Hl2 Hz]]].
  subst l2.
  assert (Hza : Znth i l 0 = a).
  { rewrite Hl. exact Hz. }
  rewrite app_Znth1 in H by (rewrite Hlen; lia).
  rewrite Hza in H.
  subst a.
  Exists out_prefix_2.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out j out_prefix_2).
    cancel (CharArray.undef_seg out j (len + 1)).
  - split_pures.
    all: dump_pre_spatial; try assumption; try lia.
    + match goal with
      | Hpref : out_prefix_2 = remove_vowels_prefix i l |- _ => rewrite Hpref
      end.
      rewrite Hl.
      rewrite Hl2.
      unfold remove_vowels_prefix.
      rewrite Hlen1.
      replace (Z.to_nat (Zlength l1 + 1)) with (length l1 + 1)%nat by (rewrite Zlength_correct; lia).
      replace (Z.to_nat (Zlength l1)) with (length l1) by (rewrite Zlength_correct; lia).
      rewrite firstn_app_2 by lia.
      replace (length l1) with (length l1 + 0)%nat by lia.
      rewrite firstn_app_2 by lia.
      simpl.
      rewrite app_nil_r.
      clear Hl Hlen1 Hlt Hza Hz Hl2 Hlen Hlen_app.
      induction l1 as [|x xs IH]; simpl.
      * vm_compute. reflexivity.
      * destruct (is_vowel x); simpl; rewrite IH; reflexivity.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_4 : p051_remove_vowels_entail_wit_2_4.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength text_pre (len + 1) (app l (cons 0 nil))).
  Intros_p Hlen_app.
  assert (Hlen : Zlength l = len).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_app. lia. }
  set (l1 := firstn (Z.to_nat i) l).
  set (l2 := skipn (Z.to_nat i) l).
  assert (Hl : l = (l1 ++ l2)%list).
  { subst l1 l2. symmetry. apply firstn_skipn. }
  assert (Hlen1 : i = Zlength l1).
  {
    subst l1.
    rewrite Zlength_correct.
    rewrite firstn_length_le.
    - lia.
    - rewrite Zlength_correct in Hlen. lia.
  }
  assert (Hlt : i < Zlength (l1 ++ l2)).
  { rewrite <- Hl, Hlen. lia. }
  destruct (app_Znth_suffix_cons l1 l2 i 0 Hlen1 Hlt) as [a [rest [Hl2 Hz]]].
  subst l2.
  assert (Hza : Znth i l 0 = a).
  { rewrite Hl. exact Hz. }
  rewrite app_Znth1 in H by (rewrite Hlen; lia).
  rewrite Hza in H.
  subst a.
  Exists out_prefix_2.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out j out_prefix_2).
    cancel (CharArray.undef_seg out j (len + 1)).
  - split_pures.
    all: dump_pre_spatial; try assumption; try lia.
    + match goal with
      | Hpref : out_prefix_2 = remove_vowels_prefix i l |- _ => rewrite Hpref
      end.
      rewrite Hl.
      rewrite Hl2.
      unfold remove_vowels_prefix.
      rewrite Hlen1.
      replace (Z.to_nat (Zlength l1 + 1)) with (length l1 + 1)%nat by (rewrite Zlength_correct; lia).
      replace (Z.to_nat (Zlength l1)) with (length l1) by (rewrite Zlength_correct; lia).
      rewrite firstn_app_2 by lia.
      replace (length l1) with (length l1 + 0)%nat by lia.
      rewrite firstn_app_2 by lia.
      simpl.
      rewrite app_nil_r.
      clear Hl Hlen1 Hlt Hza Hz Hl2 Hlen Hlen_app.
      induction l1 as [|x xs IH]; simpl.
      * vm_compute. reflexivity.
      * destruct (is_vowel x); simpl; rewrite IH; reflexivity.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_5 : p051_remove_vowels_entail_wit_2_5.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength text_pre (len + 1) (app l (cons 0 nil))).
  Intros_p Hlen_app.
  assert (Hlen : Zlength l = len).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_app. lia. }
  set (l1 := firstn (Z.to_nat i) l).
  set (l2 := skipn (Z.to_nat i) l).
  assert (Hl : l = (l1 ++ l2)%list).
  { subst l1 l2. symmetry. apply firstn_skipn. }
  assert (Hlen1 : i = Zlength l1).
  {
    subst l1.
    rewrite Zlength_correct.
    rewrite firstn_length_le.
    - lia.
    - rewrite Zlength_correct in Hlen. lia.
  }
  assert (Hlt : i < Zlength (l1 ++ l2)).
  { rewrite <- Hl, Hlen. lia. }
  destruct (app_Znth_suffix_cons l1 l2 i 0 Hlen1 Hlt) as [a [rest [Hl2 Hz]]].
  subst l2.
  assert (Hza : Znth i l 0 = a).
  { rewrite Hl. exact Hz. }
  rewrite app_Znth1 in H by (rewrite Hlen; lia).
  rewrite Hza in H.
  subst a.
  Exists out_prefix_2.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out j out_prefix_2).
    cancel (CharArray.undef_seg out j (len + 1)).
  - split_pures.
    all: dump_pre_spatial; try assumption; try lia.
    + match goal with
      | Hpref : out_prefix_2 = remove_vowels_prefix i l |- _ => rewrite Hpref
      end.
      rewrite Hl.
      rewrite Hl2.
      unfold remove_vowels_prefix.
      rewrite Hlen1.
      replace (Z.to_nat (Zlength l1 + 1)) with (length l1 + 1)%nat by (rewrite Zlength_correct; lia).
      replace (Z.to_nat (Zlength l1)) with (length l1) by (rewrite Zlength_correct; lia).
      rewrite firstn_app_2 by lia.
      replace (length l1) with (length l1 + 0)%nat by lia.
      rewrite firstn_app_2 by lia.
      simpl.
      rewrite app_nil_r.
      clear Hl Hlen1 Hlt Hza Hz Hl2 Hlen Hlen_app.
      induction l1 as [|x xs IH]; simpl.
      * vm_compute. reflexivity.
      * destruct (is_vowel x); simpl; rewrite IH; reflexivity.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_6 : p051_remove_vowels_entail_wit_2_6.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength text_pre (len + 1) (app l (cons 0 nil))).
  Intros_p Hlen_app.
  assert (Hlen : Zlength l = len).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_app. lia. }
  set (l1 := firstn (Z.to_nat i) l).
  set (l2 := skipn (Z.to_nat i) l).
  assert (Hl : l = (l1 ++ l2)%list).
  { subst l1 l2. symmetry. apply firstn_skipn. }
  assert (Hlen1 : i = Zlength l1).
  {
    subst l1.
    rewrite Zlength_correct.
    rewrite firstn_length_le.
    - lia.
    - rewrite Zlength_correct in Hlen. lia.
  }
  assert (Hlt : i < Zlength (l1 ++ l2)).
  { rewrite <- Hl, Hlen. lia. }
  destruct (app_Znth_suffix_cons l1 l2 i 0 Hlen1 Hlt) as [a [rest [Hl2 Hz]]].
  subst l2.
  assert (Hza : Znth i l 0 = a).
  { rewrite Hl. exact Hz. }
  rewrite app_Znth1 in H by (rewrite Hlen; lia).
  rewrite Hza in H.
  subst a.
  Exists out_prefix_2.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out j out_prefix_2).
    cancel (CharArray.undef_seg out j (len + 1)).
  - split_pures.
    all: dump_pre_spatial; try assumption; try lia.
    + match goal with
      | Hpref : out_prefix_2 = remove_vowels_prefix i l |- _ => rewrite Hpref
      end.
      rewrite Hl.
      rewrite Hl2.
      unfold remove_vowels_prefix.
      rewrite Hlen1.
      replace (Z.to_nat (Zlength l1 + 1)) with (length l1 + 1)%nat by (rewrite Zlength_correct; lia).
      replace (Z.to_nat (Zlength l1)) with (length l1) by (rewrite Zlength_correct; lia).
      rewrite firstn_app_2 by lia.
      replace (length l1) with (length l1 + 0)%nat by lia.
      rewrite firstn_app_2 by lia.
      simpl.
      rewrite app_nil_r.
      clear Hl Hlen1 Hlt Hza Hz Hl2 Hlen Hlen_app.
      induction l1 as [|x xs IH]; simpl.
      * vm_compute. reflexivity.
      * destruct (is_vowel x); simpl; rewrite IH; reflexivity.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_7 : p051_remove_vowels_entail_wit_2_7.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength text_pre (len + 1) (app l (cons 0 nil))).
  Intros_p Hlen_app.
  assert (Hlen : Zlength l = len).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_app. lia. }
  set (l1 := firstn (Z.to_nat i) l).
  set (l2 := skipn (Z.to_nat i) l).
  assert (Hl : l = (l1 ++ l2)%list).
  { subst l1 l2. symmetry. apply firstn_skipn. }
  assert (Hlen1 : i = Zlength l1).
  {
    subst l1.
    rewrite Zlength_correct.
    rewrite firstn_length_le.
    - lia.
    - rewrite Zlength_correct in Hlen. lia.
  }
  assert (Hlt : i < Zlength (l1 ++ l2)).
  { rewrite <- Hl, Hlen. lia. }
  destruct (app_Znth_suffix_cons l1 l2 i 0 Hlen1 Hlt) as [a [rest [Hl2 Hz]]].
  subst l2.
  assert (Hza : Znth i l 0 = a).
  { rewrite Hl. exact Hz. }
  rewrite app_Znth1 in H by (rewrite Hlen; lia).
  rewrite Hza in H.
  subst a.
  Exists out_prefix_2.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out j out_prefix_2).
    cancel (CharArray.undef_seg out j (len + 1)).
  - split_pures.
    all: dump_pre_spatial; try assumption; try lia.
    + match goal with
      | Hpref : out_prefix_2 = remove_vowels_prefix i l |- _ => rewrite Hpref
      end.
      rewrite Hl.
      rewrite Hl2.
      unfold remove_vowels_prefix.
      rewrite Hlen1.
      replace (Z.to_nat (Zlength l1 + 1)) with (length l1 + 1)%nat by (rewrite Zlength_correct; lia).
      replace (Z.to_nat (Zlength l1)) with (length l1) by (rewrite Zlength_correct; lia).
      rewrite firstn_app_2 by lia.
      replace (length l1) with (length l1 + 0)%nat by lia.
      rewrite firstn_app_2 by lia.
      simpl.
      rewrite app_nil_r.
      clear Hl Hlen1 Hlt Hza Hz Hl2 Hlen Hlen_app.
      induction l1 as [|x xs IH]; simpl.
      * vm_compute. reflexivity.
      * destruct (is_vowel x); simpl; rewrite IH; reflexivity.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_8 : p051_remove_vowels_entail_wit_2_8.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength text_pre (len + 1) (app l (cons 0 nil))).
  Intros_p Hlen_app.
  assert (Hlen : Zlength l = len).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_app. lia. }
  set (l1 := firstn (Z.to_nat i) l).
  set (l2 := skipn (Z.to_nat i) l).
  assert (Hl : l = (l1 ++ l2)%list).
  { subst l1 l2. symmetry. apply firstn_skipn. }
  assert (Hlen1 : i = Zlength l1).
  {
    subst l1.
    rewrite Zlength_correct.
    rewrite firstn_length_le.
    - lia.
    - rewrite Zlength_correct in Hlen. lia.
  }
  assert (Hlt : i < Zlength (l1 ++ l2)).
  { rewrite <- Hl, Hlen. lia. }
  destruct (app_Znth_suffix_cons l1 l2 i 0 Hlen1 Hlt) as [a [rest [Hl2 Hz]]].
  subst l2.
  assert (Hza : Znth i l 0 = a).
  { rewrite Hl. exact Hz. }
  rewrite app_Znth1 in H by (rewrite Hlen; lia).
  rewrite Hza in H.
  subst a.
  Exists out_prefix_2.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out j out_prefix_2).
    cancel (CharArray.undef_seg out j (len + 1)).
  - split_pures.
    all: dump_pre_spatial; try assumption; try lia.
    + match goal with
      | Hpref : out_prefix_2 = remove_vowels_prefix i l |- _ => rewrite Hpref
      end.
      rewrite Hl.
      rewrite Hl2.
      unfold remove_vowels_prefix.
      rewrite Hlen1.
      replace (Z.to_nat (Zlength l1 + 1)) with (length l1 + 1)%nat by (rewrite Zlength_correct; lia).
      replace (Z.to_nat (Zlength l1)) with (length l1) by (rewrite Zlength_correct; lia).
      rewrite firstn_app_2 by lia.
      replace (length l1) with (length l1 + 0)%nat by lia.
      rewrite firstn_app_2 by lia.
      simpl.
      rewrite app_nil_r.
      clear Hl Hlen1 Hlt Hza Hz Hl2 Hlen Hlen_app.
      induction l1 as [|x xs IH]; simpl.
      * vm_compute. reflexivity.
      * destruct (is_vowel x); simpl; rewrite IH; reflexivity.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_9 : p051_remove_vowels_entail_wit_2_9.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength text_pre (len + 1) (app l (cons 0 nil))).
  Intros_p Hlen_app.
  assert (Hlen : Zlength l = len).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_app. lia. }
  set (l1 := firstn (Z.to_nat i) l).
  set (l2 := skipn (Z.to_nat i) l).
  assert (Hl : l = (l1 ++ l2)%list).
  { subst l1 l2. symmetry. apply firstn_skipn. }
  assert (Hlen1 : i = Zlength l1).
  {
    subst l1.
    rewrite Zlength_correct.
    rewrite firstn_length_le.
    - lia.
    - rewrite Zlength_correct in Hlen. lia.
  }
  assert (Hlt : i < Zlength (l1 ++ l2)).
  { rewrite <- Hl, Hlen. lia. }
  destruct (app_Znth_suffix_cons l1 l2 i 0 Hlen1 Hlt) as [a [rest [Hl2 Hz]]].
  subst l2.
  assert (Hza : Znth i l 0 = a).
  { rewrite Hl. exact Hz. }
  rewrite app_Znth1 in H by (rewrite Hlen; lia).
  rewrite Hza in H.
  subst a.
  Exists out_prefix_2.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out j out_prefix_2).
    cancel (CharArray.undef_seg out j (len + 1)).
  - split_pures.
    all: dump_pre_spatial; try assumption; try lia.
    + match goal with
      | Hpref : out_prefix_2 = remove_vowels_prefix i l |- _ => rewrite Hpref
      end.
      rewrite Hl.
      rewrite Hl2.
      unfold remove_vowels_prefix.
      rewrite Hlen1.
      replace (Z.to_nat (Zlength l1 + 1)) with (length l1 + 1)%nat by (rewrite Zlength_correct; lia).
      replace (Z.to_nat (Zlength l1)) with (length l1) by (rewrite Zlength_correct; lia).
      rewrite firstn_app_2 by lia.
      replace (length l1) with (length l1 + 0)%nat by lia.
      rewrite firstn_app_2 by lia.
      simpl.
      rewrite app_nil_r.
      clear Hl Hlen1 Hlt Hza Hz Hl2 Hlen Hlen_app.
      induction l1 as [|x xs IH]; simpl.
      * vm_compute. reflexivity.
      * destruct (is_vowel x); simpl; rewrite IH; reflexivity.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_10 : p051_remove_vowels_entail_wit_2_10.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength text_pre (len + 1) (app l (cons 0 nil))).
  Intros_p Hlen_app.
  assert (Hlen : Zlength l = len).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_app. lia. }
  set (l1 := firstn (Z.to_nat i) l).
  set (l2 := skipn (Z.to_nat i) l).
  assert (Hl : l = (l1 ++ l2)%list).
  { subst l1 l2. symmetry. apply firstn_skipn. }
  assert (Hlen1 : i = Zlength l1).
  {
    subst l1.
    rewrite Zlength_correct.
    rewrite firstn_length_le.
    - lia.
    - rewrite Zlength_correct in Hlen. lia.
  }
  assert (Hlt : i < Zlength (l1 ++ l2)).
  { rewrite <- Hl, Hlen. lia. }
  destruct (app_Znth_suffix_cons l1 l2 i 0 Hlen1 Hlt) as [a [rest [Hl2 Hz]]].
  subst l2.
  assert (Hza : Znth i l 0 = a).
  { rewrite Hl. exact Hz. }
  rewrite app_Znth1 in H by (rewrite Hlen; lia).
  rewrite Hza in H.
  subst a.
  Exists out_prefix_2.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out j out_prefix_2).
    cancel (CharArray.undef_seg out j (len + 1)).
  - split_pures.
    all: dump_pre_spatial; try assumption; try lia.
    + match goal with
      | Hpref : out_prefix_2 = remove_vowels_prefix i l |- _ => rewrite Hpref
      end.
      rewrite Hl.
      rewrite Hl2.
      unfold remove_vowels_prefix.
      rewrite Hlen1.
      replace (Z.to_nat (Zlength l1 + 1)) with (length l1 + 1)%nat by (rewrite Zlength_correct; lia).
      replace (Z.to_nat (Zlength l1)) with (length l1) by (rewrite Zlength_correct; lia).
      rewrite firstn_app_2 by lia.
      replace (length l1) with (length l1 + 0)%nat by lia.
      rewrite firstn_app_2 by lia.
      simpl.
      rewrite app_nil_r.
      clear Hl Hlen1 Hlt Hza Hz Hl2 Hlen Hlen_app.
      induction l1 as [|x xs IH]; simpl.
      * vm_compute. reflexivity.
      * destruct (is_vowel x); simpl; rewrite IH; reflexivity.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_11 : p051_remove_vowels_entail_wit_2_11.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength text_pre (len + 1) (app l (cons 0 nil))).
  Intros_p Hlen_app.
  assert (Hlen : Zlength l = len).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_app. lia. }
  set (l1 := firstn (Z.to_nat i) l).
  set (l2 := skipn (Z.to_nat i) l).
  assert (Hl : l = (l1 ++ l2)%list).
  { subst l1 l2. symmetry. apply firstn_skipn. }
  assert (Hlen1 : i = Zlength l1).
  {
    subst l1.
    rewrite Zlength_correct.
    rewrite firstn_length_le.
    - lia.
    - rewrite Zlength_correct in Hlen. lia.
  }
  assert (Hlt : i < Zlength (l1 ++ l2)).
  { rewrite <- Hl, Hlen. lia. }
  destruct (app_Znth_suffix_cons l1 l2 i 0 Hlen1 Hlt) as [a [rest [Hl2 Hz]]].
  subst l2.
  assert (Hza : Znth i l 0 = a).
  { rewrite Hl. exact Hz. }
  rewrite app_Znth1 in H0 by (rewrite Hlen; lia).
  rewrite app_Znth1 in H1 by (rewrite Hlen; lia).
  rewrite app_Znth1 in H2 by (rewrite Hlen; lia).
  rewrite app_Znth1 in H3 by (rewrite Hlen; lia).
  rewrite app_Znth1 in H4 by (rewrite Hlen; lia).
  rewrite app_Znth1 in H5 by (rewrite Hlen; lia).
  rewrite app_Znth1 in H6 by (rewrite Hlen; lia).
  rewrite app_Znth1 in H7 by (rewrite Hlen; lia).
  rewrite app_Znth1 in H8 by (rewrite Hlen; lia).
  rewrite app_Znth1 in H9 by (rewrite Hlen; lia).
  rewrite Hza in H0, H1, H2, H3, H4, H5, H6, H7, H8, H9.
  assert (Harange : 0 <= a <= 127).
  {
    rewrite <- Hza.
    match goal with
    | Hrange : char_range l |- _ =>
        unfold char_range in Hrange;
        specialize (Hrange i);
        apply Hrange;
        lia
    end.
  }
  assert (Hsigned : signed_last_nbits a 8 = a).
  { apply signed_last_nbits_eq; lia. }
  assert (Hsigned_app : signed_last_nbits (Znth i (app l (cons 0 nil)) 0) 8 = a).
  {
    rewrite app_Znth1 by (rewrite Hlen; lia).
    rewrite Hza.
    exact Hsigned.
  }
  assert (Hva : is_vowel a = false).
  {
    unfold is_vowel.
    repeat match goal with
    | H : _ <> _ |- _ => apply Z.eqb_neq in H
    | H : (?x =? ?y)%Z = false |- context[(?x =? ?y)%Z] => rewrite H
    end.
    reflexivity.
  }
  assert (Hanz : a <> 0).
  {
    rewrite <- Hza.
    match goal with
    | Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ =>
        apply Hnz;
        lia
    end.
  }
  Exists (app out_prefix_2 (cons (signed_last_nbits (Znth i (app l (cons 0 nil)) 0) 8) nil)).
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (j + 1) (app out_prefix_2 (cons (signed_last_nbits (Znth i (app l (cons 0 nil)) 0) 8) nil))).
    cancel (CharArray.undef_seg out (j + 1) (len + 1)).
  - split_pures.
    all: dump_pre_spatial; try assumption; try lia.
    + match goal with
      | Hpref : out_prefix_2 = remove_vowels_prefix i l |- _ => rewrite Hpref
      end.
      rewrite Hl.
      rewrite Hl2.
      unfold remove_vowels_prefix.
      rewrite Hlen1.
      replace (Z.to_nat (Zlength l1 + 1)) with (length l1 + 1)%nat by (rewrite Zlength_correct; lia).
      replace (Z.to_nat (Zlength l1)) with (length l1) by (rewrite Zlength_correct; lia).
      rewrite firstn_app_2 by lia.
      replace (length l1) with (length l1 + 0)%nat by lia.
      rewrite firstn_app_2 by lia.
      simpl.
      rewrite app_nil_r.
      rewrite app_Znth1 by (rewrite <- Hlen1; rewrite <- Hl2; lia).
      rewrite app_Znth2 by lia.
      replace (Zlength l1 - Zlength l1) with 0 by lia.
      unfold Znth.
      simpl.
      rewrite Hsigned.
      clear Hl Hlen1 Hlt Hza Hz Hl2 Hlen Hlen_app.
      induction l1 as [|x xs IH]; simpl.
      * rewrite Hva. reflexivity.
      * destruct (is_vowel x); simpl; rewrite IH; reflexivity.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil.
      match goal with
      | Hlenp : Zlength out_prefix_2 = j |- _ => rewrite Hlenp
      end.
      lia.
    + intros k_2 Hk.
      destruct (Z_lt_ge_dec k_2 j).
      * rewrite app_Znth1 by lia.
        match goal with
        | Hnz : forall k_2 : Z, 0 <= k_2 < j -> Znth k_2 out_prefix_2 0 <> 0 |- _ =>
            apply Hnz;
            lia
        end.
      * assert (k_2 = j) by lia.
        subst k_2.
        rewrite app_Znth2 by (match goal with Hlenp : Zlength out_prefix_2 = j |- _ => rewrite Hlenp; lia end).
        match goal with
        | Hlenp : Zlength out_prefix_2 = j |- _ => rewrite Hlenp
        end.
        replace (j - j) with 0 by lia.
        simpl.
        rewrite Hsigned_app.
        exact Hanz.
Qed.

Lemma proof_of_p051_remove_vowels_return_wit_1 : p051_remove_vowels_return_wit_1.
Proof.
  pre_process.
  prop_apply (CharArray.full_Zlength text_pre (len + 1) (app l (cons 0 nil))).
  Intros_p Hlen_app.
  assert (Hlen : Zlength l = len).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen_app. lia. }
  assert (i = len) by lia.
  subst i.
  assert (Hspec_rm : forall s, char_range s -> problem_51_spec s (remove_vowels_list s)).
  {
    intro s.
    induction s as [|x xs IH]; intro Hrange_s.
    - unfold problem_51_spec. reflexivity.
    - assert (Hxrange : 0 <= x <= 127).
      {
        unfold char_range in Hrange_s.
        assert (Hidx : 0 <= 0 < Zlength (x :: xs)).
        {
          pose proof (Zlength_nonneg xs) as Hxs_nonneg.
          split; [lia |].
          rewrite Zlength_cons.
          lia.
        }
        specialize (Hrange_s 0 Hidx).
        unfold Znth in Hrange_s.
        simpl in Hrange_s.
        exact Hrange_s.
      }
      assert (Hrange_xs : char_range xs).
      {
        intros k Hk.
        unfold char_range in Hrange_s.
        specialize (Hrange_s (k + 1)).
        rewrite Znth_cons in Hrange_s by lia.
        replace (k + 1 - 1) with k in Hrange_s by lia.
        apply Hrange_s.
        pose proof (Zlength_nonneg xs) as Hxs_nonneg.
        rewrite Zlength_cons.
        lia.
      }
      assert (Hvowel_ascii : is_vowel_nat (ascii_of x) = is_vowel x).
      {
        destruct (Z.eq_dec x 65) as [-> | H65].
        { vm_compute. reflexivity. }
        destruct (Z.eq_dec x 69) as [-> | H69].
        { vm_compute. reflexivity. }
        destruct (Z.eq_dec x 73) as [-> | H73].
        { vm_compute. reflexivity. }
        destruct (Z.eq_dec x 79) as [-> | H79].
        { vm_compute. reflexivity. }
        destruct (Z.eq_dec x 85) as [-> | H85].
        { vm_compute. reflexivity. }
        destruct (Z.eq_dec x 97) as [-> | H97].
        { vm_compute. reflexivity. }
        destruct (Z.eq_dec x 101) as [-> | H101].
        { vm_compute. reflexivity. }
        destruct (Z.eq_dec x 105) as [-> | H105].
        { vm_compute. reflexivity. }
        destruct (Z.eq_dec x 111) as [-> | H111].
        { vm_compute. reflexivity. }
        destruct (Z.eq_dec x 117) as [-> | H117].
        { vm_compute. reflexivity. }
        assert (Hc65 : ascii_of x <> "A"%char).
        {
          intro Hc.
          pose proof (f_equal nat_of_ascii Hc) as Hnat.
          unfold ascii_of in Hnat.
          rewrite nat_ascii_embedding in Hnat by lia.
          vm_compute in Hnat.
          apply H65.
          apply Z2Nat.inj; try lia.
          change (Z.to_nat 65) with 65%nat.
          exact Hnat.
        }
        assert (Hc69 : ascii_of x <> "E"%char).
        {
          intro Hc.
          pose proof (f_equal nat_of_ascii Hc) as Hnat.
          unfold ascii_of in Hnat.
          rewrite nat_ascii_embedding in Hnat by lia.
          vm_compute in Hnat.
          apply H69.
          apply Z2Nat.inj; try lia.
          change (Z.to_nat 69) with 69%nat.
          exact Hnat.
        }
        assert (Hc73 : ascii_of x <> "I"%char).
        {
          intro Hc.
          pose proof (f_equal nat_of_ascii Hc) as Hnat.
          unfold ascii_of in Hnat.
          rewrite nat_ascii_embedding in Hnat by lia.
          vm_compute in Hnat.
          apply H73.
          apply Z2Nat.inj; try lia.
          change (Z.to_nat 73) with 73%nat.
          exact Hnat.
        }
        assert (Hc79 : ascii_of x <> "O"%char).
        {
          intro Hc.
          pose proof (f_equal nat_of_ascii Hc) as Hnat.
          unfold ascii_of in Hnat.
          rewrite nat_ascii_embedding in Hnat by lia.
          vm_compute in Hnat.
          apply H79.
          apply Z2Nat.inj; try lia.
          change (Z.to_nat 79) with 79%nat.
          exact Hnat.
        }
        assert (Hc85 : ascii_of x <> "U"%char).
        {
          intro Hc.
          pose proof (f_equal nat_of_ascii Hc) as Hnat.
          unfold ascii_of in Hnat.
          rewrite nat_ascii_embedding in Hnat by lia.
          vm_compute in Hnat.
          apply H85.
          apply Z2Nat.inj; try lia.
          change (Z.to_nat 85) with 85%nat.
          exact Hnat.
        }
        assert (Hc97 : ascii_of x <> "a"%char).
        {
          intro Hc.
          pose proof (f_equal nat_of_ascii Hc) as Hnat.
          unfold ascii_of in Hnat.
          rewrite nat_ascii_embedding in Hnat by lia.
          vm_compute in Hnat.
          apply H97.
          apply Z2Nat.inj; try lia.
          change (Z.to_nat 97) with 97%nat.
          exact Hnat.
        }
        assert (Hc101 : ascii_of x <> "e"%char).
        {
          intro Hc.
          pose proof (f_equal nat_of_ascii Hc) as Hnat.
          unfold ascii_of in Hnat.
          rewrite nat_ascii_embedding in Hnat by lia.
          vm_compute in Hnat.
          apply H101.
          apply Z2Nat.inj; try lia.
          change (Z.to_nat 101) with 101%nat.
          exact Hnat.
        }
        assert (Hc105 : ascii_of x <> "i"%char).
        {
          intro Hc.
          pose proof (f_equal nat_of_ascii Hc) as Hnat.
          unfold ascii_of in Hnat.
          rewrite nat_ascii_embedding in Hnat by lia.
          vm_compute in Hnat.
          apply H105.
          apply Z2Nat.inj; try lia.
          change (Z.to_nat 105) with 105%nat.
          exact Hnat.
        }
        assert (Hc111 : ascii_of x <> "o"%char).
        {
          intro Hc.
          pose proof (f_equal nat_of_ascii Hc) as Hnat.
          unfold ascii_of in Hnat.
          rewrite nat_ascii_embedding in Hnat by lia.
          vm_compute in Hnat.
          apply H111.
          apply Z2Nat.inj; try lia.
          change (Z.to_nat 111) with 111%nat.
          exact Hnat.
        }
        assert (Hc117 : ascii_of x <> "u"%char).
        {
          intro Hc.
          pose proof (f_equal nat_of_ascii Hc) as Hnat.
          unfold ascii_of in Hnat.
          rewrite nat_ascii_embedding in Hnat by lia.
          vm_compute in Hnat.
          apply H117.
          apply Z2Nat.inj; try lia.
          change (Z.to_nat 117) with 117%nat.
          exact Hnat.
        }
        unfold is_vowel.
        repeat match goal with
        | H : _ <> _ |- _ => apply Z.eqb_neq in H
        | H : (?x =? ?y)%Z = false |- context[(?x =? ?y)%Z] => rewrite H
        end.
        simpl.
        remember (ascii_of x) as c eqn:Hc.
        destruct c; simpl in *; try reflexivity; try (exfalso; auto).
      }
      unfold problem_51_spec in *.
      simpl.
      rewrite IH by exact Hrange_xs.
      rewrite Hvowel_ascii.
      destruct (is_vowel x); reflexivity.
  }
  Exists out_prefix.
  Exists j.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (j + 1) (app out_prefix (cons 0 nil))).
    cancel (CharArray.undef_seg out (j + 1) (len + 1)).
  - split_pures.
    all: dump_pre_spatial; try assumption; try lia.
    + match goal with
      | Hpref : out_prefix = remove_vowels_prefix len l |- _ => rewrite Hpref
      end.
      unfold remove_vowels_prefix.
      rewrite firstn_all2 by (rewrite Zlength_correct in Hlen; lia).
      apply Hspec_rm.
      assumption.
Qed.
