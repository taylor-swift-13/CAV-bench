Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
Require Import Lia.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260617_2257099752_p051_remove_vowels Require Import p051_remove_vowels_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p051_remove_vowels.
Local Open Scope sac.

Ltac grab H pat :=
  match goal with
  | H0 : pat |- _ => pose proof H0 as H
  end.

Ltac build_snoc_lemma H :=
  let xs := fresh "xs" in
  let c := fresh "c" in
  let a := fresh "a" in
  let IH := fresh "IH" in
  assert (H : forall xs c,
    remove_vowels_list (app xs (c :: nil)) =
      if is_vowel c then remove_vowels_list xs else app (remove_vowels_list xs) (c :: nil));
  [
    intros xs c;
    induction xs as [|a xs IH]; simpl;
      [destruct (is_vowel c); reflexivity
      | destruct (is_vowel a); simpl; rewrite IH; destruct (is_vowel c); reflexivity]
  |].

Lemma proof_of_p051_remove_vowels_entail_wit_1 : p051_remove_vowels_entail_wit_1.
Proof.
  pre_process.
  subst retval_2.
  sep_apply CharArray.undef_full_to_undef_seg.
  unfold remove_vowels_prefix.
  simpl.
  rewrite (CharArray.full_empty retval 0%Z).
  entailer!.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_1 : p051_remove_vowels_entail_wit_2_1.
Proof.
  pre_process.
  grab Hc ((Znth i (app l (cons 0 nil)) 0) = 111).
  assert (Hi : 0 <= i < Zlength l) by lia.
  build_snoc_lemma Hsnoc.
  assert (Hstep : remove_vowels_prefix (i + 1) l = remove_vowels_prefix i l).
  {
    unfold remove_vowels_prefix.
    change (remove_vowels_list (sublist 0 (i + 1) l) = remove_vowels_list (sublist 0 i l)).
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single (d := 0) i l) by lia.
    rewrite Hsnoc.
    unfold is_vowel.
    rewrite Hc.
    reflexivity.
  }
  rewrite Hstep.
  entailer!.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_2 : p051_remove_vowels_entail_wit_2_2.
Proof.
  pre_process.
  grab Hc ((Znth i (app l (cons 0 nil)) 0) = 101).
  assert (Hi : 0 <= i < Zlength l) by lia.
  build_snoc_lemma Hsnoc.
  assert (Hstep : remove_vowels_prefix (i + 1) l = remove_vowels_prefix i l).
  {
    unfold remove_vowels_prefix.
    change (remove_vowels_list (sublist 0 (i + 1) l) = remove_vowels_list (sublist 0 i l)).
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single (d := 0) i l) by lia.
    rewrite Hsnoc.
    unfold is_vowel.
    rewrite Hc.
    reflexivity.
  }
  rewrite Hstep.
  entailer!.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_3 : p051_remove_vowels_entail_wit_2_3.
Proof.
  pre_process.
  grab Hc ((Znth i (app l (cons 0 nil)) 0) = 85).
  assert (Hi : 0 <= i < Zlength l) by lia.
  build_snoc_lemma Hsnoc.
  assert (Hstep : remove_vowels_prefix (i + 1) l = remove_vowels_prefix i l).
  {
    unfold remove_vowels_prefix.
    change (remove_vowels_list (sublist 0 (i + 1) l) = remove_vowels_list (sublist 0 i l)).
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single (d := 0) i l) by lia.
    rewrite Hsnoc.
    unfold is_vowel.
    rewrite Hc.
    reflexivity.
  }
  rewrite Hstep.
  entailer!.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_4 : p051_remove_vowels_entail_wit_2_4.
Proof.
  pre_process.
  grab Hc ((Znth i (app l (cons 0 nil)) 0) = 73).
  assert (Hi : 0 <= i < Zlength l) by lia.
  build_snoc_lemma Hsnoc.
  assert (Hstep : remove_vowels_prefix (i + 1) l = remove_vowels_prefix i l).
  {
    unfold remove_vowels_prefix.
    change (remove_vowels_list (sublist 0 (i + 1) l) = remove_vowels_list (sublist 0 i l)).
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single (d := 0) i l) by lia.
    rewrite Hsnoc.
    unfold is_vowel.
    rewrite Hc.
    reflexivity.
  }
  rewrite Hstep.
  entailer!.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_5 : p051_remove_vowels_entail_wit_2_5.
Proof.
  pre_process.
  grab Hc ((Znth i (app l (cons 0 nil)) 0) = 65).
  assert (Hi : 0 <= i < Zlength l) by lia.
  build_snoc_lemma Hsnoc.
  assert (Hstep : remove_vowels_prefix (i + 1) l = remove_vowels_prefix i l).
  {
    unfold remove_vowels_prefix.
    change (remove_vowels_list (sublist 0 (i + 1) l) = remove_vowels_list (sublist 0 i l)).
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single (d := 0) i l) by lia.
    rewrite Hsnoc.
    unfold is_vowel.
    rewrite Hc.
    reflexivity.
  }
  rewrite Hstep.
  entailer!.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_6 : p051_remove_vowels_entail_wit_2_6.
Proof.
  pre_process.
  grab Hc ((Znth i (app l (cons 0 nil)) 0) = 69).
  assert (Hi : 0 <= i < Zlength l) by lia.
  build_snoc_lemma Hsnoc.
  assert (Hstep : remove_vowels_prefix (i + 1) l = remove_vowels_prefix i l).
  {
    unfold remove_vowels_prefix.
    change (remove_vowels_list (sublist 0 (i + 1) l) = remove_vowels_list (sublist 0 i l)).
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single (d := 0) i l) by lia.
    rewrite Hsnoc.
    unfold is_vowel.
    rewrite Hc.
    reflexivity.
  }
  rewrite Hstep.
  entailer!.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_7 : p051_remove_vowels_entail_wit_2_7.
Proof.
  pre_process.
  grab Hc ((Znth i (app l (cons 0 nil)) 0) = 79).
  assert (Hi : 0 <= i < Zlength l) by lia.
  build_snoc_lemma Hsnoc.
  assert (Hstep : remove_vowels_prefix (i + 1) l = remove_vowels_prefix i l).
  {
    unfold remove_vowels_prefix.
    change (remove_vowels_list (sublist 0 (i + 1) l) = remove_vowels_list (sublist 0 i l)).
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single (d := 0) i l) by lia.
    rewrite Hsnoc.
    unfold is_vowel.
    rewrite Hc.
    reflexivity.
  }
  rewrite Hstep.
  entailer!.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_8 : p051_remove_vowels_entail_wit_2_8.
Proof.
  pre_process.
  grab Hc ((Znth i (app l (cons 0 nil)) 0) = 97).
  assert (Hi : 0 <= i < Zlength l) by lia.
  build_snoc_lemma Hsnoc.
  assert (Hstep : remove_vowels_prefix (i + 1) l = remove_vowels_prefix i l).
  {
    unfold remove_vowels_prefix.
    change (remove_vowels_list (sublist 0 (i + 1) l) = remove_vowels_list (sublist 0 i l)).
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single (d := 0) i l) by lia.
    rewrite Hsnoc.
    unfold is_vowel.
    rewrite Hc.
    reflexivity.
  }
  rewrite Hstep.
  entailer!.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_9 : p051_remove_vowels_entail_wit_2_9.
Proof.
  pre_process.
  grab Hc ((Znth i (app l (cons 0 nil)) 0) = 105).
  assert (Hi : 0 <= i < Zlength l) by lia.
  build_snoc_lemma Hsnoc.
  assert (Hstep : remove_vowels_prefix (i + 1) l = remove_vowels_prefix i l).
  {
    unfold remove_vowels_prefix.
    change (remove_vowels_list (sublist 0 (i + 1) l) = remove_vowels_list (sublist 0 i l)).
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single (d := 0) i l) by lia.
    rewrite Hsnoc.
    unfold is_vowel.
    rewrite Hc.
    reflexivity.
  }
  rewrite Hstep.
  entailer!.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_10 : p051_remove_vowels_entail_wit_2_10.
Proof.
  pre_process.
  grab Hc ((Znth i (app l (cons 0 nil)) 0) = 117).
  assert (Hi : 0 <= i < Zlength l) by lia.
  build_snoc_lemma Hsnoc.
  assert (Hstep : remove_vowels_prefix (i + 1) l = remove_vowels_prefix i l).
  {
    unfold remove_vowels_prefix.
    change (remove_vowels_list (sublist 0 (i + 1) l) = remove_vowels_list (sublist 0 i l)).
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single (d := 0) i l) by lia.
    rewrite Hsnoc.
    unfold is_vowel.
    rewrite Hc.
    reflexivity.
  }
  rewrite Hstep.
  entailer!.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_11 : p051_remove_vowels_entail_wit_2_11.
Proof.
  pre_process.
  grab Hchars (char_range l).
  grab Hnz (forall (k : Z), ((0 <= k /\ k < len) -> Znth k l 0 <> 0)).
  grab Hlen ((Zlength (remove_vowels_prefix i l)) = j).
  grab Hprefix_nz (forall (k_2 : Z), ((0 <= k_2 /\ k_2 < j) -> Znth k_2 (remove_vowels_prefix i l) 0 <> 0)).
  assert (Hi : 0 <= i < Zlength l) by lia.
  assert (Hci_range : 0 <= Znth i (app l (cons 0 nil)) 0 <= 127).
  {
    unfold char_range in Hchars.
    rewrite Znth_app1 by lia.
    apply Hchars.
    lia.
  }
  assert (Hci_nz : Znth i (app l (cons 0 nil)) 0 <> 0).
  {
    rewrite Znth_app1 by lia.
    apply Hnz.
    lia.
  }
  build_snoc_lemma Hsnoc.
  assert (Hcast : signed_last_nbits (Znth i (app l (cons 0 nil)) 0) 8 = Znth i (app l (cons 0 nil)) 0).
  {
    symmetry.
    apply signed_last_nbits_eq.
    lia.
  }
  assert (Hstep :
      remove_vowels_prefix (i + 1) l =
      app (remove_vowels_prefix i l)
          (cons (signed_last_nbits (Znth i (app l (cons 0 nil)) 0) 8) nil)).
  {
    unfold remove_vowels_prefix.
    change (remove_vowels_list (sublist 0 (i + 1) l) =
      app (remove_vowels_list (sublist 0 i l))
          (cons (signed_last_nbits (Znth i (app l (cons 0 nil)) 0) 8) nil)).
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single (d := 0) i l) by lia.
    rewrite Hsnoc.
    unfold is_vowel.
    repeat rewrite Z.eqb_neq by lia.
    simpl.
    rewrite Hcast.
    reflexivity.
  }
  rewrite Hstep.
  split_pure_spatial.
  - entailer!.
    + rewrite Zlength_app, Hlen.
      simpl.
      lia.
    + intros k Hk.
      destruct (Z_lt_ge_dec k j).
      * rewrite app_Znth1 by (rewrite Hlen; lia).
        apply Hprefix_nz.
        lia.
      * assert (k = j) by lia.
        subst k.
        rewrite app_Znth2 by (rewrite Hlen; lia).
        replace (j - Zlength (remove_vowels_prefix i l)) with 0 by lia.
        rewrite Znth0_cons.
        rewrite Hcast.
        exact Hci_nz.
  - entailer!.
Qed.
