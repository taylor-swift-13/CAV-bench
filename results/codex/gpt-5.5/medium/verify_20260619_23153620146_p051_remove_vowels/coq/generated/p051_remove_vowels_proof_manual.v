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
From SimpleC.EE.CAV.verify_20260619_23153620146_p051_remove_vowels Require Import p051_remove_vowels_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p051_remove_vowels.
Local Open Scope sac.

Lemma proof_of_p051_remove_vowels_entail_wit_1 : p051_remove_vowels_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  subst retval_2.
  rewrite CharArray.full_empty.
  sep_apply_l_atomic (CharArray.undef_full_to_undef_seg retval (len + 1)).
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; simpl; try lia; auto.
Qed. 

Lemma proof_of_p051_remove_vowels_entail_wit_2_1 : p051_remove_vowels_entail_wit_2_1.
Proof.
  pre_process.
  Exists out_l_2.
  assert (Hcur_vowel : is_vowel (Znth i l 0) = true).
  {
    match goal with
    | Hcur : Znth i (app l (cons 0 nil)) 0 = ?v |- _ =>
        rewrite app_Znth1 in Hcur by lia;
        rewrite Hcur;
        unfold is_vowel;
        reflexivity
    end.
  }
  assert (Hstep: firstn (Z.to_nat (i + 1)) l =
                 List.app (firstn (Z.to_nat i) l) (Znth i l 0 :: nil)).
  {
    change (firstn (Z.to_nat (i + 1)) l) with (sublist 0 (i + 1) l).
    change (firstn (Z.to_nat i) l) with (sublist 0 i l).
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    reflexivity.
  }
  assert (Hremove_app: forall xs ys : list Z,
             remove_vowels_list (List.app xs ys) =
             List.app (remove_vowels_list xs) (remove_vowels_list ys)).
  {
    induction xs as [| x xs IH]; intros ys; simpl.
    - reflexivity.
    - destruct (is_vowel x); rewrite IH; reflexivity.
  }
  assert (Hskip: remove_vowels_prefix (i + 1) l =
                 remove_vowels_prefix i l).
  {
    unfold remove_vowels_prefix.
    rewrite Hstep.
    rewrite Hremove_app.
    simpl.
    rewrite Hcur_vowel.
    rewrite app_nil_r.
    reflexivity.
  }
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out j out_l_2).
    cancel (CharArray.undef_seg out j (len + 1)).
  - split_pures; dump_pre_spatial;
      try lia; try assumption; try (rewrite Hskip; assumption).
Qed. 

Lemma proof_of_p051_remove_vowels_entail_wit_2_2 : p051_remove_vowels_entail_wit_2_2.
Proof.
  pre_process.
  Exists out_l_2.
  assert (Hcur_vowel : is_vowel (Znth i l 0) = true).
  {
    match goal with
    | Hcur : Znth i (app l (cons 0 nil)) 0 = ?v |- _ =>
        rewrite app_Znth1 in Hcur by lia;
        rewrite Hcur;
        unfold is_vowel;
        reflexivity
    end.
  }
  assert (Hstep: firstn (Z.to_nat (i + 1)) l =
                 List.app (firstn (Z.to_nat i) l) (Znth i l 0 :: nil)).
  {
    change (firstn (Z.to_nat (i + 1)) l) with (sublist 0 (i + 1) l).
    change (firstn (Z.to_nat i) l) with (sublist 0 i l).
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    reflexivity.
  }
  assert (Hremove_app: forall xs ys : list Z,
             remove_vowels_list (List.app xs ys) =
             List.app (remove_vowels_list xs) (remove_vowels_list ys)).
  {
    induction xs as [| x xs IH]; intros ys; simpl.
    - reflexivity.
    - destruct (is_vowel x); rewrite IH; reflexivity.
  }
  assert (Hskip: remove_vowels_prefix (i + 1) l =
                 remove_vowels_prefix i l).
  {
    unfold remove_vowels_prefix.
    rewrite Hstep.
    rewrite Hremove_app.
    simpl.
    rewrite Hcur_vowel.
    rewrite app_nil_r.
    reflexivity.
  }
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out j out_l_2).
    cancel (CharArray.undef_seg out j (len + 1)).
  - split_pures; dump_pre_spatial;
      try lia; try assumption; try (rewrite Hskip; assumption).
Qed. 

Lemma proof_of_p051_remove_vowels_entail_wit_2_3 : p051_remove_vowels_entail_wit_2_3.
Proof.
  pre_process.
  Exists out_l_2.
  assert (Hcur_vowel : is_vowel (Znth i l 0) = true).
  {
    match goal with
    | Hcur : Znth i (app l (cons 0 nil)) 0 = ?v |- _ =>
        rewrite app_Znth1 in Hcur by lia;
        rewrite Hcur;
        unfold is_vowel;
        reflexivity
    end.
  }
  assert (Hstep: firstn (Z.to_nat (i + 1)) l =
                 List.app (firstn (Z.to_nat i) l) (Znth i l 0 :: nil)).
  {
    change (firstn (Z.to_nat (i + 1)) l) with (sublist 0 (i + 1) l).
    change (firstn (Z.to_nat i) l) with (sublist 0 i l).
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    reflexivity.
  }
  assert (Hremove_app: forall xs ys : list Z,
             remove_vowels_list (List.app xs ys) =
             List.app (remove_vowels_list xs) (remove_vowels_list ys)).
  {
    induction xs as [| x xs IH]; intros ys; simpl.
    - reflexivity.
    - destruct (is_vowel x); rewrite IH; reflexivity.
  }
  assert (Hskip: remove_vowels_prefix (i + 1) l =
                 remove_vowels_prefix i l).
  {
    unfold remove_vowels_prefix.
    rewrite Hstep.
    rewrite Hremove_app.
    simpl.
    rewrite Hcur_vowel.
    rewrite app_nil_r.
    reflexivity.
  }
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out j out_l_2).
    cancel (CharArray.undef_seg out j (len + 1)).
  - split_pures; dump_pre_spatial;
      try lia; try assumption; try (rewrite Hskip; assumption).
Qed. 

Lemma proof_of_p051_remove_vowels_entail_wit_2_4 : p051_remove_vowels_entail_wit_2_4.
Proof.
  pre_process.
  Exists out_l_2.
  assert (Hcur_vowel : is_vowel (Znth i l 0) = true).
  {
    match goal with
    | Hcur : Znth i (app l (cons 0 nil)) 0 = ?v |- _ =>
        rewrite app_Znth1 in Hcur by lia;
        rewrite Hcur;
        unfold is_vowel;
        reflexivity
    end.
  }
  assert (Hstep: firstn (Z.to_nat (i + 1)) l =
                 List.app (firstn (Z.to_nat i) l) (Znth i l 0 :: nil)).
  {
    change (firstn (Z.to_nat (i + 1)) l) with (sublist 0 (i + 1) l).
    change (firstn (Z.to_nat i) l) with (sublist 0 i l).
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    reflexivity.
  }
  assert (Hremove_app: forall xs ys : list Z,
             remove_vowels_list (List.app xs ys) =
             List.app (remove_vowels_list xs) (remove_vowels_list ys)).
  {
    induction xs as [| x xs IH]; intros ys; simpl.
    - reflexivity.
    - destruct (is_vowel x); rewrite IH; reflexivity.
  }
  assert (Hskip: remove_vowels_prefix (i + 1) l =
                 remove_vowels_prefix i l).
  {
    unfold remove_vowels_prefix.
    rewrite Hstep.
    rewrite Hremove_app.
    simpl.
    rewrite Hcur_vowel.
    rewrite app_nil_r.
    reflexivity.
  }
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out j out_l_2).
    cancel (CharArray.undef_seg out j (len + 1)).
  - split_pures; dump_pre_spatial;
      try lia; try assumption; try (rewrite Hskip; assumption).
Qed. 

Lemma proof_of_p051_remove_vowels_entail_wit_2_5 : p051_remove_vowels_entail_wit_2_5.
Proof.
  pre_process.
  Exists out_l_2.
  assert (Hcur_vowel : is_vowel (Znth i l 0) = true).
  {
    match goal with
    | Hcur : Znth i (app l (cons 0 nil)) 0 = ?v |- _ =>
        rewrite app_Znth1 in Hcur by lia;
        rewrite Hcur;
        unfold is_vowel;
        reflexivity
    end.
  }
  assert (Hstep: firstn (Z.to_nat (i + 1)) l =
                 List.app (firstn (Z.to_nat i) l) (Znth i l 0 :: nil)).
  {
    change (firstn (Z.to_nat (i + 1)) l) with (sublist 0 (i + 1) l).
    change (firstn (Z.to_nat i) l) with (sublist 0 i l).
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    reflexivity.
  }
  assert (Hremove_app: forall xs ys : list Z,
             remove_vowels_list (List.app xs ys) =
             List.app (remove_vowels_list xs) (remove_vowels_list ys)).
  {
    induction xs as [| x xs IH]; intros ys; simpl.
    - reflexivity.
    - destruct (is_vowel x); rewrite IH; reflexivity.
  }
  assert (Hskip: remove_vowels_prefix (i + 1) l =
                 remove_vowels_prefix i l).
  {
    unfold remove_vowels_prefix.
    rewrite Hstep.
    rewrite Hremove_app.
    simpl.
    rewrite Hcur_vowel.
    rewrite app_nil_r.
    reflexivity.
  }
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out j out_l_2).
    cancel (CharArray.undef_seg out j (len + 1)).
  - split_pures; dump_pre_spatial;
      try lia; try assumption; try (rewrite Hskip; assumption).
Qed. 

Lemma proof_of_p051_remove_vowels_entail_wit_2_6 : p051_remove_vowels_entail_wit_2_6.
Proof.
  pre_process.
  Exists out_l_2.
  assert (Hcur_vowel : is_vowel (Znth i l 0) = true).
  {
    match goal with
    | Hcur : Znth i (app l (cons 0 nil)) 0 = ?v |- _ =>
        rewrite app_Znth1 in Hcur by lia;
        rewrite Hcur;
        unfold is_vowel;
        reflexivity
    end.
  }
  assert (Hstep: firstn (Z.to_nat (i + 1)) l =
                 List.app (firstn (Z.to_nat i) l) (Znth i l 0 :: nil)).
  {
    change (firstn (Z.to_nat (i + 1)) l) with (sublist 0 (i + 1) l).
    change (firstn (Z.to_nat i) l) with (sublist 0 i l).
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    reflexivity.
  }
  assert (Hremove_app: forall xs ys : list Z,
             remove_vowels_list (List.app xs ys) =
             List.app (remove_vowels_list xs) (remove_vowels_list ys)).
  {
    induction xs as [| x xs IH]; intros ys; simpl.
    - reflexivity.
    - destruct (is_vowel x); rewrite IH; reflexivity.
  }
  assert (Hskip: remove_vowels_prefix (i + 1) l =
                 remove_vowels_prefix i l).
  {
    unfold remove_vowels_prefix.
    rewrite Hstep.
    rewrite Hremove_app.
    simpl.
    rewrite Hcur_vowel.
    rewrite app_nil_r.
    reflexivity.
  }
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out j out_l_2).
    cancel (CharArray.undef_seg out j (len + 1)).
  - split_pures; dump_pre_spatial;
      try lia; try assumption; try (rewrite Hskip; assumption).
Qed. 

Lemma proof_of_p051_remove_vowels_entail_wit_2_7 : p051_remove_vowels_entail_wit_2_7.
Proof.
  pre_process.
  Exists out_l_2.
  assert (Hcur_vowel : is_vowel (Znth i l 0) = true).
  {
    match goal with
    | Hcur : Znth i (app l (cons 0 nil)) 0 = ?v |- _ =>
        rewrite app_Znth1 in Hcur by lia;
        rewrite Hcur;
        unfold is_vowel;
        reflexivity
    end.
  }
  assert (Hstep: firstn (Z.to_nat (i + 1)) l =
                 List.app (firstn (Z.to_nat i) l) (Znth i l 0 :: nil)).
  {
    change (firstn (Z.to_nat (i + 1)) l) with (sublist 0 (i + 1) l).
    change (firstn (Z.to_nat i) l) with (sublist 0 i l).
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    reflexivity.
  }
  assert (Hremove_app: forall xs ys : list Z,
             remove_vowels_list (List.app xs ys) =
             List.app (remove_vowels_list xs) (remove_vowels_list ys)).
  {
    induction xs as [| x xs IH]; intros ys; simpl.
    - reflexivity.
    - destruct (is_vowel x); rewrite IH; reflexivity.
  }
  assert (Hskip: remove_vowels_prefix (i + 1) l =
                 remove_vowels_prefix i l).
  {
    unfold remove_vowels_prefix.
    rewrite Hstep.
    rewrite Hremove_app.
    simpl.
    rewrite Hcur_vowel.
    rewrite app_nil_r.
    reflexivity.
  }
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out j out_l_2).
    cancel (CharArray.undef_seg out j (len + 1)).
  - split_pures; dump_pre_spatial;
      try lia; try assumption; try (rewrite Hskip; assumption).
Qed. 

Lemma proof_of_p051_remove_vowels_entail_wit_2_8 : p051_remove_vowels_entail_wit_2_8.
Proof.
  pre_process.
  Exists out_l_2.
  assert (Hcur_vowel : is_vowel (Znth i l 0) = true).
  {
    match goal with
    | Hcur : Znth i (app l (cons 0 nil)) 0 = ?v |- _ =>
        rewrite app_Znth1 in Hcur by lia;
        rewrite Hcur;
        unfold is_vowel;
        reflexivity
    end.
  }
  assert (Hstep: firstn (Z.to_nat (i + 1)) l =
                 List.app (firstn (Z.to_nat i) l) (Znth i l 0 :: nil)).
  {
    change (firstn (Z.to_nat (i + 1)) l) with (sublist 0 (i + 1) l).
    change (firstn (Z.to_nat i) l) with (sublist 0 i l).
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    reflexivity.
  }
  assert (Hremove_app: forall xs ys : list Z,
             remove_vowels_list (List.app xs ys) =
             List.app (remove_vowels_list xs) (remove_vowels_list ys)).
  {
    induction xs as [| x xs IH]; intros ys; simpl.
    - reflexivity.
    - destruct (is_vowel x); rewrite IH; reflexivity.
  }
  assert (Hskip: remove_vowels_prefix (i + 1) l =
                 remove_vowels_prefix i l).
  {
    unfold remove_vowels_prefix.
    rewrite Hstep.
    rewrite Hremove_app.
    simpl.
    rewrite Hcur_vowel.
    rewrite app_nil_r.
    reflexivity.
  }
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out j out_l_2).
    cancel (CharArray.undef_seg out j (len + 1)).
  - split_pures; dump_pre_spatial;
      try lia; try assumption; try (rewrite Hskip; assumption).
Qed. 

Lemma proof_of_p051_remove_vowels_entail_wit_2_9 : p051_remove_vowels_entail_wit_2_9.
Proof.
  pre_process.
  Exists out_l_2.
  assert (Hcur_vowel : is_vowel (Znth i l 0) = true).
  {
    match goal with
    | Hcur : Znth i (app l (cons 0 nil)) 0 = ?v |- _ =>
        rewrite app_Znth1 in Hcur by lia;
        rewrite Hcur;
        unfold is_vowel;
        reflexivity
    end.
  }
  assert (Hstep: firstn (Z.to_nat (i + 1)) l =
                 List.app (firstn (Z.to_nat i) l) (Znth i l 0 :: nil)).
  {
    change (firstn (Z.to_nat (i + 1)) l) with (sublist 0 (i + 1) l).
    change (firstn (Z.to_nat i) l) with (sublist 0 i l).
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    reflexivity.
  }
  assert (Hremove_app: forall xs ys : list Z,
             remove_vowels_list (List.app xs ys) =
             List.app (remove_vowels_list xs) (remove_vowels_list ys)).
  {
    induction xs as [| x xs IH]; intros ys; simpl.
    - reflexivity.
    - destruct (is_vowel x); rewrite IH; reflexivity.
  }
  assert (Hskip: remove_vowels_prefix (i + 1) l =
                 remove_vowels_prefix i l).
  {
    unfold remove_vowels_prefix.
    rewrite Hstep.
    rewrite Hremove_app.
    simpl.
    rewrite Hcur_vowel.
    rewrite app_nil_r.
    reflexivity.
  }
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out j out_l_2).
    cancel (CharArray.undef_seg out j (len + 1)).
  - split_pures; dump_pre_spatial;
      try lia; try assumption; try (rewrite Hskip; assumption).
Qed. 

Lemma proof_of_p051_remove_vowels_entail_wit_2_10 : p051_remove_vowels_entail_wit_2_10.
Proof.
  pre_process.
  Exists out_l_2.
  assert (Hcur_vowel : is_vowel (Znth i l 0) = true).
  {
    match goal with
    | Hcur : Znth i (app l (cons 0 nil)) 0 = ?v |- _ =>
        rewrite app_Znth1 in Hcur by lia;
        rewrite Hcur;
        unfold is_vowel;
        reflexivity
    end.
  }
  assert (Hstep: firstn (Z.to_nat (i + 1)) l =
                 List.app (firstn (Z.to_nat i) l) (Znth i l 0 :: nil)).
  {
    change (firstn (Z.to_nat (i + 1)) l) with (sublist 0 (i + 1) l).
    change (firstn (Z.to_nat i) l) with (sublist 0 i l).
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    reflexivity.
  }
  assert (Hremove_app: forall xs ys : list Z,
             remove_vowels_list (List.app xs ys) =
             List.app (remove_vowels_list xs) (remove_vowels_list ys)).
  {
    induction xs as [| x xs IH]; intros ys; simpl.
    - reflexivity.
    - destruct (is_vowel x); rewrite IH; reflexivity.
  }
  assert (Hskip: remove_vowels_prefix (i + 1) l =
                 remove_vowels_prefix i l).
  {
    unfold remove_vowels_prefix.
    rewrite Hstep.
    rewrite Hremove_app.
    simpl.
    rewrite Hcur_vowel.
    rewrite app_nil_r.
    reflexivity.
  }
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out j out_l_2).
    cancel (CharArray.undef_seg out j (len + 1)).
  - split_pures; dump_pre_spatial;
      try lia; try assumption; try (rewrite Hskip; assumption).
Qed. 

Lemma proof_of_p051_remove_vowels_entail_wit_2_11 : p051_remove_vowels_entail_wit_2_11.
Proof.
  pre_process.
  repeat match goal with
  | Hcur : context [Znth i (app l (cons 0 nil)) 0] |- _ =>
      rewrite app_Znth1 in Hcur by lia
  end.
  assert (Hnot_vowel : is_vowel (Znth i l 0) = false).
  {
    unfold is_vowel.
    destruct (Z.eqb (Znth i l 0) 65) eqn:E65;
      [apply Z.eqb_eq in E65; contradiction | simpl].
    destruct (Z.eqb (Znth i l 0) 69) eqn:E69;
      [apply Z.eqb_eq in E69; contradiction | simpl].
    destruct (Z.eqb (Znth i l 0) 73) eqn:E73;
      [apply Z.eqb_eq in E73; contradiction | simpl].
    destruct (Z.eqb (Znth i l 0) 79) eqn:E79;
      [apply Z.eqb_eq in E79; contradiction | simpl].
    destruct (Z.eqb (Znth i l 0) 85) eqn:E85;
      [apply Z.eqb_eq in E85; contradiction | simpl].
    destruct (Z.eqb (Znth i l 0) 97) eqn:E97;
      [apply Z.eqb_eq in E97; contradiction | simpl].
    destruct (Z.eqb (Znth i l 0) 101) eqn:E101;
      [apply Z.eqb_eq in E101; contradiction | simpl].
    destruct (Z.eqb (Znth i l 0) 105) eqn:E105;
      [apply Z.eqb_eq in E105; contradiction | simpl].
    destruct (Z.eqb (Znth i l 0) 111) eqn:E111;
      [apply Z.eqb_eq in E111; contradiction | simpl].
    destruct (Z.eqb (Znth i l 0) 117) eqn:E117;
      [apply Z.eqb_eq in E117; contradiction | simpl].
    reflexivity.
  }
  assert (Hrange : 0 <= Znth i l 0 <= 127).
  {
    match goal with
    | Hchar : char_range l |- _ =>
        unfold char_range in Hchar;
        apply Hchar;
        lia
    end.
  }
  assert (Hsigned : signed_last_nbits (Znth i l 0) 8 = Znth i l 0).
  {
    apply signed_last_nbits_eq; lia.
  }
  assert (Hstep: firstn (Z.to_nat (i + 1)) l =
                 List.app (firstn (Z.to_nat i) l) (Znth i l 0 :: nil)).
  {
    change (firstn (Z.to_nat (i + 1)) l) with (sublist 0 (i + 1) l).
    change (firstn (Z.to_nat i) l) with (sublist 0 i l).
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    reflexivity.
  }
  assert (Hremove_app: forall xs ys : list Z,
             remove_vowels_list (List.app xs ys) =
             List.app (remove_vowels_list xs) (remove_vowels_list ys)).
  {
    induction xs as [| x xs IH]; intros ys; simpl.
    - reflexivity.
    - destruct (is_vowel x); rewrite IH; reflexivity.
  }
  assert (Happend: remove_vowels_prefix (i + 1) l =
                   List.app out_l_2 (Znth i l 0 :: nil)).
  {
    unfold remove_vowels_prefix.
    rewrite Hstep.
    rewrite Hremove_app.
    simpl.
    rewrite Hnot_vowel.
    change (remove_vowels_list (firstn (Z.to_nat i) l))
      with (remove_vowels_prefix i l).
    match goal with
    | Hout : out_l_2 = remove_vowels_prefix i l |- _ =>
        rewrite <- Hout;
        reflexivity
    end.
  }
  rewrite app_Znth1 by lia.
  rewrite Hsigned.
  Exists (List.app out_l_2 (Znth i l 0 :: nil)).
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (j + 1)
              (app out_l_2 (cons (Znth i l 0) nil))).
    cancel (CharArray.undef_seg out (j + 1) (len + 1)).
  - split_pures; dump_pre_spatial;
      try solve [
        lia
      | assumption
      | rewrite Zlength_app_cons; lia
      | rewrite Happend; rewrite Zlength_app_cons; lia
      | rewrite Happend; reflexivity
      ].
    intros k Hk.
    destruct (Z_lt_ge_dec k j) as [Hlt | Hge].
    + rewrite (app_Znth1 0 out_l_2 (Znth i l 0 :: nil) k)
        by (rewrite H17; lia).
      apply H23; lia.
    + assert (k = j) by lia.
      subst k.
      rewrite (app_Znth2 0 out_l_2 (Znth i l 0 :: nil) j)
        by (rewrite H17; lia).
      rewrite H17.
      replace (j - j) with 0 by lia.
      simpl.
      apply H22; lia.
Qed. 

Lemma proof_of_p051_remove_vowels_entail_wit_3 : p051_remove_vowels_entail_wit_3.
Proof.
  pre_process.
  assert (Hi_eq : i = len) by lia.
  subst i.
  assert (Hvowel_eq: forall z,
             0 <= z <= 127 ->
             is_vowel_nat
               (string_bridge.ascii_of z) =
             is_vowel z).
  {
    intros z Hz.
    unfold is_vowel.
    destruct (Z.eqb z 65) eqn:E65;
      [apply Z.eqb_eq in E65; subst; reflexivity | simpl].
    destruct (Z.eqb z 69) eqn:E69;
      [apply Z.eqb_eq in E69; subst; reflexivity | simpl].
    destruct (Z.eqb z 73) eqn:E73;
      [apply Z.eqb_eq in E73; subst; reflexivity | simpl].
    destruct (Z.eqb z 79) eqn:E79;
      [apply Z.eqb_eq in E79; subst; reflexivity | simpl].
    destruct (Z.eqb z 85) eqn:E85;
      [apply Z.eqb_eq in E85; subst; reflexivity | simpl].
    destruct (Z.eqb z 97) eqn:E97;
      [apply Z.eqb_eq in E97; subst; reflexivity | simpl].
    destruct (Z.eqb z 101) eqn:E101;
      [apply Z.eqb_eq in E101; subst; reflexivity | simpl].
    destruct (Z.eqb z 105) eqn:E105;
      [apply Z.eqb_eq in E105; subst; reflexivity | simpl].
    destruct (Z.eqb z 111) eqn:E111;
      [apply Z.eqb_eq in E111; subst; reflexivity | simpl].
    destruct (Z.eqb z 117) eqn:E117;
      [apply Z.eqb_eq in E117; subst; reflexivity | simpl].
    unfold is_vowel_nat, string_bridge.ascii_of.
    destruct (ascii_of_nat (Z.to_nat z)) eqn:Ha;
      repeat match goal with b : bool |- _ => destruct b end;
      simpl;
      try reflexivity;
      exfalso;
      apply f_equal with (f := nat_of_ascii) in Ha;
      rewrite nat_ascii_embedding in Ha by
        (apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia; lia);
      simpl in Ha;
      apply f_equal with (f := Z.of_nat) in Ha;
      rewrite Z2Nat.id in Ha by lia;
      simpl in Ha;
      lia.
  }
  assert (Hbridge: forall s,
             char_range s ->
             string_bridge.string_of_list
               (remove_vowels_list s) =
             filter_string (fun c => negb (is_vowel_nat c))
               (string_bridge.string_of_list s)).
  {
    induction s as [| z zs IH]; intros Hr; simpl.
    - reflexivity.
    - assert (Hzrange : 0 <= z <= 127).
      {
        unfold char_range in Hr.
        assert (Hidx0 : 0 <= 0 < Zlength (z :: zs)).
        {
          rewrite Zlength_cons.
          pose proof (Zlength_nonneg zs).
          lia.
        }
        specialize (Hr 0 Hidx0).
        rewrite Znth0_cons in Hr.
        exact Hr.
      }
      assert (Htail : char_range zs).
      {
        unfold char_range in *.
        intros k Hk.
        assert (Hidx : 0 <= k + 1 < Zlength (z :: zs)).
        {
          rewrite Zlength_cons; lia.
        }
        specialize (Hr (k + 1) Hidx).
        rewrite Znth_cons in Hr by lia.
        replace (k + 1 - 1) with k in Hr by lia.
        exact Hr.
      }
      specialize (IH Htail).
      rewrite Hvowel_eq by exact Hzrange.
      destruct (is_vowel z); simpl; rewrite ?IH; reflexivity.
  }
  assert (Hprefix_all : remove_vowels_prefix len l = remove_vowels_list l).
  {
    unfold remove_vowels_prefix.
    change (firstn (Z.to_nat len) l) with (sublist 0 len l).
    rewrite (sublist_self l len) by lia.
    reflexivity.
  }
  assert (Hspec : problem_51_spec l out_l_2).
  {
    unfold problem_51_spec.
    match goal with
    | Hout : out_l_2 = remove_vowels_prefix len l |- _ =>
        rewrite Hout
    end.
    rewrite Hprefix_all.
    apply Hbridge.
    assumption.
  }
  Exists out_l_2.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (j + 1) (app out_l_2 (cons 0 nil))).
    cancel (CharArray.undef_seg out (j + 1) (len + 1)).
  - split_pures; dump_pre_spatial;
      try lia; try assumption; try exact Hspec.
Qed. 

Lemma proof_of_p051_remove_vowels_return_wit_1 : p051_remove_vowels_return_wit_1.
Proof.
  pre_process.
  Exists out_l_2 j.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (j + 1) (app out_l_2 (cons 0 nil))).
    cancel (CharArray.undef_seg out (j + 1) (len + 1)).
  - split_pures; dump_pre_spatial; try lia; try assumption.
Qed. 
