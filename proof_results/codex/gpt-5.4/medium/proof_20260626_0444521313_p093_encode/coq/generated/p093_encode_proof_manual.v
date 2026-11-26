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
From SimpleC.EE.CAV.proof_20260626_0444521313_p093_encode Require Import p093_encode_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p093_encode.
Local Open Scope sac.

Lemma proof_of_p093_encode_entail_wit_1 : p093_encode_entail_wit_1.
Proof.
  pre_process.
  subst retval_2.
  sep_apply CharArray.undef_full_to_undef_seg.
  Exists nil.
  rewrite (CharArray.full_empty retval 0).
  split_pure_spatial.
  - cancel (CharArray.undef_seg retval 0 (len + 1)).
    cancel (CharArray.full message_pre (len + 1) (app l (cons 0 nil))).
    cancel ((( &( "n" ) )) # Int  |-> len).
  - split_pures.
    all: try (dump_pre_spatial; easy).
    all: try (dump_pre_spatial; lia).
Qed.

Lemma proof_of_p093_encode_entail_wit_2_1 : p093_encode_entail_wit_2_1.
Proof.
  pre_process.
  assert (Hcurr: encode_char (Znth i l 0) = Znth i (app l (cons 0 nil)) 0 - 32).
  {
    rewrite app_Znth1 by (rewrite H13; lia).
    repeat match goal with
    | Hx : context [Znth i (app l (cons 0 nil)) 0] |- _ =>
        rewrite app_Znth1 in Hx by (rewrite H13; lia)
    end.
    unfold encode_char, swap_case, is_vowel.
    replace (Z.leb 97 (Znth i l 0)) with true by (symmetry; apply Z.leb_le; lia).
    replace (Z.leb (Znth i l 0) 122) with true by (symmetry; apply Z.leb_le; lia).
    replace (Z.eqb (Znth i l 0 - 32) 65) with false by (symmetry; apply Z.eqb_neq; exact H9).
    replace (Z.eqb (Znth i l 0 - 32) 69) with false by (symmetry; apply Z.eqb_neq; exact H8).
    replace (Z.eqb (Znth i l 0 - 32) 73) with false by (symmetry; apply Z.eqb_neq; exact H7).
    replace (Z.eqb (Znth i l 0 - 32) 79) with false by (symmetry; apply Z.eqb_neq; exact H6).
    replace (Z.eqb (Znth i l 0 - 32) 85) with false by (symmetry; apply Z.eqb_neq; exact H5).
    replace (Z.eqb (Znth i l 0 - 32) 97) with false by (symmetry; apply Z.eqb_neq; exact H4).
    replace (Z.eqb (Znth i l 0 - 32) 101) with false by (symmetry; apply Z.eqb_neq; exact H3).
    replace (Z.eqb (Znth i l 0 - 32) 105) with false by (symmetry; apply Z.eqb_neq; exact H2).
    replace (Z.eqb (Znth i l 0 - 32) 111) with false by (symmetry; apply Z.eqb_neq; exact H1).
    replace (Z.eqb (Znth i l 0 - 32) 117) with false by (symmetry; apply Z.eqb_neq; exact H0).
    simpl.
    reflexivity.
    reflexivity.
  }
  Exists (out_l_2 ++ (Znth i (app l (cons 0 nil)) 0 - 32) :: nil).
  split_pure_spatial.
  - cancel (CharArray.full message_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (i + 1)
      (app out_l_2 (cons (Znth i (app l (cons 0 nil)) 0 - 32) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - split_pures.
    + dump_pre_spatial; easy.
    + dump_pre_spatial; easy.
    + dump_pre_spatial; easy.
    + dump_pre_spatial; easy.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil.
      dump_pre_spatial; lia.
    + intros k Hk.
      assert (Hcase: k < i \/ k = i) by lia.
      destruct Hcase as [Hlt | ->].
      * rewrite app_Znth1 by (rewrite H19; lia).
        dump_pre_spatial; auto.
      * rewrite app_Znth2 by (rewrite H19; lia).
        replace (i - Zlength out_l_2) with 0 by (dump_pre_spatial; lia).
        simpl.
        exact Hcurr.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_2 : p093_encode_entail_wit_2_2.
Proof.
  pre_process.
  assert (Hcurr: encode_char (Znth i l 0) = Znth i (app l (cons 0 nil)) 0 + 32).
  {
    rewrite app_Znth1 by (rewrite H13; lia).
    repeat match goal with
    | Hx : context [Znth i (app l (cons 0 nil)) 0] |- _ =>
        rewrite app_Znth1 in Hx by (rewrite H13; lia)
    end.
    unfold encode_char, swap_case, is_vowel.
    replace (Z.leb 97 (Znth i l 0)) with false by (symmetry; apply Z.leb_gt; lia).
    replace (Z.leb 65 (Znth i l 0)) with true by (symmetry; apply Z.leb_le; lia).
    replace (Z.leb (Znth i l 0) 90) with true by (symmetry; apply Z.leb_le; lia).
    replace (Z.eqb (Znth i l 0 + 32) 65) with false by (symmetry; apply Z.eqb_neq; exact H9).
    replace (Z.eqb (Znth i l 0 + 32) 69) with false by (symmetry; apply Z.eqb_neq; exact H8).
    replace (Z.eqb (Znth i l 0 + 32) 73) with false by (symmetry; apply Z.eqb_neq; exact H7).
    replace (Z.eqb (Znth i l 0 + 32) 79) with false by (symmetry; apply Z.eqb_neq; exact H6).
    replace (Z.eqb (Znth i l 0 + 32) 85) with false by (symmetry; apply Z.eqb_neq; exact H5).
    replace (Z.eqb (Znth i l 0 + 32) 97) with false by (symmetry; apply Z.eqb_neq; exact H4).
    replace (Z.eqb (Znth i l 0 + 32) 101) with false by (symmetry; apply Z.eqb_neq; exact H3).
    replace (Z.eqb (Znth i l 0 + 32) 105) with false by (symmetry; apply Z.eqb_neq; exact H2).
    replace (Z.eqb (Znth i l 0 + 32) 111) with false by (symmetry; apply Z.eqb_neq; exact H1).
    replace (Z.eqb (Znth i l 0 + 32) 117) with false by (symmetry; apply Z.eqb_neq; exact H0).
    simpl.
    reflexivity.
    reflexivity.
  }
  Exists (out_l_2 ++ (Znth i (app l (cons 0 nil)) 0 + 32) :: nil).
  split_pure_spatial.
  - cancel (CharArray.full message_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (i + 1)
      (app out_l_2 (cons (Znth i (app l (cons 0 nil)) 0 + 32) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - split_pures.
    + dump_pre_spatial; easy.
    + dump_pre_spatial; easy.
    + dump_pre_spatial; easy.
    + dump_pre_spatial; easy.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil.
      dump_pre_spatial; lia.
    + intros k Hk.
      assert (Hcase: k < i \/ k = i) by lia.
      destruct Hcase as [Hlt | ->].
      * rewrite app_Znth1 by (rewrite H19; lia).
        dump_pre_spatial; auto.
      * rewrite app_Znth2 by (rewrite H19; lia).
        replace (i - Zlength out_l_2) with 0 by (dump_pre_spatial; lia).
        simpl.
        exact Hcurr.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_3 : p093_encode_entail_wit_2_3.
Proof.
  pre_process.
  assert (Hspace: Znth i (app l (cons 0 nil)) 0 = 32).
  {
    match goal with
    | Hpre: problem_93_pre l |- _ =>
        specialize (Hpre i);
        assert (0 <= i < Zlength l) by (dump_pre_spatial; lia);
        specialize (Hpre H)
    end.
    destruct Hpre as [[Hup1 Hup2] | [[Hlo1 Hlo2] | Hsp]]; lia.
  }
  assert (Hcurr: encode_char (Znth i l 0) = signed_last_nbits (Znth i (app l (cons 0 nil)) 0) 8).
  {
    rewrite Hspace.
    unfold encode_char, swap_case, is_vowel.
    replace (Z.leb 97 32) with false by reflexivity.
    replace (Z.leb 65 32) with false by reflexivity.
    vm_compute.
    rewrite signed_last_nbits_eq by lia.
    reflexivity.
  }
  Exists (out_l_2 ++ signed_last_nbits (Znth i (app l (cons 0 nil)) 0) 8 :: nil).
  split_pure_spatial.
  - cancel (CharArray.full message_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (i + 1)
      (app out_l_2 (cons (signed_last_nbits (Znth i (app l (cons 0 nil)) 0) 8) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - split_pures.
    + dump_pre_spatial; easy.
    + dump_pre_spatial; easy.
    + dump_pre_spatial; easy.
    + dump_pre_spatial; easy.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil.
      dump_pre_spatial; lia.
    + intros k Hk.
      assert (Hcase: k < i \/ k = i) by lia.
      destruct Hcase as [Hlt | ->].
      * rewrite app_Znth1 by (rewrite H19; lia).
        dump_pre_spatial; auto.
      * rewrite app_Znth2 by (rewrite H19; lia).
        replace (i - Zlength out_l_2) with 0 by (dump_pre_spatial; lia).
        simpl.
        exact Hcurr.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_4 : p093_encode_entail_wit_2_4.
Proof.
  pre_process.
  match goal with
  | Hpre: problem_93_pre l |- _ =>
      specialize (Hpre i);
      assert (0 <= i < Zlength l) by (dump_pre_spatial; lia);
      specialize (Hpre H)
  end.
  destruct Hpre as [[Hup1 Hup2] | [[Hlo1 Hlo2] | Hsp]]; lia.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_5 : p093_encode_entail_wit_2_5.
Proof.
  pre_process.
  match goal with
  | Hpre: problem_93_pre l |- _ =>
      specialize (Hpre i);
      assert (0 <= i < Zlength l) by (dump_pre_spatial; lia);
      specialize (Hpre H)
  end.
  destruct Hpre as [[Hup1 Hup2] | [[Hlo1 Hlo2] | Hsp]]; lia.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_6 : p093_encode_entail_wit_2_6.
Proof.
  pre_process.
  assert (Hcurr: encode_char (Znth i l 0) = (Znth i (app l (cons 0 nil)) 0 + 32) + 2).
  {
    rewrite app_Znth1 by (rewrite H13; lia).
    repeat match goal with
    | Hx : context [Znth i (app l (cons 0 nil)) 0] |- _ =>
        rewrite app_Znth1 in Hx by (rewrite H13; lia)
    end.
    unfold encode_char, swap_case, is_vowel.
    replace (Z.leb 97 (Znth i l 0)) with false by (symmetry; apply Z.leb_gt; lia).
    replace (Z.leb 65 (Znth i l 0)) with true by (symmetry; apply Z.leb_le; lia).
    replace (Z.leb (Znth i l 0) 90) with true by (symmetry; apply Z.leb_le; lia).
    replace (Z.eqb (Znth i l 0 + 32) 65) with false by (symmetry; apply Z.eqb_neq; exact H8).
    replace (Z.eqb (Znth i l 0 + 32) 69) with false by (symmetry; apply Z.eqb_neq; exact H7).
    replace (Z.eqb (Znth i l 0 + 32) 73) with false by (symmetry; apply Z.eqb_neq; exact H6).
    replace (Z.eqb (Znth i l 0 + 32) 79) with false by (symmetry; apply Z.eqb_neq; exact H5).
    replace (Z.eqb (Znth i l 0 + 32) 85) with false by (symmetry; apply Z.eqb_neq; exact H4).
    replace (Z.eqb (Znth i l 0 + 32) 97) with false by (symmetry; apply Z.eqb_neq; exact H3).
    replace (Z.eqb (Znth i l 0 + 32) 101) with false by (symmetry; apply Z.eqb_neq; exact H2).
    replace (Z.eqb (Znth i l 0 + 32) 105) with false by (symmetry; apply Z.eqb_neq; exact H1).
    replace (Z.eqb (Znth i l 0 + 32) 111) with true by (symmetry; apply Z.eqb_eq; lia).
    simpl.
    reflexivity.
    reflexivity.
  }
  Exists (out_l_2 ++ ((Znth i (app l (cons 0 nil)) 0 + 32) + 2) :: nil).
  split_pure_spatial.
  - cancel (CharArray.full message_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (i + 1)
      (app out_l_2 (cons ((Znth i (app l (cons 0 nil)) 0 + 32) + 2) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - split_pures.
    + dump_pre_spatial; easy.
    + dump_pre_spatial; easy.
    + dump_pre_spatial; easy.
    + dump_pre_spatial; easy.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil.
      dump_pre_spatial; lia.
    + intros k Hk.
      assert (Hcase: k < i \/ k = i) by lia.
      destruct Hcase as [Hlt | ->].
      * rewrite app_Znth1 by (rewrite H19; lia).
        dump_pre_spatial; auto.
      * rewrite app_Znth2 by (rewrite H19; lia).
        replace (i - Zlength out_l_2) with 0 by (dump_pre_spatial; lia).
        simpl.
        exact Hcurr.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_7 : p093_encode_entail_wit_2_7.
Proof.
  pre_process.
  assert (Hcurr: encode_char (Znth i l 0) = (Znth i (app l (cons 0 nil)) 0 + 32) + 2).
  {
    rewrite app_Znth1 by (rewrite H13; lia).
    repeat match goal with
    | Hx : context [Znth i (app l (cons 0 nil)) 0] |- _ =>
        rewrite app_Znth1 in Hx by (rewrite H13; lia)
    end.
    unfold encode_char, swap_case, is_vowel.
    replace (Z.leb 97 (Znth i l 0)) with false by (symmetry; apply Z.leb_gt; lia).
    replace (Z.leb 65 (Znth i l 0)) with true by (symmetry; apply Z.leb_le; lia).
    replace (Z.leb (Znth i l 0) 90) with true by (symmetry; apply Z.leb_le; lia).
    assert (Hvtrue : is_vowel (Znth i l 0 + 32) = true).
    { unfold is_vowel; repeat (destruct Z.eqb_spec; try lia); reflexivity. }
    rewrite Hvtrue.
    simpl.
    reflexivity.
  }
  Exists (out_l_2 ++ ((Znth i (app l (cons 0 nil)) 0 + 32) + 2) :: nil).
  split_pure_spatial.
  - cancel (CharArray.full message_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (i + 1)
      (app out_l_2 (cons ((Znth i (app l (cons 0 nil)) 0 + 32) + 2) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - split_pures.
    + dump_pre_spatial; easy.
    + dump_pre_spatial; easy.
    + dump_pre_spatial; easy.
    + dump_pre_spatial; easy.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil.
      dump_pre_spatial; lia.
    + intros k Hk.
      assert (Hcase: k < i \/ k = i) by lia.
      destruct Hcase as [Hlt | ->].
      * rewrite app_Znth1 by (rewrite H19; lia).
        dump_pre_spatial; auto.
      * rewrite app_Znth2 by (rewrite H19; lia).
        replace (i - Zlength out_l_2) with 0 by (dump_pre_spatial; lia).
        simpl.
        exact Hcurr.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_8 : p093_encode_entail_wit_2_8.
Proof.
  pre_process.
  assert (Hcurr: encode_char (Znth i l 0) = (Znth i (app l (cons 0 nil)) 0 - 32) + 2).
  {
    rewrite app_Znth1 by (rewrite H13; lia).
    repeat match goal with
    | Hx : context [Znth i (app l (cons 0 nil)) 0] |- _ =>
        rewrite app_Znth1 in Hx by (rewrite H13; lia)
    end.
    unfold encode_char, swap_case, is_vowel.
    replace (Z.leb 97 (Znth i l 0)) with true by (symmetry; apply Z.leb_le; lia).
    replace (Z.leb (Znth i l 0) 122) with true by (symmetry; apply Z.leb_le; lia).
    assert (Hvtrue : is_vowel (Znth i l 0 - 32) = true).
    { unfold is_vowel; repeat (destruct Z.eqb_spec; try lia); reflexivity. }
    rewrite Hvtrue.
    simpl.
    reflexivity.
  }
  Exists (out_l_2 ++ ((Znth i (app l (cons 0 nil)) 0 - 32) + 2) :: nil).
  split_pure_spatial.
  - cancel (CharArray.full message_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (i + 1)
      (app out_l_2 (cons ((Znth i (app l (cons 0 nil)) 0 - 32) + 2) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - split_pures.
    + dump_pre_spatial; easy.
    + dump_pre_spatial; easy.
    + dump_pre_spatial; easy.
    + dump_pre_spatial; easy.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil.
      dump_pre_spatial; lia.
    + intros k Hk.
      assert (Hcase: k < i \/ k = i) by lia.
      destruct Hcase as [Hlt | ->].
      * rewrite app_Znth1 by (rewrite H19; lia).
        dump_pre_spatial; auto.
      * rewrite app_Znth2 by (rewrite H19; lia).
        replace (i - Zlength out_l_2) with 0 by (dump_pre_spatial; lia).
        simpl.
        exact Hcurr.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_9 : p093_encode_entail_wit_2_9.
Proof.
  pre_process.
  assert (Hcurr: encode_char (Znth i l 0) = (Znth i (app l (cons 0 nil)) 0 - 32) + 2).
  {
    rewrite app_Znth1 by (rewrite H13; lia).
    repeat match goal with
    | Hx : context [Znth i (app l (cons 0 nil)) 0] |- _ =>
        rewrite app_Znth1 in Hx by (rewrite H13; lia)
    end.
    unfold encode_char, swap_case, is_vowel.
    replace (Z.leb 97 (Znth i l 0)) with true by (symmetry; apply Z.leb_le; lia).
    replace (Z.leb (Znth i l 0) 122) with true by (symmetry; apply Z.leb_le; lia).
    assert (Hvtrue : is_vowel (Znth i l 0 - 32) = true).
    { unfold is_vowel; repeat (destruct Z.eqb_spec; try lia); reflexivity. }
    rewrite Hvtrue.
    simpl.
    reflexivity.
  }
  Exists (out_l_2 ++ ((Znth i (app l (cons 0 nil)) 0 - 32) + 2) :: nil).
  split_pure_spatial.
  - cancel (CharArray.full message_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (i + 1)
      (app out_l_2 (cons ((Znth i (app l (cons 0 nil)) 0 - 32) + 2) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - split_pures.
    + dump_pre_spatial; easy.
    + dump_pre_spatial; easy.
    + dump_pre_spatial; easy.
    + dump_pre_spatial; easy.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil.
      dump_pre_spatial; lia.
    + intros k Hk.
      assert (Hcase: k < i \/ k = i) by lia.
      destruct Hcase as [Hlt | ->].
      * rewrite app_Znth1 by (rewrite H19; lia).
        dump_pre_spatial; auto.
      * rewrite app_Znth2 by (rewrite H19; lia).
        replace (i - Zlength out_l_2) with 0 by (dump_pre_spatial; lia).
        simpl.
        exact Hcurr.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_10 : p093_encode_entail_wit_2_10.
Proof.
  pre_process.
  assert (Hcurr: encode_char (Znth i l 0) = (Znth i (app l (cons 0 nil)) 0 - 32) + 2).
  {
    rewrite app_Znth1 by (rewrite H13; lia).
    repeat match goal with
    | Hx : context [Znth i (app l (cons 0 nil)) 0] |- _ =>
        rewrite app_Znth1 in Hx by (rewrite H13; lia)
    end.
    unfold encode_char, swap_case, is_vowel.
    replace (Z.leb 97 (Znth i l 0)) with true by (symmetry; apply Z.leb_le; lia).
    replace (Z.leb (Znth i l 0) 122) with true by (symmetry; apply Z.leb_le; lia).
    assert (Hvtrue : is_vowel (Znth i l 0 - 32) = true).
    { unfold is_vowel; repeat (destruct Z.eqb_spec; try lia); reflexivity. }
    rewrite Hvtrue.
    simpl.
    reflexivity.
  }
  Exists (out_l_2 ++ ((Znth i (app l (cons 0 nil)) 0 - 32) + 2) :: nil).
  split_pure_spatial.
  - cancel (CharArray.full message_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (i + 1)
      (app out_l_2 (cons ((Znth i (app l (cons 0 nil)) 0 - 32) + 2) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - split_pures.
    + dump_pre_spatial; easy.
    + dump_pre_spatial; easy.
    + dump_pre_spatial; easy.
    + dump_pre_spatial; easy.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil.
      dump_pre_spatial; lia.
    + intros k Hk.
      assert (Hcase: k < i \/ k = i) by lia.
      destruct Hcase as [Hlt | ->].
      * rewrite app_Znth1 by (rewrite H19; lia).
        dump_pre_spatial; auto.
      * rewrite app_Znth2 by (rewrite H19; lia).
        replace (i - Zlength out_l_2) with 0 by (dump_pre_spatial; lia).
        simpl.
        exact Hcurr.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_11 : p093_encode_entail_wit_2_11.
Proof.
  pre_process.
  assert (Hcurr: encode_char (Znth i l 0) = (Znth i (app l (cons 0 nil)) 0 - 32) + 2).
  {
    rewrite app_Znth1 by (rewrite H13; lia).
    repeat match goal with
    | Hx : context [Znth i (app l (cons 0 nil)) 0] |- _ =>
        rewrite app_Znth1 in Hx by (rewrite H13; lia)
    end.
    unfold encode_char, swap_case, is_vowel.
    replace (Z.leb 97 (Znth i l 0)) with true by (symmetry; apply Z.leb_le; lia).
    replace (Z.leb (Znth i l 0) 122) with true by (symmetry; apply Z.leb_le; lia).
    assert (Hvtrue : is_vowel (Znth i l 0 - 32) = true).
    { unfold is_vowel; repeat (destruct Z.eqb_spec; try lia); reflexivity. }
    rewrite Hvtrue.
    simpl.
    reflexivity.
  }
  Exists (out_l_2 ++ ((Znth i (app l (cons 0 nil)) 0 - 32) + 2) :: nil).
  split_pure_spatial.
  - cancel (CharArray.full message_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (i + 1)
      (app out_l_2 (cons ((Znth i (app l (cons 0 nil)) 0 - 32) + 2) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - split_pures.
    + dump_pre_spatial; easy.
    + dump_pre_spatial; easy.
    + dump_pre_spatial; easy.
    + dump_pre_spatial; easy.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil.
      dump_pre_spatial; lia.
    + intros k Hk.
      assert (Hcase: k < i \/ k = i) by lia.
      destruct Hcase as [Hlt | ->].
      * rewrite app_Znth1 by (rewrite H19; lia).
        dump_pre_spatial; auto.
      * rewrite app_Znth2 by (rewrite H19; lia).
        replace (i - Zlength out_l_2) with 0 by (dump_pre_spatial; lia).
        simpl.
        exact Hcurr.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_12 : p093_encode_entail_wit_2_12.
Proof.
  pre_process.
  assert (Hcurr: encode_char (Znth i l 0) = (Znth i (app l (cons 0 nil)) 0 - 32) + 2).
  {
    rewrite app_Znth1 by (rewrite H13; lia).
    repeat match goal with
    | Hx : context [Znth i (app l (cons 0 nil)) 0] |- _ =>
        rewrite app_Znth1 in Hx by (rewrite H13; lia)
    end.
    unfold encode_char, swap_case, is_vowel.
    replace (Z.leb 97 (Znth i l 0)) with true by (symmetry; apply Z.leb_le; lia).
    replace (Z.leb (Znth i l 0) 122) with true by (symmetry; apply Z.leb_le; lia).
    assert (Hvtrue : is_vowel (Znth i l 0 - 32) = true).
    { unfold is_vowel; repeat (destruct Z.eqb_spec; try lia); reflexivity. }
    rewrite Hvtrue.
    simpl.
    reflexivity.
  }
  Exists (out_l_2 ++ ((Znth i (app l (cons 0 nil)) 0 - 32) + 2) :: nil).
  split_pure_spatial.
  - cancel (CharArray.full message_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (i + 1)
      (app out_l_2 (cons ((Znth i (app l (cons 0 nil)) 0 - 32) + 2) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - split_pures.
    + dump_pre_spatial; easy.
    + dump_pre_spatial; easy.
    + dump_pre_spatial; easy.
    + dump_pre_spatial; easy.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil.
      dump_pre_spatial; lia.
    + intros k Hk.
      assert (Hcase: k < i \/ k = i) by lia.
      destruct Hcase as [Hlt | ->].
      * rewrite app_Znth1 by (rewrite H19; lia).
        dump_pre_spatial; auto.
      * rewrite app_Znth2 by (rewrite H19; lia).
        replace (i - Zlength out_l_2) with 0 by (dump_pre_spatial; lia).
        simpl.
        exact Hcurr.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_13 : p093_encode_entail_wit_2_13.
Proof.
  pre_process.
  assert (Hcurr: encode_char (Znth i l 0) = (Znth i (app l (cons 0 nil)) 0 + 32) + 2).
  {
    rewrite app_Znth1 by (rewrite H13; lia).
    repeat match goal with
    | Hx : context [Znth i (app l (cons 0 nil)) 0] |- _ =>
        rewrite app_Znth1 in Hx by (rewrite H13; lia)
    end.
    unfold encode_char, swap_case, is_vowel.
    replace (Z.leb 97 (Znth i l 0)) with false by (symmetry; apply Z.leb_gt; lia).
    replace (Z.leb 65 (Znth i l 0)) with true by (symmetry; apply Z.leb_le; lia).
    replace (Z.leb (Znth i l 0) 90) with true by (symmetry; apply Z.leb_le; lia).
    assert (Hvtrue : is_vowel (Znth i l 0 + 32) = true).
    { unfold is_vowel; repeat (destruct Z.eqb_spec; try lia); reflexivity. }
    rewrite Hvtrue.
    simpl.
    reflexivity.
  }
  Exists (out_l_2 ++ ((Znth i (app l (cons 0 nil)) 0 + 32) + 2) :: nil).
  split_pure_spatial.
  - cancel (CharArray.full message_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (i + 1)
      (app out_l_2 (cons ((Znth i (app l (cons 0 nil)) 0 + 32) + 2) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - split_pures.
    + dump_pre_spatial; easy.
    + dump_pre_spatial; easy.
    + dump_pre_spatial; easy.
    + dump_pre_spatial; easy.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil.
      dump_pre_spatial; lia.
    + intros k Hk.
      assert (Hcase: k < i \/ k = i) by lia.
      destruct Hcase as [Hlt | ->].
      * rewrite app_Znth1 by (rewrite H19; lia).
        dump_pre_spatial; auto.
      * rewrite app_Znth2 by (rewrite H19; lia).
        replace (i - Zlength out_l_2) with 0 by (dump_pre_spatial; lia).
        simpl.
        exact Hcurr.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_14 : p093_encode_entail_wit_2_14.
Proof.
  pre_process.
  assert (Hcurr: encode_char (Znth i l 0) = (Znth i (app l (cons 0 nil)) 0 + 32) + 2).
  {
    rewrite app_Znth1 by (rewrite H13; lia).
    repeat match goal with
    | Hx : context [Znth i (app l (cons 0 nil)) 0] |- _ =>
        rewrite app_Znth1 in Hx by (rewrite H13; lia)
    end.
    unfold encode_char, swap_case, is_vowel.
    replace (Z.leb 97 (Znth i l 0)) with false by (symmetry; apply Z.leb_gt; lia).
    replace (Z.leb 65 (Znth i l 0)) with true by (symmetry; apply Z.leb_le; lia).
    replace (Z.leb (Znth i l 0) 90) with true by (symmetry; apply Z.leb_le; lia).
    assert (Hvtrue : is_vowel (Znth i l 0 + 32) = true).
    { unfold is_vowel; repeat (destruct Z.eqb_spec; try lia); reflexivity. }
    rewrite Hvtrue.
    simpl.
    reflexivity.
  }
  Exists (out_l_2 ++ ((Znth i (app l (cons 0 nil)) 0 + 32) + 2) :: nil).
  split_pure_spatial.
  - cancel (CharArray.full message_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (i + 1)
      (app out_l_2 (cons ((Znth i (app l (cons 0 nil)) 0 + 32) + 2) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - split_pures.
    + dump_pre_spatial; easy.
    + dump_pre_spatial; easy.
    + dump_pre_spatial; easy.
    + dump_pre_spatial; easy.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil.
      dump_pre_spatial; lia.
    + intros k Hk.
      assert (Hcase: k < i \/ k = i) by lia.
      destruct Hcase as [Hlt | ->].
      * rewrite app_Znth1 by (rewrite H19; lia).
        dump_pre_spatial; auto.
      * rewrite app_Znth2 by (rewrite H19; lia).
        replace (i - Zlength out_l_2) with 0 by (dump_pre_spatial; lia).
        simpl.
        exact Hcurr.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_15 : p093_encode_entail_wit_2_15.
Proof.
  pre_process.
  assert (Hcurr: encode_char (Znth i l 0) = (Znth i (app l (cons 0 nil)) 0 + 32) + 2).
  {
    rewrite app_Znth1 by (rewrite H13; lia).
    repeat match goal with
    | Hx : context [Znth i (app l (cons 0 nil)) 0] |- _ =>
        rewrite app_Znth1 in Hx by (rewrite H13; lia)
    end.
    unfold encode_char, swap_case, is_vowel.
    replace (Z.leb 97 (Znth i l 0)) with false by (symmetry; apply Z.leb_gt; lia).
    replace (Z.leb 65 (Znth i l 0)) with true by (symmetry; apply Z.leb_le; lia).
    replace (Z.leb (Znth i l 0) 90) with true by (symmetry; apply Z.leb_le; lia).
    assert (Hvtrue : is_vowel (Znth i l 0 + 32) = true).
    { unfold is_vowel; repeat (destruct Z.eqb_spec; try lia); reflexivity. }
    rewrite Hvtrue.
    reflexivity.
  }
  Exists (out_l_2 ++ ((Znth i (app l (cons 0 nil)) 0 + 32) + 2) :: nil).
  split_pure_spatial.
  - cancel (CharArray.full message_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (i + 1)
      (app out_l_2 (cons ((Znth i (app l (cons 0 nil)) 0 + 32) + 2) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - split_pures.
    + dump_pre_spatial; easy.
    + dump_pre_spatial; easy.
    + dump_pre_spatial; easy.
    + dump_pre_spatial; easy.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil.
      dump_pre_spatial; lia.
    + intros k Hk.
      assert (Hcase: k < i \/ k = i) by lia.
      destruct Hcase as [Hlt | ->].
      * rewrite app_Znth1 by (dump_pre_spatial; lia).
        dump_pre_spatial; auto.
      * rewrite app_Znth2 by (dump_pre_spatial; lia).
        replace (i - Zlength out_l_2) with 0 by (dump_pre_spatial; lia).
        simpl.
        exact Hcurr.
Qed.

Lemma proof_of_p093_encode_return_wit_1 : p093_encode_return_wit_1.
Proof.
  pre_process.
  assert (Hi: i = len) by lia.
  subst i.
  Exists out_l_2.
  rewrite (CharArray.undef_seg_empty out (len + 1)).
  rewrite sepcon_emp_equiv.
  split_pure_spatial.
  - cancel (CharArray.full message_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (len + 1) (app out_l_2 (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial; easy.
    + intros k Hk.
      match goal with
      | Hprefix: forall k: Z, 0 <= k < len -> Znth k out_l_2 0 = encode_char (Znth k l 0),
        Hpre: problem_93_pre l |- _ =>
          rewrite Hprefix by lia;
          specialize (Hpre k Hk)
      end.
      unfold encode_char, swap_case, is_vowel.
      destruct Hpre as [[Hup1 Hup2] | [[Hlo1 Hlo2] | Hsp]]; lia.
    + dump_pre_spatial; lia.
    + unfold problem_93_spec.
      split.
      * dump_pre_spatial; lia.
      * intros k Hk.
        dump_pre_spatial.
        auto.
Qed.
