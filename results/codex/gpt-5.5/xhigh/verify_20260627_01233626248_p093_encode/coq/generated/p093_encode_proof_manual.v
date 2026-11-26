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
From SimpleC.EE.CAV.verify_20260627_01233626248_p093_encode Require Import p093_encode_goal.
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
  Exists (@nil Z).
  subst retval_2.
  sep_apply_l_atomic (CharArray.undef_full_to_undef_seg retval (len + 1)).
  rewrite (CharArray.full_empty retval 0).
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try assumption; try (rewrite Zlength_nil; lia); try lia; intros; lia.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_1 : p093_encode_entail_wit_2_1.
Proof.
  pre_process.
  Exists out_prefix_2.
  split_pure_spatial.
  - cancel (CharArray.full message_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.full out i out_prefix_2).
    cancel (CharArray.undef_seg out i (len + 1)).
  - split_pures; dump_pre_spatial; try assumption; try lia;
    try (
      match goal with H : deps.string_bridge.ascii_range l |- _ =>
        unfold deps.string_bridge.ascii_range in H; pose proof (H i ltac:(lia))
      end;
      match goal with H : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ =>
        pose proof (H i ltac:(lia))
      end;
      match goal with Hlen : Zlength l = len |- _ =>
        replace (Znth i (l ++ 0 :: nil) 0) with (Znth i l 0) in *
          by (rewrite app_Znth1; [reflexivity | rewrite Hlen; lia])
      end;
      unfold deps.p093_encode.encode_char, deps.p093_encode.swap_case, deps.p093_encode.is_vowel;
      repeat match goal with
      | |- context [Z.leb ?a ?b] => destruct (Z.leb_spec a b); simpl
      | |- context [Z.eqb ?a ?b] => destruct (Z.eqb_spec a b); simpl
      end; lia).
Qed.

Lemma proof_of_p093_encode_entail_wit_2_2 : p093_encode_entail_wit_2_2.
Proof.
  pre_process.
  Exists out_prefix_2.
  split_pure_spatial.
  - cancel (CharArray.full message_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.full out i out_prefix_2).
    cancel (CharArray.undef_seg out i (len + 1)).
  - split_pures; dump_pre_spatial; try assumption; try lia;
    try (
      match goal with H : deps.string_bridge.ascii_range l |- _ =>
        unfold deps.string_bridge.ascii_range in H; pose proof (H i ltac:(lia))
      end;
      match goal with H : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ =>
        pose proof (H i ltac:(lia))
      end;
      match goal with Hlen : Zlength l = len |- _ =>
        replace (Znth i (l ++ 0 :: nil) 0) with (Znth i l 0) in *
          by (rewrite app_Znth1; [reflexivity | rewrite Hlen; lia])
      end;
      unfold deps.p093_encode.encode_char, deps.p093_encode.swap_case, deps.p093_encode.is_vowel;
      repeat match goal with
      | |- context [Z.leb ?a ?b] => destruct (Z.leb_spec a b); simpl
      | |- context [Z.eqb ?a ?b] => destruct (Z.eqb_spec a b); simpl
      end; lia).
Qed.

Lemma proof_of_p093_encode_entail_wit_2_3 : p093_encode_entail_wit_2_3.
Proof.
  pre_process.
  Exists out_prefix_2.
  split_pure_spatial.
  - cancel (CharArray.full message_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.full out i out_prefix_2).
    cancel (CharArray.undef_seg out i (len + 1)).
  - split_pures; dump_pre_spatial; try assumption; try lia;
    try (
      match goal with H : deps.string_bridge.ascii_range l |- _ =>
        unfold deps.string_bridge.ascii_range in H; pose proof (H i ltac:(lia))
      end;
      match goal with H : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ =>
        pose proof (H i ltac:(lia))
      end;
      match goal with Hlen : Zlength l = len |- _ =>
        replace (Znth i (l ++ 0 :: nil) 0) with (Znth i l 0) in *
          by (rewrite app_Znth1; [reflexivity | rewrite Hlen; lia])
      end;
      unfold deps.p093_encode.encode_char, deps.p093_encode.swap_case, deps.p093_encode.is_vowel;
      repeat match goal with
      | |- context [Z.leb ?a ?b] => destruct (Z.leb_spec a b); simpl
      | |- context [Z.eqb ?a ?b] => destruct (Z.eqb_spec a b); simpl
      end; lia).
Qed.

Lemma proof_of_p093_encode_entail_wit_2_4 : p093_encode_entail_wit_2_4.
Proof.
  pre_process.
  Exists out_prefix_2.
  split_pure_spatial.
  - cancel (CharArray.full message_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.full out i out_prefix_2).
    cancel (CharArray.undef_seg out i (len + 1)).
  - split_pures; dump_pre_spatial; try assumption; try lia;
    try (
      match goal with H : deps.string_bridge.ascii_range l |- _ =>
        unfold deps.string_bridge.ascii_range in H; pose proof (H i ltac:(lia))
      end;
      match goal with H : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ =>
        pose proof (H i ltac:(lia))
      end;
      match goal with Hlen : Zlength l = len |- _ =>
        replace (Znth i (l ++ 0 :: nil) 0) with (Znth i l 0) in *
          by (rewrite app_Znth1; [reflexivity | rewrite Hlen; lia])
      end;
      unfold deps.p093_encode.encode_char, deps.p093_encode.swap_case, deps.p093_encode.is_vowel;
      repeat match goal with
      | |- context [Z.leb ?a ?b] => destruct (Z.leb_spec a b); simpl
      | |- context [Z.eqb ?a ?b] => destruct (Z.eqb_spec a b); simpl
      end; lia).
Qed.

Lemma proof_of_p093_encode_entail_wit_2_5 : p093_encode_entail_wit_2_5.
Proof.
  pre_process.
  Exists out_prefix_2.
  split_pure_spatial.
  - cancel (CharArray.full message_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.full out i out_prefix_2).
    cancel (CharArray.undef_seg out i (len + 1)).
  - split_pures; dump_pre_spatial; try assumption; try lia;
    try (
      match goal with H : deps.string_bridge.ascii_range l |- _ =>
        unfold deps.string_bridge.ascii_range in H; pose proof (H i ltac:(lia))
      end;
      match goal with H : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ =>
        pose proof (H i ltac:(lia))
      end;
      match goal with Hlen : Zlength l = len |- _ =>
        replace (Znth i (l ++ 0 :: nil) 0) with (Znth i l 0) in *
          by (rewrite app_Znth1; [reflexivity | rewrite Hlen; lia])
      end;
      unfold deps.p093_encode.encode_char, deps.p093_encode.swap_case, deps.p093_encode.is_vowel;
      repeat match goal with
      | |- context [Z.leb ?a ?b] => destruct (Z.leb_spec a b); simpl
      | |- context [Z.eqb ?a ?b] => destruct (Z.eqb_spec a b); simpl
      end; lia).
Qed.

Lemma proof_of_p093_encode_entail_wit_2_6 : p093_encode_entail_wit_2_6.
Proof.
  pre_process.
  Exists out_prefix_2.
  split_pure_spatial.
  - cancel (CharArray.full message_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.full out i out_prefix_2).
    cancel (CharArray.undef_seg out i (len + 1)).
  - split_pures; dump_pre_spatial; try assumption; try lia;
    try (
      match goal with H : deps.string_bridge.ascii_range l |- _ =>
        unfold deps.string_bridge.ascii_range in H; pose proof (H i ltac:(lia))
      end;
      match goal with H : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ =>
        pose proof (H i ltac:(lia))
      end;
      match goal with Hlen : Zlength l = len |- _ =>
        replace (Znth i (l ++ 0 :: nil) 0) with (Znth i l 0) in *
          by (rewrite app_Znth1; [reflexivity | rewrite Hlen; lia])
      end;
      unfold deps.p093_encode.encode_char, deps.p093_encode.swap_case, deps.p093_encode.is_vowel;
      repeat match goal with
      | |- context [Z.leb ?a ?b] => destruct (Z.leb_spec a b); simpl
      | |- context [Z.eqb ?a ?b] => destruct (Z.eqb_spec a b); simpl
      end; lia).
Qed.

Lemma proof_of_p093_encode_entail_wit_2_7 : p093_encode_entail_wit_2_7.
Proof.
  pre_process.
  Exists out_prefix_2.
  split_pure_spatial.
  - cancel (CharArray.full message_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.full out i out_prefix_2).
    cancel (CharArray.undef_seg out i (len + 1)).
  - split_pures; dump_pre_spatial; try assumption; try lia;
    try (
      match goal with H : deps.string_bridge.ascii_range l |- _ =>
        unfold deps.string_bridge.ascii_range in H; pose proof (H i ltac:(lia))
      end;
      match goal with H : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ =>
        pose proof (H i ltac:(lia))
      end;
      match goal with Hlen : Zlength l = len |- _ =>
        replace (Znth i (l ++ 0 :: nil) 0) with (Znth i l 0) in *
          by (rewrite app_Znth1; [reflexivity | rewrite Hlen; lia])
      end;
      unfold deps.p093_encode.encode_char, deps.p093_encode.swap_case, deps.p093_encode.is_vowel;
      repeat match goal with
      | |- context [Z.leb ?a ?b] => destruct (Z.leb_spec a b); simpl
      | |- context [Z.eqb ?a ?b] => destruct (Z.eqb_spec a b); simpl
      end; lia).
Qed.

Lemma proof_of_p093_encode_entail_wit_2_8 : p093_encode_entail_wit_2_8.
Proof.
  pre_process.
  Exists out_prefix_2.
  split_pure_spatial.
  - cancel (CharArray.full message_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.full out i out_prefix_2).
    cancel (CharArray.undef_seg out i (len + 1)).
  - split_pures; dump_pre_spatial; try assumption; try lia;
    try (
      match goal with H : deps.string_bridge.ascii_range l |- _ =>
        unfold deps.string_bridge.ascii_range in H; pose proof (H i ltac:(lia))
      end;
      match goal with H : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ =>
        pose proof (H i ltac:(lia))
      end;
      match goal with Hlen : Zlength l = len |- _ =>
        replace (Znth i (l ++ 0 :: nil) 0) with (Znth i l 0) in *
          by (rewrite app_Znth1; [reflexivity | rewrite Hlen; lia])
      end;
      unfold deps.p093_encode.encode_char, deps.p093_encode.swap_case, deps.p093_encode.is_vowel;
      repeat match goal with
      | |- context [Z.leb ?a ?b] => destruct (Z.leb_spec a b); simpl
      | |- context [Z.eqb ?a ?b] => destruct (Z.eqb_spec a b); simpl
      end; lia).
Qed.

Lemma proof_of_p093_encode_entail_wit_2_9 : p093_encode_entail_wit_2_9.
Proof.
  pre_process.
  Exists out_prefix_2.
  split_pure_spatial.
  - cancel (CharArray.full message_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.full out i out_prefix_2).
    cancel (CharArray.undef_seg out i (len + 1)).
  - split_pures; dump_pre_spatial; try assumption; try lia;
    try (
      match goal with H : deps.string_bridge.ascii_range l |- _ =>
        unfold deps.string_bridge.ascii_range in H; pose proof (H i ltac:(lia))
      end;
      match goal with H : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ =>
        pose proof (H i ltac:(lia))
      end;
      match goal with Hlen : Zlength l = len |- _ =>
        replace (Znth i (l ++ 0 :: nil) 0) with (Znth i l 0) in *
          by (rewrite app_Znth1; [reflexivity | rewrite Hlen; lia])
      end;
      unfold deps.p093_encode.encode_char, deps.p093_encode.swap_case, deps.p093_encode.is_vowel;
      repeat match goal with
      | |- context [Z.leb ?a ?b] => destruct (Z.leb_spec a b); simpl
      | |- context [Z.eqb ?a ?b] => destruct (Z.eqb_spec a b); simpl
      end; lia).
Qed.

Lemma proof_of_p093_encode_entail_wit_2_10 : p093_encode_entail_wit_2_10.
Proof.
  pre_process.
  Exists out_prefix_2.
  split_pure_spatial.
  - cancel (CharArray.full message_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.full out i out_prefix_2).
    cancel (CharArray.undef_seg out i (len + 1)).
  - split_pures; dump_pre_spatial; try assumption; try lia;
    try (
      match goal with H : deps.string_bridge.ascii_range l |- _ =>
        unfold deps.string_bridge.ascii_range in H; pose proof (H i ltac:(lia))
      end;
      match goal with H : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ =>
        pose proof (H i ltac:(lia))
      end;
      match goal with Hlen : Zlength l = len |- _ =>
        replace (Znth i (l ++ 0 :: nil) 0) with (Znth i l 0) in *
          by (rewrite app_Znth1; [reflexivity | rewrite Hlen; lia])
      end;
      unfold deps.p093_encode.encode_char, deps.p093_encode.swap_case, deps.p093_encode.is_vowel;
      repeat match goal with
      | |- context [Z.leb ?a ?b] => destruct (Z.leb_spec a b); simpl
      | |- context [Z.eqb ?a ?b] => destruct (Z.eqb_spec a b); simpl
      end; lia).
Qed.

Lemma proof_of_p093_encode_entail_wit_2_11 : p093_encode_entail_wit_2_11.
Proof.
  pre_process.
  Exists out_prefix_2.
  split_pure_spatial.
  - cancel (CharArray.full message_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.full out i out_prefix_2).
    cancel (CharArray.undef_seg out i (len + 1)).
  - split_pures; dump_pre_spatial; try assumption; try lia;
    try (
      match goal with H : deps.string_bridge.ascii_range l |- _ =>
        unfold deps.string_bridge.ascii_range in H; pose proof (H i ltac:(lia))
      end;
      match goal with H : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ =>
        pose proof (H i ltac:(lia))
      end;
      match goal with Hlen : Zlength l = len |- _ =>
        replace (Znth i (l ++ 0 :: nil) 0) with (Znth i l 0) in *
          by (rewrite app_Znth1; [reflexivity | rewrite Hlen; lia])
      end;
      unfold deps.p093_encode.encode_char, deps.p093_encode.swap_case, deps.p093_encode.is_vowel;
      repeat match goal with
      | |- context [Z.leb ?a ?b] => destruct (Z.leb_spec a b); simpl
      | |- context [Z.eqb ?a ?b] => destruct (Z.eqb_spec a b); simpl
      end; lia).
Qed.

Lemma proof_of_p093_encode_entail_wit_2_12 : p093_encode_entail_wit_2_12.
Proof.
  pre_process.
  Exists out_prefix_2.
  split_pure_spatial.
  - cancel (CharArray.full message_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.full out i out_prefix_2).
    cancel (CharArray.undef_seg out i (len + 1)).
  - split_pures; dump_pre_spatial; try assumption; try lia;
    try (
      match goal with H : deps.string_bridge.ascii_range l |- _ =>
        unfold deps.string_bridge.ascii_range in H; pose proof (H i ltac:(lia))
      end;
      match goal with H : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ =>
        pose proof (H i ltac:(lia))
      end;
      match goal with Hlen : Zlength l = len |- _ =>
        replace (Znth i (l ++ 0 :: nil) 0) with (Znth i l 0) in *
          by (rewrite app_Znth1; [reflexivity | rewrite Hlen; lia])
      end;
      unfold deps.p093_encode.encode_char, deps.p093_encode.swap_case, deps.p093_encode.is_vowel;
      repeat match goal with
      | |- context [Z.leb ?a ?b] => destruct (Z.leb_spec a b); simpl
      | |- context [Z.eqb ?a ?b] => destruct (Z.eqb_spec a b); simpl
      end; lia).
Qed.

Lemma proof_of_p093_encode_entail_wit_2_13 : p093_encode_entail_wit_2_13.
Proof.
  pre_process.
  Exists out_prefix_2.
  split_pure_spatial.
  - cancel (CharArray.full message_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.full out i out_prefix_2).
    cancel (CharArray.undef_seg out i (len + 1)).
  - split_pures; dump_pre_spatial; try assumption; try lia;
    try (
      match goal with H : deps.string_bridge.ascii_range l |- _ =>
        unfold deps.string_bridge.ascii_range in H; pose proof (H i ltac:(lia))
      end;
      match goal with H : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ =>
        pose proof (H i ltac:(lia))
      end;
      match goal with Hlen : Zlength l = len |- _ =>
        replace (Znth i (l ++ 0 :: nil) 0) with (Znth i l 0) in *
          by (rewrite app_Znth1; [reflexivity | rewrite Hlen; lia])
      end;
      unfold deps.p093_encode.encode_char, deps.p093_encode.swap_case, deps.p093_encode.is_vowel;
      repeat match goal with
      | |- context [Z.leb ?a ?b] => destruct (Z.leb_spec a b); simpl
      | |- context [Z.eqb ?a ?b] => destruct (Z.eqb_spec a b); simpl
      end; lia).
Qed.

Lemma proof_of_p093_encode_entail_wit_2_14 : p093_encode_entail_wit_2_14.
Proof.
  pre_process.
  Exists out_prefix_2.
  split_pure_spatial.
  - cancel (CharArray.full message_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.full out i out_prefix_2).
    cancel (CharArray.undef_seg out i (len + 1)).
  - split_pures; dump_pre_spatial; try assumption; try lia;
    try (
      match goal with H : deps.string_bridge.ascii_range l |- _ =>
        unfold deps.string_bridge.ascii_range in H; pose proof (H i ltac:(lia))
      end;
      match goal with H : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ =>
        pose proof (H i ltac:(lia))
      end;
      match goal with Hlen : Zlength l = len |- _ =>
        replace (Znth i (l ++ 0 :: nil) 0) with (Znth i l 0) in *
          by (rewrite app_Znth1; [reflexivity | rewrite Hlen; lia])
      end;
      unfold deps.p093_encode.encode_char, deps.p093_encode.swap_case, deps.p093_encode.is_vowel;
      repeat match goal with
      | |- context [Z.leb ?a ?b] => destruct (Z.leb_spec a b); simpl
      | |- context [Z.eqb ?a ?b] => destruct (Z.eqb_spec a b); simpl
      end; lia).
Qed.

Lemma proof_of_p093_encode_entail_wit_2_15 : p093_encode_entail_wit_2_15.
Proof.
  pre_process.
  Exists out_prefix_2.
  split_pure_spatial.
  - cancel (CharArray.full message_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.full out i out_prefix_2).
    cancel (CharArray.undef_seg out i (len + 1)).
  - split_pures; dump_pre_spatial; try assumption; try lia;
    try (
      match goal with H : deps.string_bridge.ascii_range l |- _ =>
        unfold deps.string_bridge.ascii_range in H; pose proof (H i ltac:(lia))
      end;
      match goal with H : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ =>
        pose proof (H i ltac:(lia))
      end;
      match goal with Hlen : Zlength l = len |- _ =>
        replace (Znth i (l ++ 0 :: nil) 0) with (Znth i l 0) in *
          by (rewrite app_Znth1; [reflexivity | rewrite Hlen; lia])
      end;
      unfold deps.p093_encode.encode_char, deps.p093_encode.swap_case, deps.p093_encode.is_vowel;
      repeat match goal with
      | |- context [Z.leb ?a ?b] => destruct (Z.leb_spec a b); simpl
      | |- context [Z.eqb ?a ?b] => destruct (Z.eqb_spec a b); simpl
      end; lia).
Qed.

Lemma proof_of_p093_encode_entail_wit_3 : p093_encode_entail_wit_3.
Proof.
  pre_process.
  Exists (app out_prefix_2 (cons w nil)).
  split_pure_spatial.
  - cancel (CharArray.full message_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.full out (i + 1) (app out_prefix_2 (cons w nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil; lia.
    + intros k [? ?].
      assert (k < i \/ k = i) as [Hki | Hki] by lia.
      * rewrite app_Znth1 by (rewrite H9; lia).
        apply H14; lia.
      * subst k.
        rewrite app_Znth2 by (rewrite H9; lia).
        rewrite H9.
        replace (i - i) with 0 by lia.
        rewrite Znth0_cons.
        assumption.
    + intros k [? ?].
      assert (k < i \/ k = i) as [Hki | Hki] by lia.
      * rewrite app_Znth1 by (rewrite H9; lia).
        apply H15; lia.
      * subst k.
        rewrite app_Znth2 by (rewrite H9; lia).
        rewrite H9.
        replace (i - i) with 0 by lia.
        rewrite Znth0_cons.
        assumption.
    + intros k [? ?].
      assert (k < i \/ k = i) as [Hki | Hki] by lia.
      * rewrite app_Znth1 by (rewrite H9; lia).
        apply H16; lia.
      * subst k.
        rewrite app_Znth2 by (rewrite H9; lia).
        rewrite H9.
        replace (i - i) with 0 by lia.
        rewrite Znth0_cons.
        lia.
Qed.

Lemma proof_of_p093_encode_return_wit_1 : p093_encode_return_wit_1.
Proof.
  pre_process.
  assert (i = len) by lia.
  subst i.
  Exists out_prefix.
  rewrite (CharArray.undef_seg_empty out (len + 1)).
  split_pure_spatial.
  - cancel (CharArray.full message_pre (len + 1) (l ++ 0 :: nil)).
    rewrite H14.
    cancel (CharArray.full out (len + 1) (out_prefix ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try assumption; try lia.
    + intros j Hj.
      apply H12; lia.
    + unfold deps.p093_encode.problem_93_spec.
      split.
      * lia.
      * intros j Hj.
        apply H11; lia.
Qed.
