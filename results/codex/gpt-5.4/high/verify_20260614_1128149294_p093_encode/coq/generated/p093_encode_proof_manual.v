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
From SimpleC.EE.CAV.verify_20260614_1128149294_p093_encode Require Import p093_encode_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Require Import p093_encode.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.

Lemma proof_of_p093_encode_entail_wit_1 : p093_encode_entail_wit_1.
Proof.
  pre_process.
  subst retval_2.
  sep_apply CharArray.undef_full_to_undef_seg.
  Exists (@nil Z).
  rewrite (CharArray.full_empty retval 0).
  split_pure_spatial.
  - cancel (CharArray.undef_seg retval 0 (len + 1)).
    cancel (CharArray.full message_pre (len + 1) (app l (cons 0 nil))).
    cancel (((&( "n"))) # Int |-> len).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. match goal with Hpre : problem_93_pre l |- _ => exact Hpre end.
    + dump_pre_spatial. match goal with Har : ascii_range l |- _ => exact Har end.
    + dump_pre_spatial. match goal with Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact Hnz end.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      rewrite (Zsublist_nil l 0 0) by lia.
      unfold problem_93_spec.
      split.
      * simpl. reflexivity.
      * intros k Hk. lia.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_1 : p093_encode_entail_wit_2_1.
Proof.
  pre_process.
  assert (Hi : i < Zlength l) by (match goal with Hlen : Zlength l = len |- _ => rewrite Hlen; lia end).
  assert (Happ : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
  { rewrite app_Znth1; [reflexivity | exact Hi]. }
  rewrite Happ in *.
  replace (sublist 0 (i + 1) l) with (sublist 0 i l ++ Znth i l 0 :: nil).
  2:{
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    reflexivity.
  }
  Exists (app out_prefix_2 (cons (Znth i l 0 - 32) nil)).
  split_pure_spatial.
  - cancel (CharArray.full out (i + 1) (app out_prefix_2 (cons (Znth i l 0 - 32) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full message_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. match goal with Hpre : problem_93_pre l |- _ => exact Hpre end.
    + dump_pre_spatial. match goal with Har : ascii_range l |- _ => exact Har end.
    + dump_pre_spatial. match goal with Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact Hnz end.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + dump_pre_spatial.
      match goal with Hspec : problem_93_spec (sublist 0 i l) out_prefix_2 |- _ => destruct Hspec as [Hspec_len Hspec_out] end.
      split.
      * rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
      * intros k Hk.
        destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
        -- rewrite app_Znth1 by lia.
           apply Hspec_out.
           rewrite Zlength_sublist by lia.
           lia.
        -- assert (k = i) by lia. subst k.
           rewrite app_Znth2 by lia.
           replace (i - Zlength out_prefix_2) with 0 by lia.
           rewrite Znth0_cons.
           rewrite app_Znth2 by (rewrite Zlength_sublist by lia; lia).
           rewrite Zlength_sublist by lia.
           replace (i - i) with 0 by lia.
           rewrite Znth0_cons.
           unfold encode_char, swap_case, is_vowel.
           rewrite Z.leb_le by lia.
           rewrite Z.leb_le by lia.
           simpl.
           repeat rewrite Z.eqb_neq by assumption.
           reflexivity.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_2 : p093_encode_entail_wit_2_2.
Proof.
  pre_process.
  assert (Hi : i < Zlength l) by (match goal with Hlen : Zlength l = len |- _ => rewrite Hlen; lia end).
  assert (Happ : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
  { rewrite app_Znth1; [reflexivity | exact Hi]. }
  rewrite Happ in *.
  replace (sublist 0 (i + 1) l) with (sublist 0 i l ++ Znth i l 0 :: nil).
  2:{
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    reflexivity.
  }
  Exists (app out_prefix_2 (cons (Znth i l 0 + 32) nil)).
  split_pure_spatial.
  - cancel (CharArray.full out (i + 1) (app out_prefix_2 (cons (Znth i l 0 + 32) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full message_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. match goal with Hpre : problem_93_pre l |- _ => exact Hpre end.
    + dump_pre_spatial. match goal with Har : ascii_range l |- _ => exact Har end.
    + dump_pre_spatial. match goal with Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact Hnz end.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + dump_pre_spatial.
      match goal with Hspec : problem_93_spec (sublist 0 i l) out_prefix_2 |- _ => destruct Hspec as [Hspec_len Hspec_out] end.
      split.
      * rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
      * intros k Hk.
        destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
        -- rewrite app_Znth1 by lia.
           apply Hspec_out.
           rewrite Zlength_sublist by lia.
           lia.
        -- assert (k = i) by lia. subst k.
           rewrite app_Znth2 by lia.
           replace (i - Zlength out_prefix_2) with 0 by lia.
           rewrite Znth0_cons.
           rewrite app_Znth2 by (rewrite Zlength_sublist by lia; lia).
           rewrite Zlength_sublist by lia.
           replace (i - i) with 0 by lia.
           rewrite Znth0_cons.
           unfold encode_char, swap_case, is_vowel.
           rewrite Z.leb_gt by lia.
           simpl.
           rewrite Z.leb_le by lia.
           rewrite Z.leb_le by lia.
           simpl.
           repeat rewrite Z.eqb_neq by assumption.
           reflexivity.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_3 : p093_encode_entail_wit_2_3.
Proof.
  pre_process.
  assert (Hi : i < Zlength l) by (match goal with Hlen : Zlength l = len |- _ => rewrite Hlen; lia end).
  assert (Happ : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
  { rewrite app_Znth1; [reflexivity | exact Hi]. }
  rewrite Happ in *.
  assert (Hspace : Znth i l 0 = 32).
  {
    match goal with
    | Hpre : problem_93_pre l |- _ =>
        specialize (Hpre i);
        assert (0 <= i < Zlength l) by (match goal with Hlen : Zlength l = len |- _ => rewrite Hlen; lia end);
        specialize (Hpre H);
        unfold is_upper, is_lower, is_space in Hpre;
        lia
    end
  }
  replace (sublist 0 (i + 1) l) with (sublist 0 i l ++ Znth i l 0 :: nil).
  2:{
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    reflexivity.
  }
  Exists (app out_prefix_2 (cons (signed_last_nbits (Znth i l 0) 8) nil)).
  split_pure_spatial.
  - cancel (CharArray.full out (i + 1) (app out_prefix_2 (cons (signed_last_nbits (Znth i l 0) 8) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full message_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. match goal with Hpre : problem_93_pre l |- _ => exact Hpre end.
    + dump_pre_spatial. match goal with Har : ascii_range l |- _ => exact Har end.
    + dump_pre_spatial. match goal with Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact Hnz end.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + dump_pre_spatial.
      match goal with Hspec : problem_93_spec (sublist 0 i l) out_prefix_2 |- _ => destruct Hspec as [Hspec_len Hspec_out] end.
      split.
      * rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
      * intros k Hk.
        destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
        -- rewrite app_Znth1 by lia.
           apply Hspec_out.
           rewrite Zlength_sublist by lia.
           lia.
        -- assert (k = i) by lia. subst k.
           rewrite app_Znth2 by lia.
           replace (i - Zlength out_prefix_2) with 0 by lia.
           rewrite Znth0_cons.
           rewrite app_Znth2 by (rewrite Zlength_sublist by lia; lia).
           rewrite Zlength_sublist by lia.
           replace (i - i) with 0 by lia.
           rewrite Znth0_cons.
           rewrite Hspace.
           unfold encode_char, swap_case, is_vowel.
           rewrite Z.leb_gt by lia.
           simpl.
           rewrite Z.leb_gt by lia.
           simpl.
           rewrite signed_last_nbits_eq by lia.
           reflexivity.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_4 : p093_encode_entail_wit_2_4.
Proof.
  pre_process.
  assert (Hi : i < Zlength l) by (match goal with Hlen : Zlength l = len |- _ => rewrite Hlen; lia end).
  assert (Happ : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
  { rewrite app_Znth1; [reflexivity | exact Hi]. }
  rewrite Happ in *.
  exfalso.
  match goal with
  | Hpre : problem_93_pre l |- _ =>
      specialize (Hpre i);
      assert (0 <= i < Zlength l) by (match goal with Hlen : Zlength l = len |- _ => rewrite Hlen; lia end);
      specialize (Hpre H);
      unfold is_upper, is_lower, is_space in Hpre;
      lia
  end
Qed.

Lemma proof_of_p093_encode_entail_wit_2_5 : p093_encode_entail_wit_2_5.
Proof.
  pre_process.
  assert (Hi : i < Zlength l) by (match goal with Hlen : Zlength l = len |- _ => rewrite Hlen; lia end).
  assert (Happ : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
  { rewrite app_Znth1; [reflexivity | exact Hi]. }
  rewrite Happ in *.
  exfalso.
  match goal with
  | Hpre : problem_93_pre l |- _ =>
      specialize (Hpre i);
      assert (0 <= i < Zlength l) by (match goal with Hlen : Zlength l = len |- _ => rewrite Hlen; lia end);
      specialize (Hpre H);
      unfold is_upper, is_lower, is_space in Hpre;
      lia
  end
Qed.

Lemma proof_of_p093_encode_entail_wit_2_6 : p093_encode_entail_wit_2_6.
Proof.
  pre_process.
  assert (Hi : i < Zlength l) by (match goal with Hlen : Zlength l = len |- _ => rewrite Hlen; lia end).
  assert (Happ : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
  { rewrite app_Znth1; [reflexivity | exact Hi]. }
  rewrite Happ in *.
  replace (sublist 0 (i + 1) l) with (sublist 0 i l ++ Znth i l 0 :: nil).
  2:{
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    reflexivity.
  }
  Exists (app out_prefix_2 (cons (Znth i l 0 + 32 + 2) nil)).
  split_pure_spatial.
  - cancel (CharArray.full out (i + 1) (app out_prefix_2 (cons (Znth i l 0 + 32 + 2) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full message_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. match goal with Hpre : problem_93_pre l |- _ => exact Hpre end.
    + dump_pre_spatial. match goal with Har : ascii_range l |- _ => exact Har end.
    + dump_pre_spatial. match goal with Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact Hnz end.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + dump_pre_spatial.
      match goal with Hspec : problem_93_spec (sublist 0 i l) out_prefix_2 |- _ => destruct Hspec as [Hspec_len Hspec_out] end.
      split.
      * rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
      * intros k Hk.
        destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
        -- rewrite app_Znth1 by lia.
           apply Hspec_out.
           rewrite Zlength_sublist by lia.
           lia.
        -- assert (k = i) by lia. subst k.
           rewrite app_Znth2 by lia.
           replace (i - Zlength out_prefix_2) with 0 by lia.
           rewrite Znth0_cons.
           rewrite app_Znth2 by (rewrite Zlength_sublist by lia; lia).
           rewrite Zlength_sublist by lia.
           replace (i - i) with 0 by lia.
           rewrite Znth0_cons.
           unfold encode_char, swap_case, is_vowel.
           rewrite Z.leb_gt by lia.
           simpl.
           rewrite Z.leb_le by lia.
           rewrite Z.leb_le by lia.
           simpl.
           rewrite Z.eqb_neq by assumption.
           rewrite Z.eqb_neq by assumption.
           rewrite Z.eqb_neq by assumption.
           rewrite Z.eqb_neq by assumption.
           rewrite Z.eqb_neq by assumption.
           rewrite Z.eqb_neq by assumption.
           rewrite Z.eqb_neq by assumption.
           rewrite Z.eqb_neq by assumption.
           rewrite Z.eqb_eq by assumption.
           reflexivity.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_7 : p093_encode_entail_wit_2_7.
Proof.
  pre_process.
  assert (Hi : i < Zlength l) by (match goal with Hlen : Zlength l = len |- _ => rewrite Hlen; lia end).
  assert (Happ : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
  { rewrite app_Znth1; [reflexivity | exact Hi]. }
  rewrite Happ in *.
  replace (sublist 0 (i + 1) l) with (sublist 0 i l ++ Znth i l 0 :: nil).
  2:{
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    reflexivity.
  }
  Exists (app out_prefix_2 (cons (Znth i l 0 + 32 + 2) nil)).
  split_pure_spatial.
  - cancel (CharArray.full out (i + 1) (app out_prefix_2 (cons (Znth i l 0 + 32 + 2) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full message_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. match goal with Hpre : problem_93_pre l |- _ => exact Hpre end.
    + dump_pre_spatial. match goal with Har : ascii_range l |- _ => exact Har end.
    + dump_pre_spatial. match goal with Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact Hnz end.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + dump_pre_spatial.
      match goal with Hspec : problem_93_spec (sublist 0 i l) out_prefix_2 |- _ => destruct Hspec as [Hspec_len Hspec_out] end.
      split.
      * rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
      * intros k Hk.
        destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
        -- rewrite app_Znth1 by lia.
           apply Hspec_out.
           rewrite Zlength_sublist by lia.
           lia.
        -- assert (k = i) by lia. subst k.
           rewrite app_Znth2 by lia.
           replace (i - Zlength out_prefix_2) with 0 by lia.
           rewrite Znth0_cons.
           rewrite app_Znth2 by (rewrite Zlength_sublist by lia; lia).
           rewrite Zlength_sublist by lia.
           replace (i - i) with 0 by lia.
           rewrite Znth0_cons.
           unfold encode_char, swap_case, is_vowel.
           rewrite Z.leb_gt by lia.
           simpl.
           rewrite Z.leb_le by lia.
           rewrite Z.leb_le by lia.
           simpl.
           rewrite Z.eqb_neq by assumption.
           rewrite Z.eqb_neq by assumption.
           rewrite Z.eqb_neq by assumption.
           rewrite Z.eqb_neq by assumption.
           rewrite Z.eqb_neq by assumption.
           rewrite Z.eqb_neq by assumption.
           rewrite Z.eqb_eq by assumption.
           reflexivity.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_8 : p093_encode_entail_wit_2_8.
Proof.
  pre_process.
  assert (Hi : i < Zlength l) by (match goal with Hlen : Zlength l = len |- _ => rewrite Hlen; lia end).
  assert (Happ : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
  { rewrite app_Znth1; [reflexivity | exact Hi]. }
  rewrite Happ in *.
  replace (sublist 0 (i + 1) l) with (sublist 0 i l ++ Znth i l 0 :: nil).
  2:{
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    reflexivity.
  }
  Exists (app out_prefix_2 (cons (Znth i l 0 - 32 + 2) nil)).
  split_pure_spatial.
  - cancel (CharArray.full out (i + 1) (app out_prefix_2 (cons (Znth i l 0 - 32 + 2) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full message_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. match goal with Hpre : problem_93_pre l |- _ => exact Hpre end.
    + dump_pre_spatial. match goal with Har : ascii_range l |- _ => exact Har end.
    + dump_pre_spatial. match goal with Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact Hnz end.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + dump_pre_spatial.
      match goal with Hspec : problem_93_spec (sublist 0 i l) out_prefix_2 |- _ => destruct Hspec as [Hspec_len Hspec_out] end.
      split.
      * rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
      * intros k Hk.
        destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
        -- rewrite app_Znth1 by lia.
           apply Hspec_out.
           rewrite Zlength_sublist by lia.
           lia.
        -- assert (k = i) by lia. subst k.
           rewrite app_Znth2 by lia.
           replace (i - Zlength out_prefix_2) with 0 by lia.
           rewrite Znth0_cons.
           rewrite app_Znth2 by (rewrite Zlength_sublist by lia; lia).
           rewrite Zlength_sublist by lia.
           replace (i - i) with 0 by lia.
           rewrite Znth0_cons.
           unfold encode_char, swap_case, is_vowel.
           rewrite Z.leb_le by lia.
           rewrite Z.leb_le by lia.
           simpl.
           rewrite Z.eqb_neq by assumption.
           rewrite Z.eqb_neq by assumption.
           rewrite Z.eqb_neq by assumption.
           rewrite Z.eqb_neq by assumption.
           rewrite Z.eqb_eq by assumption.
           reflexivity.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_9 : p093_encode_entail_wit_2_9.
Proof.
  pre_process.
  assert (Hi : i < Zlength l) by (match goal with Hlen : Zlength l = len |- _ => rewrite Hlen; lia end).
  assert (Happ : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
  { rewrite app_Znth1; [reflexivity | exact Hi]. }
  rewrite Happ in *.
  replace (sublist 0 (i + 1) l) with (sublist 0 i l ++ Znth i l 0 :: nil).
  2:{
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    reflexivity.
  }
  Exists (app out_prefix_2 (cons (Znth i l 0 - 32 + 2) nil)).
  split_pure_spatial.
  - cancel (CharArray.full out (i + 1) (app out_prefix_2 (cons (Znth i l 0 - 32 + 2) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full message_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. match goal with Hpre : problem_93_pre l |- _ => exact Hpre end.
    + dump_pre_spatial. match goal with Har : ascii_range l |- _ => exact Har end.
    + dump_pre_spatial. match goal with Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact Hnz end.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + dump_pre_spatial.
      match goal with Hspec : problem_93_spec (sublist 0 i l) out_prefix_2 |- _ => destruct Hspec as [Hspec_len Hspec_out] end.
      split.
      * rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
      * intros k Hk.
        destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
        -- rewrite app_Znth1 by lia.
           apply Hspec_out.
           rewrite Zlength_sublist by lia.
           lia.
        -- assert (k = i) by lia. subst k.
           rewrite app_Znth2 by lia.
           replace (i - Zlength out_prefix_2) with 0 by lia.
           rewrite Znth0_cons.
           rewrite app_Znth2 by (rewrite Zlength_sublist by lia; lia).
           rewrite Zlength_sublist by lia.
           replace (i - i) with 0 by lia.
           rewrite Znth0_cons.
           unfold encode_char, swap_case, is_vowel.
           rewrite Z.leb_le by lia.
           rewrite Z.leb_le by lia.
           simpl.
           rewrite Z.eqb_neq by assumption.
           rewrite Z.eqb_neq by assumption.
           rewrite Z.eqb_eq by assumption.
           reflexivity.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_10 : p093_encode_entail_wit_2_10.
Proof.
  pre_process.
  assert (Hi : i < Zlength l) by (match goal with Hlen : Zlength l = len |- _ => rewrite Hlen; lia end).
  assert (Happ : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
  { rewrite app_Znth1; [reflexivity | exact Hi]. }
  rewrite Happ in *.
  replace (sublist 0 (i + 1) l) with (sublist 0 i l ++ Znth i l 0 :: nil).
  2:{
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    reflexivity.
  }
  Exists (app out_prefix_2 (cons (Znth i l 0 - 32 + 2) nil)).
  split_pure_spatial.
  - cancel (CharArray.full out (i + 1) (app out_prefix_2 (cons (Znth i l 0 - 32 + 2) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full message_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. match goal with Hpre : problem_93_pre l |- _ => exact Hpre end.
    + dump_pre_spatial. match goal with Har : ascii_range l |- _ => exact Har end.
    + dump_pre_spatial. match goal with Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact Hnz end.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + dump_pre_spatial.
      match goal with Hspec : problem_93_spec (sublist 0 i l) out_prefix_2 |- _ => destruct Hspec as [Hspec_len Hspec_out] end.
      split.
      * rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
      * intros k Hk.
        destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
        -- rewrite app_Znth1 by lia.
           apply Hspec_out.
           rewrite Zlength_sublist by lia.
           lia.
        -- assert (k = i) by lia. subst k.
           rewrite app_Znth2 by lia.
           replace (i - Zlength out_prefix_2) with 0 by lia.
           rewrite Znth0_cons.
           rewrite app_Znth2 by (rewrite Zlength_sublist by lia; lia).
           rewrite Zlength_sublist by lia.
           replace (i - i) with 0 by lia.
           rewrite Znth0_cons.
           unfold encode_char, swap_case, is_vowel.
           rewrite Z.leb_le by lia.
           rewrite Z.leb_le by lia.
           simpl.
           rewrite Z.eqb_eq by assumption.
           reflexivity.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_11 : p093_encode_entail_wit_2_11.
Proof.
  pre_process.
  assert (Hi : i < Zlength l) by (match goal with Hlen : Zlength l = len |- _ => rewrite Hlen; lia end).
  assert (Happ : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
  { rewrite app_Znth1; [reflexivity | exact Hi]. }
  rewrite Happ in *.
  replace (sublist 0 (i + 1) l) with (sublist 0 i l ++ Znth i l 0 :: nil).
  2:{
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    reflexivity.
  }
  Exists (app out_prefix_2 (cons (Znth i l 0 - 32 + 2) nil)).
  split_pure_spatial.
  - cancel (CharArray.full out (i + 1) (app out_prefix_2 (cons (Znth i l 0 - 32 + 2) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full message_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. match goal with Hpre : problem_93_pre l |- _ => exact Hpre end.
    + dump_pre_spatial. match goal with Har : ascii_range l |- _ => exact Har end.
    + dump_pre_spatial. match goal with Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact Hnz end.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + dump_pre_spatial.
      match goal with Hspec : problem_93_spec (sublist 0 i l) out_prefix_2 |- _ => destruct Hspec as [Hspec_len Hspec_out] end.
      split.
      * rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
      * intros k Hk.
        destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
        -- rewrite app_Znth1 by lia.
           apply Hspec_out.
           rewrite Zlength_sublist by lia.
           lia.
        -- assert (k = i) by lia. subst k.
           rewrite app_Znth2 by lia.
           replace (i - Zlength out_prefix_2) with 0 by lia.
           rewrite Znth0_cons.
           rewrite app_Znth2 by (rewrite Zlength_sublist by lia; lia).
           rewrite Zlength_sublist by lia.
           replace (i - i) with 0 by lia.
           rewrite Znth0_cons.
           unfold encode_char, swap_case, is_vowel.
           rewrite Z.leb_le by lia.
           rewrite Z.leb_le by lia.
           simpl.
           rewrite Z.eqb_neq by assumption.
           rewrite Z.eqb_eq by assumption.
           reflexivity.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_12 : p093_encode_entail_wit_2_12.
Proof.
  pre_process.
  assert (Hi : i < Zlength l) by (match goal with Hlen : Zlength l = len |- _ => rewrite Hlen; lia end).
  assert (Happ : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
  { rewrite app_Znth1; [reflexivity | exact Hi]. }
  rewrite Happ in *.
  replace (sublist 0 (i + 1) l) with (sublist 0 i l ++ Znth i l 0 :: nil).
  2:{
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    reflexivity.
  }
  Exists (app out_prefix_2 (cons (Znth i l 0 - 32 + 2) nil)).
  split_pure_spatial.
  - cancel (CharArray.full out (i + 1) (app out_prefix_2 (cons (Znth i l 0 - 32 + 2) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full message_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. match goal with Hpre : problem_93_pre l |- _ => exact Hpre end.
    + dump_pre_spatial. match goal with Har : ascii_range l |- _ => exact Har end.
    + dump_pre_spatial. match goal with Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact Hnz end.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + dump_pre_spatial.
      match goal with Hspec : problem_93_spec (sublist 0 i l) out_prefix_2 |- _ => destruct Hspec as [Hspec_len Hspec_out] end.
      split.
      * rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
      * intros k Hk.
        destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
        -- rewrite app_Znth1 by lia.
           apply Hspec_out.
           rewrite Zlength_sublist by lia.
           lia.
        -- assert (k = i) by lia. subst k.
           rewrite app_Znth2 by lia.
           replace (i - Zlength out_prefix_2) with 0 by lia.
           rewrite Znth0_cons.
           rewrite app_Znth2 by (rewrite Zlength_sublist by lia; lia).
           rewrite Zlength_sublist by lia.
           replace (i - i) with 0 by lia.
           rewrite Znth0_cons.
           unfold encode_char, swap_case, is_vowel.
           rewrite Z.leb_le by lia.
           rewrite Z.leb_le by lia.
           simpl.
           rewrite Z.eqb_neq by assumption.
           rewrite Z.eqb_neq by assumption.
           rewrite Z.eqb_neq by assumption.
           rewrite Z.eqb_eq by assumption.
           reflexivity.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_13 : p093_encode_entail_wit_2_13.
Proof.
  pre_process.
  assert (Hi : i < Zlength l) by (match goal with Hlen : Zlength l = len |- _ => rewrite Hlen; lia end).
  assert (Happ : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
  { rewrite app_Znth1; [reflexivity | exact Hi]. }
  rewrite Happ in *.
  replace (sublist 0 (i + 1) l) with (sublist 0 i l ++ Znth i l 0 :: nil).
  2:{
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    reflexivity.
  }
  Exists (app out_prefix_2 (cons (Znth i l 0 + 32 + 2) nil)).
  split_pure_spatial.
  - cancel (CharArray.full out (i + 1) (app out_prefix_2 (cons (Znth i l 0 + 32 + 2) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full message_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. match goal with Hpre : problem_93_pre l |- _ => exact Hpre end.
    + dump_pre_spatial. match goal with Har : ascii_range l |- _ => exact Har end.
    + dump_pre_spatial. match goal with Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact Hnz end.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + dump_pre_spatial.
      match goal with Hspec : problem_93_spec (sublist 0 i l) out_prefix_2 |- _ => destruct Hspec as [Hspec_len Hspec_out] end.
      split.
      * rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
      * intros k Hk.
        destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
        -- rewrite app_Znth1 by lia.
           apply Hspec_out.
           rewrite Zlength_sublist by lia.
           lia.
        -- assert (k = i) by lia. subst k.
           rewrite app_Znth2 by lia.
           replace (i - Zlength out_prefix_2) with 0 by lia.
           rewrite Znth0_cons.
           rewrite app_Znth2 by (rewrite Zlength_sublist by lia; lia).
           rewrite Zlength_sublist by lia.
           replace (i - i) with 0 by lia.
           rewrite Znth0_cons.
           unfold encode_char, swap_case, is_vowel.
           rewrite Z.leb_gt by lia.
           simpl.
           rewrite Z.leb_le by lia.
           rewrite Z.leb_le by lia.
           simpl.
           rewrite Z.eqb_neq by assumption.
           rewrite Z.eqb_neq by assumption.
           rewrite Z.eqb_neq by assumption.
           rewrite Z.eqb_neq by assumption.
           rewrite Z.eqb_neq by assumption.
           rewrite Z.eqb_eq by assumption.
           reflexivity.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_14 : p093_encode_entail_wit_2_14.
Proof.
  pre_process.
  assert (Hi : i < Zlength l) by (match goal with Hlen : Zlength l = len |- _ => rewrite Hlen; lia end).
  assert (Happ : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
  { rewrite app_Znth1; [reflexivity | exact Hi]. }
  rewrite Happ in *.
  replace (sublist 0 (i + 1) l) with (sublist 0 i l ++ Znth i l 0 :: nil).
  2:{
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    reflexivity.
  }
  Exists (app out_prefix_2 (cons (Znth i l 0 + 32 + 2) nil)).
  split_pure_spatial.
  - cancel (CharArray.full out (i + 1) (app out_prefix_2 (cons (Znth i l 0 + 32 + 2) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full message_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. match goal with Hpre : problem_93_pre l |- _ => exact Hpre end.
    + dump_pre_spatial. match goal with Har : ascii_range l |- _ => exact Har end.
    + dump_pre_spatial. match goal with Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact Hnz end.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + dump_pre_spatial.
      match goal with Hspec : problem_93_spec (sublist 0 i l) out_prefix_2 |- _ => destruct Hspec as [Hspec_len Hspec_out] end.
      split.
      * rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
      * intros k Hk.
        destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
        -- rewrite app_Znth1 by lia.
           apply Hspec_out.
           rewrite Zlength_sublist by lia.
           lia.
        -- assert (k = i) by lia. subst k.
           rewrite app_Znth2 by lia.
           replace (i - Zlength out_prefix_2) with 0 by lia.
           rewrite Znth0_cons.
           rewrite app_Znth2 by (rewrite Zlength_sublist by lia; lia).
           rewrite Zlength_sublist by lia.
           replace (i - i) with 0 by lia.
           rewrite Znth0_cons.
           unfold encode_char, swap_case, is_vowel.
           rewrite Z.leb_gt by lia.
           simpl.
           rewrite Z.leb_le by lia.
           rewrite Z.leb_le by lia.
           simpl.
           rewrite Z.eqb_neq by assumption.
           rewrite Z.eqb_neq by assumption.
           rewrite Z.eqb_neq by assumption.
           rewrite Z.eqb_neq by assumption.
           rewrite Z.eqb_neq by assumption.
           rewrite Z.eqb_neq by assumption.
           rewrite Z.eqb_neq by assumption.
           rewrite Z.eqb_eq by assumption.
           reflexivity.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_15 : p093_encode_entail_wit_2_15.
Proof.
  pre_process.
  assert (Hi : i < Zlength l) by (match goal with Hlen : Zlength l = len |- _ => rewrite Hlen; lia end).
  assert (Happ : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
  { rewrite app_Znth1; [reflexivity | exact Hi]. }
  rewrite Happ in *.
  replace (sublist 0 (i + 1) l) with (sublist 0 i l ++ Znth i l 0 :: nil).
  2:{
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    reflexivity.
  }
  Exists (app out_prefix_2 (cons (Znth i l 0 + 32 + 2) nil)).
  split_pure_spatial.
  - cancel (CharArray.full out (i + 1) (app out_prefix_2 (cons (Znth i l 0 + 32 + 2) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full message_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. match goal with Hpre : problem_93_pre l |- _ => exact Hpre end.
    + dump_pre_spatial. match goal with Har : ascii_range l |- _ => exact Har end.
    + dump_pre_spatial. match goal with Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact Hnz end.
    + dump_pre_spatial. rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + dump_pre_spatial.
      match goal with Hspec : problem_93_spec (sublist 0 i l) out_prefix_2 |- _ => destruct Hspec as [Hspec_len Hspec_out] end.
      split.
      * rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
      * intros k Hk.
        destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
        -- rewrite app_Znth1 by lia.
           apply Hspec_out.
           rewrite Zlength_sublist by lia.
           lia.
        -- assert (k = i) by lia. subst k.
           rewrite app_Znth2 by lia.
           replace (i - Zlength out_prefix_2) with 0 by lia.
           rewrite Znth0_cons.
           rewrite app_Znth2 by (rewrite Zlength_sublist by lia; lia).
           rewrite Zlength_sublist by lia.
           replace (i - i) with 0 by lia.
           rewrite Znth0_cons.
           unfold encode_char, swap_case, is_vowel.
           rewrite Z.leb_gt by lia.
           simpl.
           rewrite Z.leb_le by lia.
           rewrite Z.leb_le by lia.
           simpl.
           rewrite Z.eqb_neq by assumption.
           rewrite Z.eqb_neq by assumption.
           rewrite Z.eqb_neq by assumption.
           rewrite Z.eqb_neq by assumption.
           rewrite Z.eqb_neq by assumption.
           rewrite Z.eqb_neq by assumption.
           rewrite Z.eqb_neq by assumption.
           rewrite Z.eqb_neq by assumption.
           rewrite Z.eqb_neq by assumption.
           rewrite Z.eqb_eq by assumption.
           reflexivity.
Qed.

Lemma proof_of_p093_encode_return_wit_1 : p093_encode_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = len) by lia.
  subst i.
  match goal with Hlen : Zlength l = len |- _ => rewrite <- Hlen in * end.
  rewrite sublist_self in * by reflexivity.
  Exists out_prefix.
  split_pure_spatial.
  - rewrite CharArray.undef_seg_empty.
    cancel (CharArray.full message_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (len + 1) (app out_prefix (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. match goal with Hnz : forall k : Z, 0 <= k < len -> Znth k l 0 <> 0 |- _ => exact Hnz end.
    + dump_pre_spatial.
      intros k Hk.
      match goal with Hspec : problem_93_spec l out_prefix |- _ => destruct Hspec as [_ Hspec_out] end.
      pose proof (Hspec_out k Hk).
      rewrite H in *.
      match goal with Hpre : problem_93_pre l |- _ =>
        specialize (Hpre k Hk);
        unfold is_upper, is_lower, is_space in Hpre
      end.
      destruct Hpre as [[Hupper_lo Hupper_hi] | [[Hlower_lo Hlower_hi] | Hspace]].
      * unfold encode_char, swap_case in H.
        rewrite Z.leb_gt in H by lia.
        simpl in H.
        rewrite Z.leb_le in H by lia.
        rewrite Z.leb_le in H by lia.
        simpl in H.
        destruct (is_vowel (Znth k l 0 + 32)) eqn:Hv in H; lia.
      * unfold encode_char, swap_case in H.
        rewrite Z.leb_le in H by lia.
        rewrite Z.leb_le in H by lia.
        simpl in H.
        destruct (is_vowel (Znth k l 0 - 32)) eqn:Hv in H; lia.
      * unfold encode_char, swap_case in H.
        subst.
        rewrite Z.leb_gt in H by lia.
        simpl in H.
        rewrite Z.leb_gt in H by lia.
        simpl in H.
        lia.
    + dump_pre_spatial.
      match goal with Hspec : problem_93_spec l out_prefix |- _ => destruct Hspec as [Hlen_out _] end.
      exact Hlen_out.
    + dump_pre_spatial. match goal with Hspec : problem_93_spec l out_prefix |- _ => exact Hspec end.
Qed.
