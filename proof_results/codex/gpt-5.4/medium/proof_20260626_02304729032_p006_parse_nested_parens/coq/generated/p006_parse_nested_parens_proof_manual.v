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
From SimpleC.EE.CAV.proof_20260626_02304729032_p006_parse_nested_parens Require Import p006_parse_nested_parens_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p006_parse_nested_parens.
Local Open Scope sac.

Lemma proof_of_p006_parse_nested_parens_entail_wit_1 : p006_parse_nested_parens_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z). Exists 0.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 retval_3).
  split_pure_spatial.
  - rewrite H0, H4.
    cancel (CharArray.full orig (len + 1) (app l (cons 0 nil))).
    cancel (((&( "n"))) # Int |-> len).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval_2).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (((&( "paren_string"))) # Ptr |-> orig).
    cancel (IntArray.undef_seg retval_2 0 len).
    rewrite (IntArray.seg_empty retval_2 0 0).
    split_pure_spatial.
    + cancel emp.
    + easy.
  - split_pures; try assumption; try lia.
    all: unfold paren_prefix_output, paren_prefix_in_group, paren_prefix_level,
           paren_prefix_max, paren_prefix_state, paren_state_out,
           paren_state_in_group, paren_state_level, paren_state_max in *;
         cbn in *; reflexivity.
Qed.

Lemma proof_of_p006_parse_nested_parens_entail_wit_2_1 : p006_parse_nested_parens_entail_wit_2_1.
Proof.
  pre_process.
  subst.
  assert (Hscan_app :
    forall xs out ig lv mx ys,
      paren_scan_aux (xs ++ ys) out ig lv mx =
      let st := paren_scan_aux xs out ig lv mx in
      paren_scan_aux ys (paren_state_out st) (paren_state_in_group st)
        (paren_state_level st) (paren_state_max st)).
  {
    induction xs as [|x xs IH]; intros out ig lv mx ys; simpl.
    - reflexivity.
    - rewrite IH. destruct (paren_scan_aux xs out ig lv mx) as [[[out' ig'] lv'] mx'].
      reflexivity.
  }
  assert (Hsub : sublist 0 (i + 1) l = sublist 0 i l ++ [Znth i l 0]).
  {
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    reflexivity.
  }
  assert (Hstate :
    paren_prefix_state (i + 1) l =
      (app (paren_prefix_output i l) [paren_prefix_max i l], 0, 0, 0)).
  {
    unfold paren_prefix_state at 1.
    rewrite Hsub.
    rewrite Hscan_app.
    unfold paren_prefix_state, paren_prefix_output, paren_prefix_in_group,
      paren_prefix_level, paren_prefix_max, paren_state_out, paren_state_in_group,
      paren_state_level, paren_state_max.
    simpl.
    rewrite H.
    rewrite Z.eqb_refl.
    replace (paren_prefix_in_group i l) with 1 by lia.
    rewrite Z.eqb_refl.
    reflexivity.
  }
  Exists (app (paren_prefix_output i l) [paren_prefix_max i l]).
  Exists (Zlength (paren_prefix_output i l) + 1).
  split_pure_spatial.
  - cancel (IntArray.seg data 0 (Zlength (paren_prefix_output i l) + 1)
              (app (paren_prefix_output i l) (cons (paren_prefix_max i l) nil))).
    cancel (IntArray.undef_seg data (Zlength (paren_prefix_output i l) + 1) len).
    cancel (CharArray.full orig (len + 1) (app l (cons 0 nil))).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> (Zlength (paren_prefix_output i l) + 1)).
  - split_pures; try lia; auto.
    + rewrite Hstate. reflexivity.
    + rewrite Hstate. reflexivity.
    + rewrite Hstate. reflexivity.
    + rewrite Hstate. reflexivity.
Qed.

Lemma proof_of_p006_parse_nested_parens_entail_wit_2_2 : p006_parse_nested_parens_entail_wit_2_2.
Proof.
  pre_process.
  subst.
  assert (Hin0 : paren_prefix_in_group i l = 0) by lia.
  assert (Hscan_app :
    forall xs out ig lv mx ys,
      paren_scan_aux (xs ++ ys) out ig lv mx =
      let st := paren_scan_aux xs out ig lv mx in
      paren_scan_aux ys (paren_state_out st) (paren_state_in_group st)
        (paren_state_level st) (paren_state_max st)).
  {
    induction xs as [|x xs IH]; intros out ig lv mx ys; simpl.
    - reflexivity.
    - rewrite IH. destruct (paren_scan_aux xs out ig lv mx) as [[[out' ig'] lv'] mx'].
      reflexivity.
  }
  assert (Hsub : sublist 0 (i + 1) l = sublist 0 i l ++ [Znth i l 0]).
  {
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    reflexivity.
  }
  assert (Hstate :
    paren_prefix_state (i + 1) l =
      (paren_prefix_output i l, paren_prefix_in_group i l,
       paren_prefix_level i l, paren_prefix_max i l)).
  {
    unfold paren_prefix_state at 1.
    rewrite Hsub.
    rewrite Hscan_app.
    unfold paren_prefix_state, paren_prefix_output, paren_prefix_in_group,
      paren_prefix_level, paren_prefix_max, paren_state_out, paren_state_in_group,
      paren_state_level, paren_state_max.
    simpl.
    rewrite H.
    rewrite Z.eqb_refl.
    rewrite Hin0.
    rewrite Z.eqb_refl.
    reflexivity.
  }
  Exists (paren_prefix_output i l).
  Exists (Zlength (paren_prefix_output i l)).
  split_pure_spatial.
  - cancel (CharArray.full orig (len + 1) (app l (cons 0 nil))).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> (Zlength (paren_prefix_output i l))).
    cancel (IntArray.seg data 0 (Zlength (paren_prefix_output i l)) (paren_prefix_output i l)).
    cancel (IntArray.undef_seg data (Zlength (paren_prefix_output i l)) len).
  - split_pures; try lia; auto.
    + rewrite Hstate. reflexivity.
    + rewrite Hstate. reflexivity.
    + rewrite Hstate. reflexivity.
    + rewrite Hstate. reflexivity.
Qed.

Lemma proof_of_p006_parse_nested_parens_entail_wit_2_3 : p006_parse_nested_parens_entail_wit_2_3.
Proof.
  pre_process.
  subst.
  assert (Hscan_app :
    forall xs out ig lv mx ys,
      paren_scan_aux (xs ++ ys) out ig lv mx =
      let st := paren_scan_aux xs out ig lv mx in
      paren_scan_aux ys (paren_state_out st) (paren_state_in_group st)
        (paren_state_level st) (paren_state_max st)).
  {
    induction xs as [|x xs IH]; intros out ig lv mx ys; simpl.
    - reflexivity.
    - rewrite IH. destruct (paren_scan_aux xs out ig lv mx) as [[[out' ig'] lv'] mx'].
      reflexivity.
  }
  assert (Hsub : sublist 0 (i + 1) l = sublist 0 i l ++ [Znth i l 0]).
  {
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    reflexivity.
  }
  assert (Hstate :
    paren_prefix_state (i + 1) l =
      (paren_prefix_output i l, 1, paren_prefix_level i l + 1, paren_prefix_level i l + 1)).
  {
    unfold paren_prefix_state at 1.
    rewrite Hsub.
    rewrite Hscan_app.
    unfold paren_prefix_state, paren_prefix_output, paren_prefix_in_group,
      paren_prefix_level, paren_prefix_max, paren_state_out, paren_state_in_group,
      paren_state_level, paren_state_max.
    simpl.
    rewrite H0.
    rewrite Z.eqb_neq by lia.
    rewrite Z.eqb_refl.
    rewrite Z.leb_le by lia.
    reflexivity.
  }
  Exists (paren_prefix_output i l).
  Exists (Zlength (paren_prefix_output i l)).
  split_pure_spatial.
  - cancel (CharArray.full orig (len + 1) (app l (cons 0 nil))).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> (Zlength (paren_prefix_output i l))).
    cancel (IntArray.seg data 0 (Zlength (paren_prefix_output i l)) (paren_prefix_output i l)).
    cancel (IntArray.undef_seg data (Zlength (paren_prefix_output i l)) len).
  - split_pures; try lia; auto.
    + rewrite Hstate. reflexivity.
    + rewrite Hstate. reflexivity.
    + rewrite Hstate. reflexivity.
    + rewrite Hstate. reflexivity.
Qed.

Lemma proof_of_p006_parse_nested_parens_entail_wit_2_4 : p006_parse_nested_parens_entail_wit_2_4.
Proof.
  pre_process.
  subst.
  assert (Hscan_app :
    forall xs out ig lv mx ys,
      paren_scan_aux (xs ++ ys) out ig lv mx =
      let st := paren_scan_aux xs out ig lv mx in
      paren_scan_aux ys (paren_state_out st) (paren_state_in_group st)
        (paren_state_level st) (paren_state_max st)).
  {
    induction xs as [|x xs IH]; intros out ig lv mx ys; simpl.
    - reflexivity.
    - rewrite IH. destruct (paren_scan_aux xs out ig lv mx) as [[[out' ig'] lv'] mx'].
      reflexivity.
  }
  assert (Hsub : sublist 0 (i + 1) l = sublist 0 i l ++ [Znth i l 0]).
  {
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    reflexivity.
  }
  assert (Hstate :
    paren_prefix_state (i + 1) l =
      (paren_prefix_output i l, 1, paren_prefix_level i l + 1, paren_prefix_max i l)).
  {
    unfold paren_prefix_state at 1.
    rewrite Hsub.
    rewrite Hscan_app.
    unfold paren_prefix_state, paren_prefix_output, paren_prefix_in_group,
      paren_prefix_level, paren_prefix_max, paren_state_out, paren_state_in_group,
      paren_state_level, paren_state_max.
    simpl.
    rewrite H0.
    rewrite Z.eqb_neq by lia.
    rewrite Z.eqb_refl.
    rewrite Z.leb_gt by lia.
    reflexivity.
  }
  Exists (paren_prefix_output i l).
  Exists (Zlength (paren_prefix_output i l)).
  split_pure_spatial.
  - cancel (CharArray.full orig (len + 1) (app l (cons 0 nil))).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> (Zlength (paren_prefix_output i l))).
    cancel (IntArray.seg data 0 (Zlength (paren_prefix_output i l)) (paren_prefix_output i l)).
    cancel (IntArray.undef_seg data (Zlength (paren_prefix_output i l)) len).
  - split_pures; try lia; auto.
    + rewrite Hstate. reflexivity.
    + rewrite Hstate. reflexivity.
    + rewrite Hstate. reflexivity.
    + rewrite Hstate. reflexivity.
Qed.

Lemma proof_of_p006_parse_nested_parens_entail_wit_2_5 : p006_parse_nested_parens_entail_wit_2_5.
Proof.
  pre_process.
  subst.
  assert (Hscan_app :
    forall xs out ig lv mx ys,
      paren_scan_aux (xs ++ ys) out ig lv mx =
      let st := paren_scan_aux xs out ig lv mx in
      paren_scan_aux ys (paren_state_out st) (paren_state_in_group st)
        (paren_state_level st) (paren_state_max st)).
  {
    induction xs as [|x xs IH]; intros out ig lv mx ys; simpl.
    - reflexivity.
    - rewrite IH. destruct (paren_scan_aux xs out ig lv mx) as [[[out' ig'] lv'] mx'].
      reflexivity.
  }
  assert (Hsub : sublist 0 (i + 1) l = sublist 0 i l ++ [Znth i l 0]).
  {
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    reflexivity.
  }
  assert (Hstate :
    paren_prefix_state (i + 1) l =
      (paren_prefix_output i l, 1, paren_prefix_level i l - 1, paren_prefix_max i l)).
  {
    unfold paren_prefix_state at 1.
    rewrite Hsub.
    rewrite Hscan_app.
    unfold paren_prefix_state, paren_prefix_output, paren_prefix_in_group,
      paren_prefix_level, paren_prefix_max, paren_state_out, paren_state_in_group,
      paren_state_level, paren_state_max.
    simpl.
    rewrite Z.eqb_neq by lia.
    rewrite Z.eqb_neq by lia.
    rewrite Z.ltb_lt by lia.
    reflexivity.
  }
  Exists (paren_prefix_output i l).
  Exists (Zlength (paren_prefix_output i l)).
  split_pure_spatial.
  - cancel (CharArray.full orig (len + 1) (app l (cons 0 nil))).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> (Zlength (paren_prefix_output i l))).
    cancel (IntArray.seg data 0 (Zlength (paren_prefix_output i l)) (paren_prefix_output i l)).
    cancel (IntArray.undef_seg data (Zlength (paren_prefix_output i l)) len).
  - split_pures; try lia; auto.
    + rewrite Hstate. reflexivity.
    + rewrite Hstate. reflexivity.
    + rewrite Hstate. reflexivity.
    + rewrite Hstate. reflexivity.
Qed.

Lemma proof_of_p006_parse_nested_parens_entail_wit_2_6 : p006_parse_nested_parens_entail_wit_2_6.
Proof.
  pre_process.
  subst.
  assert (Hscan_app :
    forall xs out ig lv mx ys,
      paren_scan_aux (xs ++ ys) out ig lv mx =
      let st := paren_scan_aux xs out ig lv mx in
      paren_scan_aux ys (paren_state_out st) (paren_state_in_group st)
        (paren_state_level st) (paren_state_max st)).
  {
    induction xs as [|x xs IH]; intros out ig lv mx ys; simpl.
    - reflexivity.
    - rewrite IH. destruct (paren_scan_aux xs out ig lv mx) as [[[out' ig'] lv'] mx'].
      reflexivity.
  }
  assert (Hsub : sublist 0 (i + 1) l = sublist 0 i l ++ [Znth i l 0]).
  {
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    reflexivity.
  }
  assert (Hstate :
    paren_prefix_state (i + 1) l =
      (paren_prefix_output i l, 1, paren_prefix_level i l, paren_prefix_max i l)).
  {
    unfold paren_prefix_state at 1.
    rewrite Hsub.
    rewrite Hscan_app.
    unfold paren_prefix_state, paren_prefix_output, paren_prefix_in_group,
      paren_prefix_level, paren_prefix_max, paren_state_out, paren_state_in_group,
      paren_state_level, paren_state_max.
    simpl.
    rewrite Z.eqb_neq by lia.
    rewrite Z.eqb_neq by lia.
    rewrite Z.ltb_ge by lia.
    reflexivity.
  }
  Exists (paren_prefix_output i l).
  Exists (Zlength (paren_prefix_output i l)).
  split_pure_spatial.
  - cancel (CharArray.full orig (len + 1) (app l (cons 0 nil))).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> (Zlength (paren_prefix_output i l))).
    cancel (IntArray.seg data 0 (Zlength (paren_prefix_output i l)) (paren_prefix_output i l)).
    cancel (IntArray.undef_seg data (Zlength (paren_prefix_output i l)) len).
  - split_pures; try lia; auto.
    + rewrite Hstate. reflexivity.
    + rewrite Hstate. reflexivity.
    + rewrite Hstate. reflexivity.
    + rewrite Hstate. reflexivity.
Qed.

Lemma proof_of_p006_parse_nested_parens_entail_wit_3 : p006_parse_nested_parens_entail_wit_3.
Proof.
  pre_process.
  subst.
  Exists (paren_prefix_output (i + 1) l).
  Exists (Zlength (paren_prefix_output (i + 1) l)).
  split_pure_spatial.
  - cancel (CharArray.full orig (len + 1) (app l (cons 0 nil))).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> (Zlength (paren_prefix_output (i + 1) l))).
    cancel (IntArray.seg data 0 (Zlength (paren_prefix_output (i + 1) l)) (paren_prefix_output (i + 1) l)).
    cancel (IntArray.undef_seg data (Zlength (paren_prefix_output (i + 1) l)) len).
  - split_pures; try lia; auto.
Qed.

Lemma proof_of_p006_parse_nested_parens_entail_wit_4_1 : p006_parse_nested_parens_entail_wit_4_1.
Proof.
  pre_process.
  subst.
  assert (Hi : i = len) by lia.
  subst i.
  Exists (app (paren_prefix_output len l) [paren_prefix_max len l]).
  Exists (Zlength (paren_prefix_output len l) + 1).
  split_pure_spatial.
  - cancel (((&( "i"))) # Int |-> len).
    cancel (IntArray.seg data 0 (Zlength (paren_prefix_output len l) + 1)
              (app (paren_prefix_output len l) (cons (paren_prefix_max len l) nil))).
    cancel (IntArray.undef_seg data (Zlength (paren_prefix_output len l) + 1) len).
    cancel (CharArray.full orig (len + 1) (app l (cons 0 nil))).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> (Zlength (paren_prefix_output len l) + 1)).
  - split_pures; try lia; auto.
    unfold paren_final_output.
    rewrite Z.eqb_neq by lia.
    reflexivity.
Qed.

Lemma proof_of_p006_parse_nested_parens_entail_wit_4_2 : p006_parse_nested_parens_entail_wit_4_2.
Proof.
  pre_process.
  subst.
  assert (Hi : i = len) by lia.
  subst i.
  Exists (paren_prefix_output len l).
  Exists (Zlength (paren_prefix_output len l)).
  split_pure_spatial.
  - cancel (((&( "i"))) # Int |-> len).
    cancel (CharArray.full orig (len + 1) (app l (cons 0 nil))).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> (Zlength (paren_prefix_output len l))).
    cancel (IntArray.seg data 0 (Zlength (paren_prefix_output len l)) (paren_prefix_output len l)).
    cancel (IntArray.undef_seg data (Zlength (paren_prefix_output len l)) len).
  - split_pures; try lia; auto.
    unfold paren_final_output.
    rewrite Z.eqb_refl.
    reflexivity.
Qed.

Lemma proof_of_p006_parse_nested_parens_return_wit_1 : p006_parse_nested_parens_return_wit_1.
Proof.
  pre_process.
  subst.
  Exists data_2. Exists output_l_2. Exists output_size_2.
  split_pure_spatial.
  - cancel (CharArray.full orig (len + 1) (app l (cons 0 nil))).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data_2).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> output_size_2).
    cancel (IntArray.seg data_2 0 output_size_2 output_l_2).
    cancel (IntArray.undef_seg data_2 output_size_2 len).
  - split_pures; try lia; auto.
    unfold problem_6_spec, paren_output.
    assert (Hfull : sublist 0 len l = l).
    {
      unfold sublist.
      rewrite H1.
      simpl.
      rewrite firstn_all2 by lia.
      reflexivity.
    }
    unfold paren_prefix_output, paren_prefix_in_group, paren_prefix_max, paren_prefix_state in H8.
    rewrite Hfull in H8.
    exact H8.
Qed.
