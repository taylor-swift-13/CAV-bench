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
From SimpleC.EE.CAV.verify_20260623_19415921804_p006_parse_nested_parens Require Import p006_parse_nested_parens_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p006_parse_nested_parens.
Local Open Scope sac.

Lemma proof_of_p006_parse_nested_parens_entail_wit_1 : p006_parse_nested_parens_entail_wit_1.
Proof.
  pre_process; subst.
  Exists (@nil Z) 0.
  match goal with
  | |- context [IntArray.undef_full ?p ?n] =>
      sep_apply_l_atomic (IntArray.undef_full_to_undef_seg p n)
  end.
  repeat (split_pure_spatial || split_pures);
    try solve [cancel];
    try solve [
      rewrite IntArray.seg_empty;
      repeat (split_pure_spatial || split_pures);
      try solve [cancel];
      dump_pre_spatial; lia
    ];
    try solve [
      dump_pre_spatial;
      unfold paren_prefix_output, paren_prefix_in_group,
        paren_prefix_level, paren_prefix_max, paren_prefix_state;
      simpl; reflexivity
    ];
    try solve [dump_pre_spatial; lia];
    try solve [dump_pre_spatial; assumption].
Qed. 

Lemma proof_of_p006_parse_nested_parens_entail_wit_2_1 : p006_parse_nested_parens_entail_wit_2_1.
Proof.
  pre_process; subst.
  assert (Hch : Znth i l 0 = 32).
  {
    rewrite <- H0; rewrite app_Znth1 by lia; reflexivity.
  }
  assert (Hscan_app : forall (xs ys : list Z) out0 ig lev mx,
    paren_scan_aux (xs ++ ys) out0 ig lev mx =
      match paren_scan_aux xs out0 ig lev mx with
      | (((out1, ig1), lev1), mx1) => paren_scan_aux ys out1 ig1 lev1 mx1
      end).
  {
    induction xs as [| c xs IH]; intros; simpl; [reflexivity | rewrite IH; reflexivity].
  }
  assert (Hstep : paren_prefix_state (i + 1) l =
    (paren_step_output (paren_prefix_output i l) (paren_prefix_in_group i l)
       (paren_prefix_max i l) (Znth i l 0),
     paren_step_in_group (paren_prefix_in_group i l) (Znth i l 0),
     paren_step_level (paren_prefix_in_group i l) (paren_prefix_level i l) (Znth i l 0),
     paren_step_max (paren_prefix_in_group i l) (paren_prefix_level i l)
       (paren_prefix_max i l) (Znth i l 0))).
  {
    unfold paren_prefix_state.
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    rewrite Hscan_app; simpl.
    unfold paren_prefix_output, paren_prefix_in_group,
      paren_prefix_level, paren_prefix_max, paren_prefix_state.
    destruct (paren_scan_aux (sublist 0 i l) (@nil Z) 0 0 0) as [[[out0 ig0] lev0] mx0].
    reflexivity.
  }
  assert (Hout_step :
    app (paren_prefix_output i l) (paren_prefix_max i l :: nil) =
      paren_prefix_output (i + 1) l).
  {
    unfold paren_prefix_output at 2; rewrite Hstep; simpl.
    unfold paren_step_output, paren_final_output; rewrite Hch.
    destruct (Z.eqb (paren_prefix_in_group i l) 0) eqn:Heq;
      [apply Z.eqb_eq in Heq; lia | reflexivity].
  }
  assert (Hig_step : 0 = paren_prefix_in_group (i + 1) l).
  {
    unfold paren_prefix_in_group; rewrite Hstep; simpl.
    unfold paren_step_in_group; rewrite Hch; reflexivity.
  }
  assert (Hlev_step : 0 = paren_prefix_level (i + 1) l).
  {
    unfold paren_prefix_level; rewrite Hstep; simpl.
    unfold paren_step_level; rewrite Hch.
    destruct (Z.eqb (paren_prefix_in_group i l) 0) eqn:Heq;
      [apply Z.eqb_eq in Heq; lia | reflexivity].
  }
  assert (Hmax_step : 0 = paren_prefix_max (i + 1) l).
  {
    unfold paren_prefix_max; rewrite Hstep; simpl.
    unfold paren_step_max; rewrite Hch.
    destruct (Z.eqb (paren_prefix_in_group i l) 0) eqn:Heq;
      [apply Z.eqb_eq in Heq; lia | reflexivity].
  }
  Exists (app (paren_prefix_output i l) (paren_prefix_max i l :: nil))
    (Zlength (paren_prefix_output i l) + 1).
  repeat (split_pure_spatial || split_pures);
    try solve [
      cancel (CharArray.full orig (Zlength l + 1) (l ++ 0 :: nil));
      cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data);
      cancel (&( out # "<anonymous struct>" ->ₛ "size")
        # Int |-> (Zlength (paren_prefix_output i l) + 1));
      cancel (IntArray.seg data 0 (Zlength (paren_prefix_output i l) + 1)
        (app (paren_prefix_output i l) (paren_prefix_max i l :: nil)));
      cancel (IntArray.undef_seg data (Zlength (paren_prefix_output i l) + 1) (Zlength l))
    ];
    try solve [cancel];
    try solve [dump_pre_spatial; lia];
    try solve [dump_pre_spatial; rewrite Zlength_app, Zlength_cons, Zlength_nil; lia];
    try solve [dump_pre_spatial; eassumption];
    try solve [
      dump_pre_spatial; rewrite Hstep; simpl;
      unfold paren_step_output, paren_final_output; rewrite Hch;
      destruct (Z.eqb (paren_prefix_in_group i l) 0) eqn:Heq;
      [apply Z.eqb_eq in Heq; lia | reflexivity]
    ];
    try solve [
      dump_pre_spatial; rewrite Hstep; simpl;
      unfold paren_step_in_group; rewrite Hch; reflexivity
    ];
    try solve [
      dump_pre_spatial; rewrite Hstep; simpl;
      unfold paren_step_level; rewrite Hch;
      destruct (Z.eqb (paren_prefix_in_group i l) 0) eqn:Heq;
      [apply Z.eqb_eq in Heq; lia | reflexivity]
    ];
    try solve [
      dump_pre_spatial; rewrite Hstep; simpl;
      unfold paren_step_max; rewrite Hch;
      destruct (Z.eqb (paren_prefix_in_group i l) 0) eqn:Heq;
      [apply Z.eqb_eq in Heq; lia | reflexivity]
    ];
    try solve [dump_pre_spatial; assumption].
Qed. 

Lemma proof_of_p006_parse_nested_parens_entail_wit_2_2 : p006_parse_nested_parens_entail_wit_2_2.
Proof.
  pre_process; subst.
  assert (Hch : Znth i l 0 = 32).
  {
    rewrite <- H; rewrite app_Znth1 by lia; reflexivity.
  }
  assert (Hscan_app : forall (xs ys : list Z) out0 ig lev mx,
    paren_scan_aux (xs ++ ys) out0 ig lev mx =
      match paren_scan_aux xs out0 ig lev mx with
      | (((out1, ig1), lev1), mx1) => paren_scan_aux ys out1 ig1 lev1 mx1
      end).
  {
    induction xs as [| c xs IH]; intros; simpl; [reflexivity | rewrite IH; reflexivity].
  }
  assert (Hstep : paren_prefix_state (i + 1) l =
    (paren_step_output (paren_prefix_output i l) (paren_prefix_in_group i l)
       (paren_prefix_max i l) (Znth i l 0),
     paren_step_in_group (paren_prefix_in_group i l) (Znth i l 0),
     paren_step_level (paren_prefix_in_group i l) (paren_prefix_level i l) (Znth i l 0),
     paren_step_max (paren_prefix_in_group i l) (paren_prefix_level i l)
       (paren_prefix_max i l) (Znth i l 0))).
  {
    unfold paren_prefix_state.
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    rewrite Hscan_app; simpl.
    unfold paren_prefix_output, paren_prefix_in_group,
      paren_prefix_level, paren_prefix_max, paren_prefix_state.
    destruct (paren_scan_aux (sublist 0 i l) (@nil Z) 0 0 0) as [[[out0 ig0] lev0] mx0].
    reflexivity.
  }
  assert (Hout_step : paren_prefix_output i l = paren_prefix_output (i + 1) l).
  {
    unfold paren_prefix_output at 2; rewrite Hstep; simpl.
    unfold paren_step_output, paren_final_output; rewrite Hch.
    destruct (Z.eqb (paren_prefix_in_group i l) 0) eqn:Heq;
      [reflexivity | apply Z.eqb_neq in Heq; lia].
  }
  assert (Hig_step : paren_prefix_in_group i l = paren_prefix_in_group (i + 1) l).
  {
    unfold paren_prefix_in_group at 2; rewrite Hstep; simpl.
    unfold paren_step_in_group; rewrite Hch; exact H26.
  }
  assert (Hlev_step : paren_prefix_level i l = paren_prefix_level (i + 1) l).
  {
    unfold paren_prefix_level at 2; rewrite Hstep; simpl.
    unfold paren_step_level; rewrite Hch.
    destruct (Z.eqb (paren_prefix_in_group i l) 0) eqn:Heq;
      [reflexivity | apply Z.eqb_neq in Heq; lia].
  }
  assert (Hmax_step : paren_prefix_max i l = paren_prefix_max (i + 1) l).
  {
    unfold paren_prefix_max at 2; rewrite Hstep; simpl.
    unfold paren_step_max; rewrite Hch.
    destruct (Z.eqb (paren_prefix_in_group i l) 0) eqn:Heq;
      [reflexivity | apply Z.eqb_neq in Heq; lia].
  }
  Exists (paren_prefix_output i l) (Zlength (paren_prefix_output i l)).
  repeat (split_pure_spatial || split_pures);
    try solve [
      cancel (CharArray.full orig (Zlength l + 1) (l ++ 0 :: nil));
      cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data);
      cancel (&( out # "<anonymous struct>" ->ₛ "size")
        # Int |-> Zlength (paren_prefix_output i l));
      cancel (IntArray.seg data 0 (Zlength (paren_prefix_output i l))
        (paren_prefix_output i l));
      cancel (IntArray.undef_seg data (Zlength (paren_prefix_output i l)) (Zlength l))
    ];
    try solve [cancel];
    try solve [dump_pre_spatial; lia];
    try solve [dump_pre_spatial; eassumption];
    try solve [
      dump_pre_spatial; rewrite Hstep; simpl;
      unfold paren_step_output, paren_final_output; rewrite Hch;
      destruct (Z.eqb (paren_prefix_in_group i l) 0) eqn:Heq;
      [reflexivity | apply Z.eqb_neq in Heq; lia]
    ];
    try solve [
      dump_pre_spatial; rewrite Hstep; simpl;
      unfold paren_step_in_group; rewrite Hch; lia
    ];
    try solve [
      dump_pre_spatial; rewrite Hstep; simpl;
      unfold paren_step_level; rewrite Hch;
      destruct (Z.eqb (paren_prefix_in_group i l) 0) eqn:Heq;
      [reflexivity | apply Z.eqb_neq in Heq; lia]
    ];
    try solve [
      dump_pre_spatial; rewrite Hstep; simpl;
      unfold paren_step_max; rewrite Hch;
      destruct (Z.eqb (paren_prefix_in_group i l) 0) eqn:Heq;
      [reflexivity | apply Z.eqb_neq in Heq; lia]
    ];
    try solve [dump_pre_spatial; assumption].
Qed. 

Lemma proof_of_p006_parse_nested_parens_entail_wit_2_3 : p006_parse_nested_parens_entail_wit_2_3.
Proof.
  pre_process; subst.
  assert (Hch : Znth i l 0 = 40).
  {
    rewrite <- H0; rewrite app_Znth1 by lia; reflexivity.
  }
  assert (Hscan_app : forall (xs ys : list Z) out0 ig lev mx,
    paren_scan_aux (xs ++ ys) out0 ig lev mx =
      match paren_scan_aux xs out0 ig lev mx with
      | (((out1, ig1), lev1), mx1) => paren_scan_aux ys out1 ig1 lev1 mx1
      end).
  {
    induction xs as [| c xs IH]; intros; simpl; [reflexivity | rewrite IH; reflexivity].
  }
  assert (Hstep : paren_prefix_state (i + 1) l =
    (paren_step_output (paren_prefix_output i l) (paren_prefix_in_group i l)
       (paren_prefix_max i l) (Znth i l 0),
     paren_step_in_group (paren_prefix_in_group i l) (Znth i l 0),
     paren_step_level (paren_prefix_in_group i l) (paren_prefix_level i l) (Znth i l 0),
     paren_step_max (paren_prefix_in_group i l) (paren_prefix_level i l)
       (paren_prefix_max i l) (Znth i l 0))).
  {
    unfold paren_prefix_state.
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    rewrite Hscan_app; simpl.
    unfold paren_prefix_output, paren_prefix_in_group,
      paren_prefix_level, paren_prefix_max, paren_prefix_state.
    destruct (paren_scan_aux (sublist 0 i l) (@nil Z) 0 0 0) as [[[out0 ig0] lev0] mx0].
    reflexivity.
  }
  assert (Hout_step : paren_prefix_output i l = paren_prefix_output (i + 1) l).
  {
    unfold paren_prefix_output at 2; rewrite Hstep; simpl.
    unfold paren_step_output; rewrite Hch; reflexivity.
  }
  assert (Hig_step : 1 = paren_prefix_in_group (i + 1) l).
  {
    unfold paren_prefix_in_group; rewrite Hstep; simpl.
    unfold paren_step_in_group; rewrite Hch; reflexivity.
  }
  assert (Hlev_step : paren_prefix_level i l + 1 = paren_prefix_level (i + 1) l).
  {
    unfold paren_prefix_level at 2; rewrite Hstep; simpl.
    unfold paren_step_level; rewrite Hch; reflexivity.
  }
  assert (Hmax_step : paren_prefix_level i l + 1 = paren_prefix_max (i + 1) l).
  {
    unfold paren_prefix_max; rewrite Hstep; simpl.
    unfold paren_step_max, paren_zmax; rewrite Hch; cbn.
    destruct (Z.leb (paren_prefix_max i l) (paren_prefix_level i l + 1)) eqn:Hle;
      [reflexivity | apply Z.leb_gt in Hle; lia].
  }
  Exists (paren_prefix_output i l) (Zlength (paren_prefix_output i l)).
  repeat (split_pure_spatial || split_pures);
    try solve [
      cancel (CharArray.full orig (Zlength l + 1) (l ++ 0 :: nil));
      cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data);
      cancel (&( out # "<anonymous struct>" ->ₛ "size")
        # Int |-> Zlength (paren_prefix_output i l));
      cancel (IntArray.seg data 0 (Zlength (paren_prefix_output i l))
        (paren_prefix_output i l));
      cancel (IntArray.undef_seg data (Zlength (paren_prefix_output i l)) (Zlength l))
    ];
    try solve [cancel];
    try solve [dump_pre_spatial; lia];
    try solve [dump_pre_spatial; eassumption];
    try solve [
      dump_pre_spatial; rewrite Hstep; simpl;
      unfold paren_step_output, paren_step_in_group, paren_step_level,
        paren_step_max, paren_zmax; rewrite Hch;
      destruct (Z.leb (paren_prefix_max i l) (paren_prefix_level i l + 1)) eqn:Hle;
      [reflexivity | apply Z.leb_gt in Hle; lia]
    ];
    try solve [dump_pre_spatial; assumption].
Qed. 

Lemma proof_of_p006_parse_nested_parens_entail_wit_2_4 : p006_parse_nested_parens_entail_wit_2_4.
Proof.
  pre_process; subst.
  assert (Hch : Znth i l 0 = 40).
  {
    rewrite <- H0; rewrite app_Znth1 by lia; reflexivity.
  }
  assert (Hscan_app : forall (xs ys : list Z) out0 ig lev mx,
    paren_scan_aux (xs ++ ys) out0 ig lev mx =
      match paren_scan_aux xs out0 ig lev mx with
      | (((out1, ig1), lev1), mx1) => paren_scan_aux ys out1 ig1 lev1 mx1
      end).
  {
    induction xs as [| c xs IH]; intros; simpl; [reflexivity | rewrite IH; reflexivity].
  }
  assert (Hstep : paren_prefix_state (i + 1) l =
    (paren_step_output (paren_prefix_output i l) (paren_prefix_in_group i l)
       (paren_prefix_max i l) (Znth i l 0),
     paren_step_in_group (paren_prefix_in_group i l) (Znth i l 0),
     paren_step_level (paren_prefix_in_group i l) (paren_prefix_level i l) (Znth i l 0),
     paren_step_max (paren_prefix_in_group i l) (paren_prefix_level i l)
       (paren_prefix_max i l) (Znth i l 0))).
  {
    unfold paren_prefix_state.
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    rewrite Hscan_app; simpl.
    unfold paren_prefix_output, paren_prefix_in_group,
      paren_prefix_level, paren_prefix_max, paren_prefix_state.
    destruct (paren_scan_aux (sublist 0 i l) (@nil Z) 0 0 0) as [[[out0 ig0] lev0] mx0].
    reflexivity.
  }
  assert (Hout_step : paren_prefix_output i l = paren_prefix_output (i + 1) l).
  {
    unfold paren_prefix_output at 2; rewrite Hstep; simpl.
    unfold paren_step_output; rewrite Hch; reflexivity.
  }
  assert (Hig_step : 1 = paren_prefix_in_group (i + 1) l).
  {
    unfold paren_prefix_in_group; rewrite Hstep; simpl.
    unfold paren_step_in_group; rewrite Hch; reflexivity.
  }
  assert (Hlev_step : paren_prefix_level i l + 1 = paren_prefix_level (i + 1) l).
  {
    unfold paren_prefix_level at 2; rewrite Hstep; simpl.
    unfold paren_step_level; rewrite Hch; reflexivity.
  }
  assert (Hmax_step : paren_prefix_max i l = paren_prefix_max (i + 1) l).
  {
    unfold paren_prefix_max at 2; rewrite Hstep; simpl.
    unfold paren_step_max, paren_zmax; rewrite Hch; cbn.
    destruct (Z.leb (paren_prefix_max i l) (paren_prefix_level i l + 1)) eqn:Hle;
      [apply Z.leb_le in Hle; symmetry; apply Z.le_antisymm; lia | reflexivity].
  }
  Exists (paren_prefix_output i l) (Zlength (paren_prefix_output i l)).
  repeat (split_pure_spatial || split_pures);
    try solve [
      cancel (CharArray.full orig (Zlength l + 1) (l ++ 0 :: nil));
      cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data);
      cancel (&( out # "<anonymous struct>" ->ₛ "size")
        # Int |-> Zlength (paren_prefix_output i l));
      cancel (IntArray.seg data 0 (Zlength (paren_prefix_output i l))
        (paren_prefix_output i l));
      cancel (IntArray.undef_seg data (Zlength (paren_prefix_output i l)) (Zlength l))
    ];
    try solve [cancel];
    try solve [dump_pre_spatial; lia];
    try solve [dump_pre_spatial; eassumption];
    try solve [
      dump_pre_spatial; rewrite Hstep; simpl;
      unfold paren_step_output, paren_step_in_group, paren_step_level,
        paren_step_max, paren_zmax; rewrite Hch;
      destruct (Z.leb (paren_prefix_max i l) (paren_prefix_level i l + 1)) eqn:Hle;
      [apply Z.leb_le in Hle; lia | reflexivity]
    ];
    try solve [dump_pre_spatial; assumption].
Qed. 

Lemma proof_of_p006_parse_nested_parens_entail_wit_2_5 : p006_parse_nested_parens_entail_wit_2_5.
Proof.
  pre_process; subst.
  assert (Hn40 : Znth i l 0 <> 40).
  {
    intro HC; apply H0; rewrite app_Znth1 by lia; exact HC.
  }
  assert (Hn32 : Znth i l 0 <> 32).
  {
    intro HC; apply H1; rewrite app_Znth1 by lia; exact HC.
  }
  assert (Hscan_app : forall (xs ys : list Z) out0 ig lev mx,
    paren_scan_aux (xs ++ ys) out0 ig lev mx =
      match paren_scan_aux xs out0 ig lev mx with
      | (((out1, ig1), lev1), mx1) => paren_scan_aux ys out1 ig1 lev1 mx1
      end).
  {
    induction xs as [| c xs IH]; intros; simpl; [reflexivity | rewrite IH; reflexivity].
  }
  assert (Hstep : paren_prefix_state (i + 1) l =
    (paren_step_output (paren_prefix_output i l) (paren_prefix_in_group i l)
       (paren_prefix_max i l) (Znth i l 0),
     paren_step_in_group (paren_prefix_in_group i l) (Znth i l 0),
     paren_step_level (paren_prefix_in_group i l) (paren_prefix_level i l) (Znth i l 0),
     paren_step_max (paren_prefix_in_group i l) (paren_prefix_level i l)
       (paren_prefix_max i l) (Znth i l 0))).
  {
    unfold paren_prefix_state.
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    rewrite Hscan_app; simpl.
    unfold paren_prefix_output, paren_prefix_in_group,
      paren_prefix_level, paren_prefix_max, paren_prefix_state.
    destruct (paren_scan_aux (sublist 0 i l) (@nil Z) 0 0 0) as [[[out0 ig0] lev0] mx0].
    reflexivity.
  }
  assert (Hout_step : paren_prefix_output i l = paren_prefix_output (i + 1) l).
  {
    unfold paren_prefix_output at 2; rewrite Hstep; simpl.
    unfold paren_step_output.
    destruct (Z.eqb (Znth i l 0) 32) eqn:Heq32;
      [apply Z.eqb_eq in Heq32; lia | reflexivity].
  }
  assert (Hig_step : 1 = paren_prefix_in_group (i + 1) l).
  {
    unfold paren_prefix_in_group; rewrite Hstep; simpl.
    unfold paren_step_in_group.
    destruct (Z.eqb (Znth i l 0) 32) eqn:Heq32;
      [apply Z.eqb_eq in Heq32; lia | reflexivity].
  }
  assert (Hlev_step : paren_prefix_level i l - 1 = paren_prefix_level (i + 1) l).
  {
    unfold paren_prefix_level at 2; rewrite Hstep; simpl.
    unfold paren_step_level.
    destruct (Z.eqb (Znth i l 0) 32) eqn:Heq32;
      [apply Z.eqb_eq in Heq32; lia |].
    destruct (Z.eqb (Znth i l 0) 40) eqn:Heq40;
      [apply Z.eqb_eq in Heq40; lia |].
    destruct (Z.ltb 0 (paren_prefix_level i l)) eqn:Hlt;
      [reflexivity | apply Z.ltb_ge in Hlt; lia].
  }
  assert (Hmax_step : paren_prefix_max i l = paren_prefix_max (i + 1) l).
  {
    unfold paren_prefix_max at 2; rewrite Hstep; simpl.
    unfold paren_step_max.
    destruct (Z.eqb (Znth i l 0) 32) eqn:Heq32;
      [apply Z.eqb_eq in Heq32; lia |].
    destruct (Z.eqb (Znth i l 0) 40) eqn:Heq40;
      [apply Z.eqb_eq in Heq40; lia | reflexivity].
  }
  Exists (paren_prefix_output i l) (Zlength (paren_prefix_output i l)).
  repeat (split_pure_spatial || split_pures);
    try solve [
      cancel (CharArray.full orig (Zlength l + 1) (l ++ 0 :: nil));
      cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data);
      cancel (&( out # "<anonymous struct>" ->ₛ "size")
        # Int |-> Zlength (paren_prefix_output i l));
      cancel (IntArray.seg data 0 (Zlength (paren_prefix_output i l))
        (paren_prefix_output i l));
      cancel (IntArray.undef_seg data (Zlength (paren_prefix_output i l)) (Zlength l))
    ];
    try solve [cancel];
    try solve [dump_pre_spatial; lia];
    try solve [dump_pre_spatial; eassumption];
    try solve [
      dump_pre_spatial; rewrite Hstep; simpl;
      unfold paren_step_output, paren_step_in_group, paren_step_level,
        paren_step_max; 
      destruct (Z.eqb (Znth i l 0) 32) eqn:Heq32;
      [apply Z.eqb_eq in Heq32; lia |];
      destruct (Z.eqb (Znth i l 0) 40) eqn:Heq40;
      [apply Z.eqb_eq in Heq40; lia |];
      destruct (Z.ltb 0 (paren_prefix_level i l)) eqn:Hlt;
      [reflexivity | apply Z.ltb_ge in Hlt; lia]
    ];
    try solve [dump_pre_spatial; assumption].
Qed. 

Lemma proof_of_p006_parse_nested_parens_entail_wit_2_6 : p006_parse_nested_parens_entail_wit_2_6.
Proof.
  pre_process; subst.
  assert (Hn40 : Znth i l 0 <> 40).
  {
    intro HC; apply H0; rewrite app_Znth1 by lia; exact HC.
  }
  assert (Hn32 : Znth i l 0 <> 32).
  {
    intro HC; apply H1; rewrite app_Znth1 by lia; exact HC.
  }
  assert (Hscan_app : forall (xs ys : list Z) out0 ig lev mx,
    paren_scan_aux (xs ++ ys) out0 ig lev mx =
      match paren_scan_aux xs out0 ig lev mx with
      | (((out1, ig1), lev1), mx1) => paren_scan_aux ys out1 ig1 lev1 mx1
      end).
  {
    induction xs as [| c xs IH]; intros; simpl; [reflexivity | rewrite IH; reflexivity].
  }
  assert (Hstep : paren_prefix_state (i + 1) l =
    (paren_step_output (paren_prefix_output i l) (paren_prefix_in_group i l)
       (paren_prefix_max i l) (Znth i l 0),
     paren_step_in_group (paren_prefix_in_group i l) (Znth i l 0),
     paren_step_level (paren_prefix_in_group i l) (paren_prefix_level i l) (Znth i l 0),
     paren_step_max (paren_prefix_in_group i l) (paren_prefix_level i l)
       (paren_prefix_max i l) (Znth i l 0))).
  {
    unfold paren_prefix_state.
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single 0 i l) by lia.
    rewrite Hscan_app; simpl.
    unfold paren_prefix_output, paren_prefix_in_group,
      paren_prefix_level, paren_prefix_max, paren_prefix_state.
    destruct (paren_scan_aux (sublist 0 i l) (@nil Z) 0 0 0) as [[[out0 ig0] lev0] mx0].
    reflexivity.
  }
  assert (Hout_step : paren_prefix_output i l = paren_prefix_output (i + 1) l).
  {
    unfold paren_prefix_output at 2; rewrite Hstep; simpl.
    unfold paren_step_output.
    destruct (Z.eqb (Znth i l 0) 32) eqn:Heq32;
      [apply Z.eqb_eq in Heq32; lia | reflexivity].
  }
  assert (Hig_step : 1 = paren_prefix_in_group (i + 1) l).
  {
    unfold paren_prefix_in_group; rewrite Hstep; simpl.
    unfold paren_step_in_group.
    destruct (Z.eqb (Znth i l 0) 32) eqn:Heq32;
      [apply Z.eqb_eq in Heq32; lia | reflexivity].
  }
  assert (Hlev_step : paren_prefix_level i l = paren_prefix_level (i + 1) l).
  {
    unfold paren_prefix_level at 2; rewrite Hstep; simpl.
    unfold paren_step_level.
    destruct (Z.eqb (Znth i l 0) 32) eqn:Heq32;
      [apply Z.eqb_eq in Heq32; lia |].
    destruct (Z.eqb (Znth i l 0) 40) eqn:Heq40;
      [apply Z.eqb_eq in Heq40; lia |].
    destruct (Z.ltb 0 (paren_prefix_level i l)) eqn:Hlt;
      [apply Z.ltb_lt in Hlt; lia | lia].
  }
  assert (Hmax_step : paren_prefix_max i l = paren_prefix_max (i + 1) l).
  {
    unfold paren_prefix_max at 2; rewrite Hstep; simpl.
    unfold paren_step_max.
    destruct (Z.eqb (Znth i l 0) 32) eqn:Heq32;
      [apply Z.eqb_eq in Heq32; lia |].
    destruct (Z.eqb (Znth i l 0) 40) eqn:Heq40;
      [apply Z.eqb_eq in Heq40; lia | reflexivity].
  }
  Exists (paren_prefix_output i l) (Zlength (paren_prefix_output i l)).
  repeat (split_pure_spatial || split_pures);
    try solve [
      cancel (CharArray.full orig (Zlength l + 1) (l ++ 0 :: nil));
      cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data);
      cancel (&( out # "<anonymous struct>" ->ₛ "size")
        # Int |-> Zlength (paren_prefix_output i l));
      cancel (IntArray.seg data 0 (Zlength (paren_prefix_output i l))
        (paren_prefix_output i l));
      cancel (IntArray.undef_seg data (Zlength (paren_prefix_output i l)) (Zlength l))
    ];
    try solve [cancel];
    try solve [dump_pre_spatial; lia];
    try solve [dump_pre_spatial; eassumption];
    try solve [
      dump_pre_spatial; rewrite Hstep; simpl;
      unfold paren_step_output, paren_step_in_group, paren_step_level,
        paren_step_max; 
      destruct (Z.eqb (Znth i l 0) 32) eqn:Heq32;
      [apply Z.eqb_eq in Heq32; lia |];
      destruct (Z.eqb (Znth i l 0) 40) eqn:Heq40;
      [apply Z.eqb_eq in Heq40; lia |];
      destruct (Z.ltb 0 (paren_prefix_level i l)) eqn:Hlt;
      [apply Z.ltb_lt in Hlt; lia | reflexivity]
    ];
    try solve [dump_pre_spatial; assumption].
Qed. 

Lemma proof_of_p006_parse_nested_parens_entail_wit_3 : p006_parse_nested_parens_entail_wit_3.
Proof.
  pre_process; subst.
  Exists (paren_prefix_output (i + 1) l) (Zlength (paren_prefix_output (i + 1) l)).
  repeat (split_pure_spatial || split_pures);
    try solve [
      cancel (CharArray.full orig (Zlength l + 1) (l ++ 0 :: nil));
      cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data);
      cancel (&( out # "<anonymous struct>" ->ₛ "size")
        # Int |-> Zlength (paren_prefix_output (i + 1) l));
      cancel (IntArray.seg data 0 (Zlength (paren_prefix_output (i + 1) l))
        (paren_prefix_output (i + 1) l));
      cancel (IntArray.undef_seg data (Zlength (paren_prefix_output (i + 1) l)) (Zlength l))
    ];
    try solve [cancel];
    try solve [dump_pre_spatial; lia];
    try solve [dump_pre_spatial; eassumption];
    try solve [dump_pre_spatial; reflexivity];
    try solve [dump_pre_spatial; assumption].
Qed. 

Lemma proof_of_p006_parse_nested_parens_entail_wit_4_1 : p006_parse_nested_parens_entail_wit_4_1.
Proof.
  pre_process; subst.
  assert (Hi : i = Zlength l) by lia.
  subst i.
  assert (Hfinal :
    app (paren_prefix_output (Zlength l) l) (paren_prefix_max (Zlength l) l :: nil) =
      paren_final_output (paren_prefix_output (Zlength l) l)
        (paren_prefix_in_group (Zlength l) l) (paren_prefix_max (Zlength l) l)).
  {
    unfold paren_final_output.
    destruct (Z.eqb (paren_prefix_in_group (Zlength l) l) 0) eqn:Heq;
      [apply Z.eqb_eq in Heq; lia | reflexivity].
  }
  assert (Hspec :
    problem_6_spec l
      (app (paren_prefix_output (Zlength l) l) (paren_prefix_max (Zlength l) l :: nil))).
  {
    unfold problem_6_spec, paren_output.
    rewrite Hfinal.
    unfold paren_prefix_output, paren_prefix_in_group, paren_prefix_max, paren_prefix_state.
    rewrite (sublist_self l (Zlength l)) by reflexivity.
    reflexivity.
  }
  Exists (app (paren_prefix_output (Zlength l) l) (paren_prefix_max (Zlength l) l :: nil))
    (Zlength (paren_prefix_output (Zlength l) l) + 1).
  repeat (split_pure_spatial || split_pures);
    try solve [
      cancel (&( "i" ) # Int |-> Zlength l);
      cancel (CharArray.full orig (Zlength l + 1) (l ++ 0 :: nil));
      cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data);
      cancel (&( out # "<anonymous struct>" ->ₛ "size")
        # Int |-> (Zlength (paren_prefix_output (Zlength l) l) + 1));
      cancel (IntArray.seg data 0 (Zlength (paren_prefix_output (Zlength l) l) + 1)
        (app (paren_prefix_output (Zlength l) l) (paren_prefix_max (Zlength l) l :: nil)));
      cancel (IntArray.undef_seg data (Zlength (paren_prefix_output (Zlength l) l) + 1) (Zlength l))
    ];
    try solve [cancel];
    try solve [dump_pre_spatial; rewrite Zlength_app, Zlength_cons, Zlength_nil; lia];
    try solve [dump_pre_spatial; lia];
    try solve [dump_pre_spatial; eassumption];
    try solve [dump_pre_spatial; reflexivity];
    try solve [
      dump_pre_spatial;
      unfold paren_final_output;
      destruct (Z.eqb (paren_prefix_in_group (Zlength l) l) 0) eqn:Heq;
      [apply Z.eqb_eq in Heq; lia | reflexivity]
    ];
    try solve [
      dump_pre_spatial;
      unfold problem_6_spec, paren_output;
      unfold paren_prefix_output, paren_prefix_in_group, paren_prefix_max, paren_prefix_state;
      rewrite (sublist_self l (Zlength l)) by reflexivity;
      reflexivity
    ];
    try solve [dump_pre_spatial; assumption].
Qed. 

Lemma proof_of_p006_parse_nested_parens_entail_wit_4_2 : p006_parse_nested_parens_entail_wit_4_2.
Proof.
  pre_process; subst.
  assert (Hi : i = Zlength l) by lia.
  subst i.
  assert (Hfinal :
    paren_prefix_output (Zlength l) l =
      paren_final_output (paren_prefix_output (Zlength l) l)
        (paren_prefix_in_group (Zlength l) l) (paren_prefix_max (Zlength l) l)).
  {
    unfold paren_final_output.
    destruct (Z.eqb (paren_prefix_in_group (Zlength l) l) 0) eqn:Heq;
      [reflexivity | apply Z.eqb_neq in Heq; lia].
  }
  assert (Hspec : problem_6_spec l (paren_prefix_output (Zlength l) l)).
  {
    unfold problem_6_spec, paren_output.
    rewrite Hfinal.
    unfold paren_prefix_output, paren_prefix_in_group, paren_prefix_max, paren_prefix_state.
    rewrite (sublist_self l (Zlength l)) by reflexivity.
    reflexivity.
  }
  Exists (paren_prefix_output (Zlength l) l) (Zlength (paren_prefix_output (Zlength l) l)).
  repeat (split_pure_spatial || split_pures);
    try solve [
      cancel (&( "i" ) # Int |-> Zlength l);
      cancel (CharArray.full orig (Zlength l + 1) (l ++ 0 :: nil));
      cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data);
      cancel (&( out # "<anonymous struct>" ->ₛ "size")
        # Int |-> Zlength (paren_prefix_output (Zlength l) l));
      cancel (IntArray.seg data 0 (Zlength (paren_prefix_output (Zlength l) l))
        (paren_prefix_output (Zlength l) l));
      cancel (IntArray.undef_seg data (Zlength (paren_prefix_output (Zlength l) l)) (Zlength l))
    ];
    try solve [cancel];
    try solve [dump_pre_spatial; lia];
    try solve [dump_pre_spatial; eassumption];
    try solve [dump_pre_spatial; reflexivity];
    try solve [
      dump_pre_spatial;
      unfold paren_final_output;
      destruct (Z.eqb (paren_prefix_in_group (Zlength l) l) 0) eqn:Heq;
      [reflexivity | apply Z.eqb_neq in Heq; lia]
    ];
    try solve [
      dump_pre_spatial;
      unfold problem_6_spec, paren_output;
      unfold paren_prefix_output, paren_prefix_in_group, paren_prefix_max, paren_prefix_state;
      rewrite (sublist_self l (Zlength l)) by reflexivity;
      reflexivity
    ];
    try solve [dump_pre_spatial; assumption].
Qed. 

Lemma proof_of_p006_parse_nested_parens_return_wit_1 : p006_parse_nested_parens_return_wit_1.
Proof.
  pre_process; subst.
  Exists data_2 (paren_final_output (paren_prefix_output (Zlength l) l)
    (paren_prefix_in_group (Zlength l) l) (paren_prefix_max (Zlength l) l))
    (Zlength (paren_final_output (paren_prefix_output (Zlength l) l)
      (paren_prefix_in_group (Zlength l) l) (paren_prefix_max (Zlength l) l))).
  repeat (split_pure_spatial || split_pures);
    try solve [
      cancel (CharArray.full orig (Zlength l + 1) (l ++ 0 :: nil));
      cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data_2);
      cancel (&( out # "<anonymous struct>" ->ₛ "size")
        # Int |-> Zlength (paren_final_output (paren_prefix_output (Zlength l) l)
          (paren_prefix_in_group (Zlength l) l) (paren_prefix_max (Zlength l) l)));
      cancel (IntArray.seg data_2 0
        (Zlength (paren_final_output (paren_prefix_output (Zlength l) l)
          (paren_prefix_in_group (Zlength l) l) (paren_prefix_max (Zlength l) l)))
        (paren_final_output (paren_prefix_output (Zlength l) l)
          (paren_prefix_in_group (Zlength l) l) (paren_prefix_max (Zlength l) l)));
      cancel (IntArray.undef_seg data_2
        (Zlength (paren_final_output (paren_prefix_output (Zlength l) l)
          (paren_prefix_in_group (Zlength l) l) (paren_prefix_max (Zlength l) l))) (Zlength l))
    ];
    try solve [cancel];
    try solve [dump_pre_spatial; lia];
    try solve [dump_pre_spatial; reflexivity];
    try solve [
      dump_pre_spatial;
      unfold problem_6_spec, paren_output;
      unfold paren_prefix_output, paren_prefix_in_group, paren_prefix_max, paren_prefix_state;
      rewrite (sublist_self l (Zlength l)) by reflexivity;
      reflexivity
    ];
    try solve [dump_pre_spatial; assumption].
Qed. 
