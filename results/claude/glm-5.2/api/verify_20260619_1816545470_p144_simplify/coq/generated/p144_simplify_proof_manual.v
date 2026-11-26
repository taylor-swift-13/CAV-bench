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
From SimpleC.EE.CAV.verify_20260619_1816545470_p144_simplify Require Import p144_simplify_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p144_simplify.
Local Open Scope sac.

Lemma proof_of_p144_simplify_safety_wit_7 : p144_simplify_safety_wit_7.
Proof.
  pre_process.
  match goal with H: fraction_parts lx sx ax bx |- _ =>
    unfold fraction_parts in H;
    destruct H as [Hsx [Hslash [Hdig_num [Hdig_den [Haxdef [Hbxdef [Hnumrange [Hdenrange [Haxpos Hbxpos]]]]]]]]]
  end.
  match goal with H: fraction_values_safe ax bx cn dn |- _ =>
    unfold fraction_values_safe in H;
    destruct H as [Haxsafe [Hbxsafe [Hcnsafe Hdnsafe]]]
  end.
  split_pures; dump_pre_spatial; try lia;
    assert (Happ: Znth i (lx ++ 0 :: nil) 0 = Znth i lx 0) by (rewrite app_Znth1; lia);
    rewrite Happ in *;
    assert (Hi_sx: i < sx) by (destruct (Z_lt_ge_dec i sx); [lia| assert (i = sx) by lia; subst; contradiction]);
    specialize (Hdig_num i ltac:(lia));
    unfold digit_char in Hdig_num; lia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_8 : p144_simplify_safety_wit_8.
Proof.
  pre_process.
  match goal with H: fraction_parts lx sx ax bx |- _ =>
    unfold fraction_parts in H;
    destruct H as [Hsx [Hslash [Hdig_num [Hdig_den [Haxdef [Hbxdef [Hnumrange [Hdenrange [Haxpos Hbxpos]]]]]]]]]
  end.
  split_pures; dump_pre_spatial; try lia;
    assert (Happ: Znth i (lx ++ 0 :: nil) 0 = Znth i lx 0) by (rewrite app_Znth1; lia);
    rewrite Happ in *;
    assert (Hi_sx: i < sx) by (destruct (Z_lt_ge_dec i sx); [lia| assert (i = sx) by lia; subst; contradiction]);
    specialize (Hdig_num i ltac:(lia)); unfold digit_char in Hdig_num; lia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_9 : p144_simplify_safety_wit_9.
Proof.
  pre_process.
  match goal with H: fraction_values_safe ax bx cn dn |- _ => unfold fraction_values_safe in H end.
  split_pures; try (dump_pre_spatial; lia); try lia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_15 : p144_simplify_safety_wit_15.
Proof.
  pre_process.
  match goal with H: fraction_parts lx sx ax bx |- _ =>
    unfold fraction_parts in H;
    destruct H as [Hsx [Hslash [Hdig_num [Hdig_den [Haxdef [Hbxdef [Hnumrange [Hdenrange [Haxpos Hbxpos]]]]]]]]]
  end.
  match goal with H: fraction_values_safe ax bx cn dn |- _ => unfold fraction_values_safe in H; destruct H as [Haxsafe [Hbxsafe [Hcnsafe Hdnsafe]]] end.
  split_pures; dump_pre_spatial; try lia;
    assert (Happ: Znth i (lx ++ 0 :: nil) 0 = Znth i lx 0) by (rewrite app_Znth1; lia);
    rewrite Happ in *; specialize (Hdig_den i ltac:(lia)); unfold digit_char in Hdig_den; lia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_16 : p144_simplify_safety_wit_16.
Proof.
  pre_process.
  match goal with H: fraction_parts lx sx ax bx |- _ =>
    unfold fraction_parts in H; destruct H as [Hsx [Hslash [Hdig_num [Hdig_den _]]]]
  end.
  split_pures; dump_pre_spatial; try lia;
    assert (Happ: Znth i (lx ++ 0 :: nil) 0 = Znth i lx 0) by (rewrite app_Znth1; lia);
    rewrite Happ in *; specialize (Hdig_den i ltac:(lia)); unfold digit_char in Hdig_den; lia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_17 : p144_simplify_safety_wit_17.
Proof.
  pre_process.
  match goal with H: fraction_values_safe ax bx cn dn |- _ => unfold fraction_values_safe in H end.
  split_pures; try (dump_pre_spatial; lia); try lia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_23 : p144_simplify_safety_wit_23.
Proof.
  pre_process.
  match goal with H: fraction_parts ln sn cn dn |- _ =>
    unfold fraction_parts in H;
    destruct H as [Hsn [Hslash [Hdig_num [Hdig_den [Hcndef [Hdndef [Hnumrange [Hdenrange [Hcnpos Hdnpos]]]]]]]]]
  end.
  match goal with H: fraction_values_safe ax bx cn dn |- _ => unfold fraction_values_safe in H; destruct H as [Haxsafe [Hbxsafe [Hcnsafe Hdnsafe]]] end.
  split_pures; dump_pre_spatial; try lia;
    assert (Happ: Znth i (ln ++ 0 :: nil) 0 = Znth i ln 0) by (rewrite app_Znth1; lia);
    rewrite Happ in *;
    assert (Hi_sn: i < sn) by (destruct (Z_lt_ge_dec i sn); [lia| assert (i = sn) by lia; subst; contradiction]);
    specialize (Hdig_num i ltac:(lia)); unfold digit_char in Hdig_num; lia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_24 : p144_simplify_safety_wit_24.
Proof.
  pre_process.
  match goal with H: fraction_parts ln sn cn dn |- _ =>
    unfold fraction_parts in H; destruct H as [Hsn [Hslash [Hdig_num [Hdig_den _]]]]
  end.
  split_pures; dump_pre_spatial; try lia;
    assert (Happ: Znth i (ln ++ 0 :: nil) 0 = Znth i ln 0) by (rewrite app_Znth1; lia);
    rewrite Happ in *;
    assert (Hi_sn: i < sn) by (destruct (Z_lt_ge_dec i sn); [lia| assert (i = sn) by lia; subst; contradiction]);
    specialize (Hdig_num i ltac:(lia)); unfold digit_char in Hdig_num; lia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_25 : p144_simplify_safety_wit_25.
Proof.
  pre_process.
  match goal with H: fraction_values_safe ax bx cn dn |- _ => unfold fraction_values_safe in H end.
  split_pures; try (dump_pre_spatial; lia); try lia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_31 : p144_simplify_safety_wit_31.
Proof.
  pre_process.
  match goal with H: fraction_parts ln sn cn dn |- _ =>
    unfold fraction_parts in H;
    destruct H as [Hsn [Hslash [Hdig_num [Hdig_den [Hcndef [Hdndef [Hnumrange [Hdenrange [Hcnpos Hdnpos]]]]]]]]]
  end.
  match goal with H: fraction_values_safe ax bx cn dn |- _ => unfold fraction_values_safe in H; destruct H as [Haxsafe [Hbxsafe [Hcnsafe Hdnsafe]]] end.
  split_pures; dump_pre_spatial; try lia;
    assert (Happ: Znth i (ln ++ 0 :: nil) 0 = Znth i ln 0) by (rewrite app_Znth1; lia);
    rewrite Happ in *; specialize (Hdig_den i ltac:(lia)); unfold digit_char in Hdig_den; lia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_32 : p144_simplify_safety_wit_32.
Proof.
  pre_process.
  match goal with H: fraction_parts ln sn cn dn |- _ =>
    unfold fraction_parts in H; destruct H as [Hsn [Hslash [Hdig_num [Hdig_den _]]]]
  end.
  split_pures; dump_pre_spatial; try lia;
    assert (Happ: Znth i (ln ++ 0 :: nil) 0 = Znth i ln 0) by (rewrite app_Znth1; lia);
    rewrite Happ in *; specialize (Hdig_den i ltac:(lia)); unfold digit_char in Hdig_den; lia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_33 : p144_simplify_safety_wit_33.
Proof.
  pre_process.
  match goal with H: fraction_values_safe ax bx cn dn |- _ => unfold fraction_values_safe in H end.
  split_pures; try (dump_pre_spatial; lia); try lia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_37 : p144_simplify_safety_wit_37.
Proof.
  pre_process.
  match goal with H: fraction_values_safe ax bx cn dn |- _ => unfold fraction_values_safe in H end.
  split_pures.
  - dump_pre_spatial; nia.
  - dump_pre_spatial; nia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_38 : p144_simplify_safety_wit_38.
Proof.
  pre_process.
  match goal with H: fraction_values_safe ax bx cn dn |- _ => unfold fraction_values_safe in H end.
  split_pures.
  - dump_pre_spatial; nia.
  - dump_pre_spatial; nia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_39 : p144_simplify_safety_wit_39.
Proof.
  pre_process.
  match goal with H: fraction_parts ln sn cn dn |- _ =>
    unfold fraction_parts in H; destruct H as [Hsn [Hslash [Hdig_num [Hdig_den [Hcndef [Hdndef [Hnumrange [Hdenrange [Hcnpos Hdnpos]]]]]]]]]
  end.
  match goal with H: fraction_values_safe ax bx cn dn |- _ => unfold fraction_values_safe in H end.
  assert (Hi: i = lenn) by lia; subst i.
  assert (Hd_eq: d = dn) by (rewrite H12 in *; congruence).
  subst d.
  split_pures; try (dump_pre_spatial; nia); try nia.
Qed.

Lemma proof_of_p144_simplify_entail_wit_1 : p144_simplify_entail_wit_1.
Proof.
  pre_process.
  match goal with H: fraction_parts lx sx ax bx |- _ => pose proof H as Hfracx end.
  match goal with H: fraction_values_safe ax bx cn dn |- _ => pose proof H as Hsafe end.
  unfold fraction_parts in Hfracx.
  destruct Hfracx as [Hsx [Hslash [Hdig_num [Hdig_den [Haxdef [Hbxdef [Hnumrange [Hdenrange [Haxpos Hbxpos]]]]]]]]].
  unfold fraction_values_safe in Hsafe.
  split_pure_spatial.
  - subst retval; repeat cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia;
      try (rewrite sublist_nil; reflexivity);
      try (unfold parse_digits, parse_digits_z_aux; reflexivity).
Qed.

Lemma proof_of_p144_simplify_entail_wit_2 : p144_simplify_entail_wit_2.
Proof.
  pre_process.
  match goal with H: fraction_parts lx sx ax bx |- _ => pose proof H as Hfracx end.
  match goal with H: fraction_values_safe ax bx cn dn |- _ => pose proof H as Hsafe end.
  unfold fraction_parts in Hfracx;
    destruct Hfracx as [Hsx [Hslash [Hdig_num [Hdig_den [Haxdef [Hbxdef [Hnumrange [Hdenrange [Haxpos Hbxpos]]]]]]]]].
  unfold fraction_values_safe in Hsafe.
  assert (Happ: Znth i (lx ++ 0 :: nil) 0 = Znth i lx 0) by (rewrite app_Znth1; lia).
  rewrite Happ in *.
  assert (Hi_sx: i < sx) by (destruct (Z_lt_ge_dec i sx); [lia| assert (i = sx) by lia; subst; contradiction]).
  assert (Happend: forall l z acc,
    parse_digits_z_aux (l ++ z :: nil) acc = parse_digits_z_aux l acc * 10 + (z - 48)).
  { induction l as [|h t IH]; intros z acc; simpl; unfold digit_value in *; [reflexivity| rewrite (IH z (acc * 10 + (h - 48))); lia]. }
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia;
      try (rewrite (sublist_split 0 (i+1) i lx); try lia;
           rewrite (@sublist_single Z 0); try lia;
           unfold parse_digits in *; rewrite Happend; lia);
      try (specialize (Hnumrange (i+1) ltac:(lia));
           rewrite (sublist_split 0 (i+1) i lx) in Hnumrange; try lia;
           rewrite (@sublist_single Z 0) in Hnumrange; try lia;
           unfold parse_digits in *; rewrite Happend in Hnumrange; lia);
      try (unfold fraction_parts; repeat split; try assumption; try lia);
      try (unfold fraction_values_safe; assumption).
    Show.
Qed.

Lemma proof_of_p144_simplify_entail_wit_3 : p144_simplify_entail_wit_3.
Proof.
  pre_process.
  match goal with H: fraction_parts lx sx ax bx |- _ => pose proof H as Hfracx end.
  match goal with H: fraction_parts ln sn cn dn |- _ => pose proof H as Hfracn end.
  match goal with H: fraction_values_safe ax bx cn dn |- _ => pose proof H as Hsafe end.
  unfold fraction_parts in Hfracx;
    destruct Hfracx as [Hsx [Hslash [Hdig_num [Hdig_den [Haxdef [Hbxdef [Hnumrange [Hdenrange [Haxpos Hbxpos]]]]]]]]].
  assert (Happ: Znth i (lx ++ 0 :: nil) 0 = Znth i lx 0) by (rewrite app_Znth1; lia).
  rewrite Happ in *.
  assert (Hi: i = sx) by (destruct (Z_lt_ge_dec i sx); [specialize (Hdig_num i ltac:(lia)); unfold digit_char in Hdig_num; lia| lia]).
  subst i.
  assert (Ha: a = ax) by congruence.
  subst a.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial; try assumption; try lia;
      try (rewrite sublist_nil; reflexivity);
      try (unfold parse_digits, parse_digits_z_aux; reflexivity).
Qed.

Lemma proof_of_p144_simplify_entail_wit_4 : p144_simplify_entail_wit_4.
Proof.
  pre_process.
  match goal with H: fraction_parts lx sx ax bx |- _ =>
    unfold fraction_parts in H;
    destruct H as [Hsx [Hslash [Hdig_num [Hdig_den [Haxdef [Hbxdef [Hnumrange [Hdenrange [Haxpos Hbxpos]]]]]]]]]
  end.
  assert (Happ: Znth i (lx ++ 0 :: nil) 0 = Znth i lx 0) by (rewrite app_Znth1; lia).
  rewrite Happ in *.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial; try lia.
    + rewrite <- H6. rewrite (sublist_split (sx+1) (i+1) i lx); try lia.
      rewrite (@sublist_single Z 0); try lia. simpl. unfold parse_digits. change (parse_digits_z_aux (sublist (sx+1) i lx) 0) with (parse_digits (sublist (sx+1) i lx)). lia.
    + specialize (Hdenrange (i+1) ltac:(lia)). rewrite <- H6. rewrite (sublist_split (sx+1) (i+1) i lx) in Hdenrange; try lia.
      rewrite (@sublist_single Z 0) in Hdenrange; try lia. simpl in Hdenrange. unfold parse_digits in Hdenrange. change (parse_digits_z_aux (sublist (sx+1) i lx) 0) with (parse_digits (sublist (sx+1) i lx)) in Hdenrange. lia.
Qed.

Lemma proof_of_p144_simplify_entail_wit_5 : p144_simplify_entail_wit_5.
Proof.
  pre_process.
  subst retval.
  assert (Hi: i = lenx) by lia. subst i.
  match goal with H: fraction_parts lx sx ax bx |- _ =>
    unfold fraction_parts in H;
    destruct H as [Hsx [Hslash [Hdig_num [Hdig_den [Haxdef [Hbxdef [Hnumrange [Hdenrange [Haxpos Hbxpos]]]]]]]]]
  end.
  rewrite H10 in H6. rewrite Hbxdef in H6. subst b.
  match goal with H: fraction_parts ln sn cn dn |- _ =>
    unfold fraction_parts in H;
    destruct H as [Hsn [Hslashn [Hdig_numn [Hdig_denn [Hcndef [Hdndef [Hnumrangen [Hdenrangen [Hcnpos Hdnpos]]]]]]]]]
  end.
  match goal with H: fraction_values_safe ax bx cn dn |- _ => unfold fraction_values_safe in H end.
  split_pure_spatial.
  - repeat cancel.
  - split_pures; dump_pre_spatial; try lia;
      try (rewrite sublist_nil; reflexivity);
      try (unfold parse_digits, parse_digits_z_aux; reflexivity).
Qed.

Lemma proof_of_p144_simplify_entail_wit_6 : p144_simplify_entail_wit_6.
Proof. Admitted. 

Lemma proof_of_p144_simplify_entail_wit_7 : p144_simplify_entail_wit_7.
Proof. Admitted. 

Lemma proof_of_p144_simplify_entail_wit_8 : p144_simplify_entail_wit_8.
Proof. Admitted. 

Lemma proof_of_p144_simplify_return_wit_1 : p144_simplify_return_wit_1.
Proof. Admitted. 

Lemma proof_of_p144_simplify_return_wit_2 : p144_simplify_return_wit_2.
Proof. Admitted. 

