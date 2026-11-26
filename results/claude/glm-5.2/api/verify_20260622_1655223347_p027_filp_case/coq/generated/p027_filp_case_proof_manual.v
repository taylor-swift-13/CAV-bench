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
From SimpleC.EE.CAV.verify_20260622_1655223347_p027_filp_case Require Import p027_filp_case_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p027_filp_case.
Require Import string_bridge.
Local Open Scope sac.

(* ===== Helper Lemmas ===== *)

Lemma string_of_list_length: forall l : list Z,
  String.length (string_of_list l) = List.length l.
Proof.
  induction l; simpl; auto.
Qed.

Lemma string_of_list_get: forall (l : list Z) (i : nat),
  (i < List.length l)%nat ->
  String.get i (string_of_list l) = Some (ascii_of (Znth (Z.of_nat i) l 0)).
Proof.
  intros l i Hi. unfold Znth.
  rewrite Nat2Z.id.
  generalize dependent i.
  induction l; intros.
  - simpl in Hi. lia.
  - simpl in Hi. destruct i; simpl.
    + reflexivity.
    + apply IHl. lia.
Qed.

Lemma nat_of_ascii_of: forall z, 0 <= z < 256 ->
  nat_of_ascii (ascii_of z) = Z.to_nat z.
Proof.
  intros. unfold ascii_of.
  apply nat_ascii_embedding.
  change 256%nat with (Z.to_nat 256).
  apply Z2Nat.inj_lt; lia.
Qed.

Lemma IsLow_iff: forall z, 0 <= z <= 127 ->
  (IsLow (ascii_of z) <-> 97 <= z <= 122).
Proof.
  intros. unfold IsLow.
  change (nat_of_ascii "a") with 97%nat.
  change (nat_of_ascii "z") with 122%nat.
  rewrite nat_of_ascii_of by lia.
  split; intros; lia.
Qed.

Lemma IsUp_iff: forall z, 0 <= z <= 127 ->
  (IsUp (ascii_of z) <-> 65 <= z <= 90).
Proof.
  intros. unfold IsUp.
  change (nat_of_ascii "A") with 65%nat.
  change (nat_of_ascii "Z") with 90%nat.
  rewrite nat_of_ascii_of by lia.
  split; intros; lia.
Qed.

Lemma Upper_ascii_of_low: forall z, 97 <= z <= 122 ->
  Upper (ascii_of z) = ascii_of (z - 32).
Proof.
  intros. unfold Upper.
  change (nat_of_ascii "a") with 97%nat.
  change (nat_of_ascii "z") with 122%nat.
  rewrite nat_of_ascii_of by lia.
  assert ((97 <=? Z.to_nat z)%nat = true) by (apply Nat.leb_le; lia).
  assert ((Z.to_nat z <=? 122)%nat = true) by (apply Nat.leb_le; lia).
  rewrite H0, H1. simpl.
  unfold ascii_of.
  f_equal. lia.
Qed.

Lemma Lower_ascii_of_up: forall z, 65 <= z <= 90 ->
  Lower (ascii_of z) = ascii_of (z + 32).
Proof.
  intros. unfold Lower.
  change (nat_of_ascii "A") with 65%nat.
  change (nat_of_ascii "Z") with 90%nat.
  rewrite nat_of_ascii_of by lia.
  assert ((65 <=? Z.to_nat z)%nat = true) by (apply Nat.leb_le; lia).
  assert ((Z.to_nat z <=? 90)%nat = true) by (apply Nat.leb_le; lia).
  rewrite H0, H1. simpl.
  unfold ascii_of.
  f_equal. lia.
Qed.

Lemma flip_char_low: forall z, 97 <= z <= 122 -> flip_char z = z - 32.
Proof.
  intros. unfold flip_char.
  assert (Z.leb 97 z = true) by (apply Z.leb_le; lia).
  assert (Z.leb z 122 = true) by (apply Z.leb_le; lia).
  rewrite H0, H1. reflexivity.
Qed.

Lemma flip_char_up: forall z, 65 <= z <= 90 -> flip_char z = z + 32.
Proof.
  intros. unfold flip_char.
  assert (Z.leb 97 z = false) by (apply Z.leb_gt; lia).
  rewrite H0. simpl.
  assert (Z.leb 65 z = true) by (apply Z.leb_le; lia).
  assert (Z.leb z 90 = true) by (apply Z.leb_le; lia).
  rewrite H1, H2. reflexivity.
Qed.

Lemma flip_char_other: forall z,
  ~ (97 <= z <= 122) -> ~ (65 <= z <= 90) -> flip_char z = z.
Proof.
  intros. unfold flip_char.
  destruct (Z.leb 97 z) eqn:E1; simpl.
  - destruct (Z.leb z 122) eqn:E2; simpl.
    + apply Z.leb_le in E1. apply Z.leb_le in E2. exfalso. apply H. lia.
    + apply Z.leb_le in E1. apply Z.leb_gt in E2.
      destruct (Z.leb 65 z) eqn:E3; simpl.
      * destruct (Z.leb z 90) eqn:E4; simpl.
        -- apply Z.leb_le in E3. apply Z.leb_le in E4. exfalso. apply H0. lia.
        -- reflexivity.
      * reflexivity.
  - destruct (Z.leb 65 z) eqn:E3; simpl.
    + destruct (Z.leb z 90) eqn:E4; simpl.
      * apply Z.leb_le in E3. apply Z.leb_le in E4. exfalso. apply H0. lia.
      * reflexivity.
    + reflexivity.
Qed.

Lemma flip_char_nonzero: forall z,
  0 <= z <= 127 -> z <> 0 -> flip_char z <> 0.
Proof.
  intros z Hr Hnz.
  destruct (Z_le_dec 97 z) as [La|La]; destruct (Z_le_dec z 122) as [Lb|Lb];
    destruct (Z_le_dec 65 z) as [Lc|Lc]; destruct (Z_le_dec z 90) as [Ld|Ld]; try lia.
  - rewrite flip_char_low by lia. lia.
  - rewrite flip_char_other by lia. lia.
  - rewrite flip_char_up by lia. lia.
  - rewrite flip_char_other by lia. lia.
  - rewrite flip_char_other by lia. lia.
Qed.

Lemma signed_last_nbits_8_id: forall z, 0 <= z <= 127 ->
  signed_last_nbits z 8 = z.
Proof.
  intros. unfold signed_last_nbits.
  change (2 ^ 8) with 256.
  change (2 ^ (8 - 1)) with 128.
  rewrite Z.mod_small by lia.
  destruct (Coqlib.zlt z 128); try lia.
Qed.

(* ===== VC Proofs ===== *)

Lemma proof_of_p027_filp_case_entail_wit_1 : p027_filp_case_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  sep_apply CharArray.undef_full_to_undef_seg.
  rewrite (CharArray.full_empty retval 0).
  subst retval_2.
  entailer!.
Qed.

Lemma proof_of_p027_filp_case_entail_wit_2_1 : p027_filp_case_entail_wit_2_1.
Proof.
  pre_process.
  Exists (out0_2 ++ ((Znth i (l ++ 0 :: nil) 0) :: nil)).
  unfold char_range in *.
  assert (Hzl: Znth i (l ++ 0 :: nil) 0 = Znth i l 0) by (apply app_Znth1; lia).
  assert (Hzlrange: 0 <= Znth i l 0 <= 127) by
    (match goal with HCR : forall j : Z, _ -> _ <= Znth _ _ _ <= 127 |- _ => apply HCR; lia end).
  entailer!.
  - intros k2 Hk2.
    destruct (Z_lt_dec k2 i).
    + rewrite app_Znth1 by lia. match goal with HInv : forall _ : Z, _ <= _ < _ -> Znth _ out0_2 _ = flip_char _ |- _ => apply HInv; lia end.
    + assert (k2 = i) by lia. subst k2.
      rewrite app_Znth2 by (match goal with HL : Zlength out0_2 = i |- _ => rewrite HL end; lia).
      match goal with HL : Zlength out0_2 = i |- _ => rewrite HL end. replace (i - i) with 0 by lia.
      cbn [Znth nth Z.to_nat Pos.to_nat]; rewrite Hzl.
      rewrite flip_char_other; try lia; reflexivity.
  - rewrite Zlength_app. rewrite Zlength_cons. simpl. match goal with HL : Zlength out0_2 = i |- _ => rewrite HL end. lia.
Qed.

Lemma proof_of_p027_filp_case_entail_wit_2_2 : p027_filp_case_entail_wit_2_2.
Proof.
  pre_process.
  Exists (out0_2 ++ ((Znth i (l ++ 0 :: nil) 0) :: nil)).
  unfold char_range in *.
  assert (Hzl: Znth i (l ++ 0 :: nil) 0 = Znth i l 0) by (apply app_Znth1; lia).
  assert (Hzlrange: 0 <= Znth i l 0 <= 127) by
    (match goal with HCR : forall j : Z, _ -> _ <= Znth _ _ _ <= 127 |- _ => apply HCR; lia end).
  assert (Hsig: signed_last_nbits (Znth i (l ++ 0 :: nil) 0) 8 = Znth i (l ++ 0 :: nil) 0).
  { rewrite Hzl. apply signed_last_nbits_8_id. lia. }
  rewrite Hsig.
  entailer!.
  - intros k2 Hk2.
    destruct (Z_lt_dec k2 i).
    + rewrite app_Znth1 by lia. match goal with HInv : forall _ : Z, _ <= _ < _ -> Znth _ out0_2 _ = flip_char _ |- _ => apply HInv; lia end.
    + assert (k2 = i) by lia. subst k2.
      rewrite app_Znth2 by (match goal with HL : Zlength out0_2 = i |- _ => rewrite HL end; lia).
      match goal with HL : Zlength out0_2 = i |- _ => rewrite HL end. replace (i - i) with 0 by lia.
      cbn [Znth nth Z.to_nat Pos.to_nat]; rewrite Hzl.
      rewrite flip_char_other; try lia; reflexivity.
  - rewrite Zlength_app. rewrite Zlength_cons. simpl. match goal with HL : Zlength out0_2 = i |- _ => rewrite HL end. lia.
Qed.

Lemma proof_of_p027_filp_case_entail_wit_2_3 : p027_filp_case_entail_wit_2_3.
Proof.
  pre_process.
  Exists (out0_2 ++ ((Znth i (l ++ 0 :: nil) 0) :: nil)).
  unfold char_range in *.
  assert (Hzl: Znth i (l ++ 0 :: nil) 0 = Znth i l 0) by (apply app_Znth1; lia).
  assert (Hzlrange: 0 <= Znth i l 0 <= 127) by
    (match goal with HCR : forall j : Z, _ -> _ <= Znth _ _ _ <= 127 |- _ => apply HCR; lia end).
  assert (Hsig: signed_last_nbits (Znth i (l ++ 0 :: nil) 0) 8 = Znth i (l ++ 0 :: nil) 0).
  { rewrite Hzl. apply signed_last_nbits_8_id. lia. }
  rewrite Hsig.
  entailer!.
  - intros k2 Hk2.
    destruct (Z_lt_dec k2 i).
    + rewrite app_Znth1 by lia. match goal with HInv : forall _ : Z, _ <= _ < _ -> Znth _ out0_2 _ = flip_char _ |- _ => apply HInv; lia end.
    + assert (k2 = i) by lia. subst k2.
      rewrite app_Znth2 by (match goal with HL : Zlength out0_2 = i |- _ => rewrite HL end; lia).
      match goal with HL : Zlength out0_2 = i |- _ => rewrite HL end. replace (i - i) with 0 by lia.
      cbn [Znth nth Z.to_nat Pos.to_nat]; rewrite Hzl.
      rewrite flip_char_other; try lia; reflexivity.
  - rewrite Zlength_app. rewrite Zlength_cons. simpl. match goal with HL : Zlength out0_2 = i |- _ => rewrite HL end. lia.
Qed.

Lemma proof_of_p027_filp_case_entail_wit_2_4 : p027_filp_case_entail_wit_2_4.
Proof.
  pre_process.
  Exists (out0_2 ++ ((Znth i (l ++ 0 :: nil) 0 + 32) :: nil)).
  unfold char_range in *.
  assert (Hzl: Znth i (l ++ 0 :: nil) 0 = Znth i l 0) by (apply app_Znth1; lia).
  assert (Hzlrange: 0 <= Znth i l 0 <= 127) by
    (match goal with HCR : forall j : Z, _ -> _ <= Znth _ _ _ <= 127 |- _ => apply HCR; lia end).
  entailer!.
  - intros k2 Hk2.
    destruct (Z_lt_dec k2 i).
    + rewrite app_Znth1 by lia. match goal with HInv : forall _ : Z, _ <= _ < _ -> Znth _ out0_2 _ = flip_char _ |- _ => apply HInv; lia end.
    + assert (k2 = i) by lia. subst k2.
      rewrite app_Znth2 by (match goal with HL : Zlength out0_2 = i |- _ => rewrite HL end; lia).
      match goal with HL : Zlength out0_2 = i |- _ => rewrite HL end. replace (i - i) with 0 by lia.
      cbn [Znth nth Z.to_nat Pos.to_nat]; rewrite Hzl.
      rewrite flip_char_up; try lia; reflexivity.
  - rewrite Zlength_app. rewrite Zlength_cons. simpl. match goal with HL : Zlength out0_2 = i |- _ => rewrite HL end. lia.
Qed.

Lemma proof_of_p027_filp_case_entail_wit_2_5 : p027_filp_case_entail_wit_2_5.
Proof.
  pre_process.
  Exists (out0_2 ++ ((Znth i (l ++ 0 :: nil) 0 - 32) :: nil)).
  unfold char_range in *.
  assert (Hzl: Znth i (l ++ 0 :: nil) 0 = Znth i l 0) by (apply app_Znth1; lia).
  assert (Hzlrange: 0 <= Znth i l 0 <= 127) by
    (match goal with HCR : forall j : Z, _ -> _ <= Znth _ _ _ <= 127 |- _ => apply HCR; lia end).
  entailer!.
  - intros k2 Hk2.
    destruct (Z_lt_dec k2 i).
    + rewrite app_Znth1 by lia. match goal with HInv : forall _ : Z, _ <= _ < _ -> Znth _ out0_2 _ = flip_char _ |- _ => apply HInv; lia end.
    + assert (k2 = i) by lia. subst k2.
      rewrite app_Znth2 by (match goal with HL : Zlength out0_2 = i |- _ => rewrite HL end; lia).
      match goal with HL : Zlength out0_2 = i |- _ => rewrite HL end. replace (i - i) with 0 by lia.
      cbn [Znth nth Z.to_nat Pos.to_nat]; rewrite Hzl.
      rewrite flip_char_low; try lia; reflexivity.
  - rewrite Zlength_app. rewrite Zlength_cons. simpl. match goal with HL : Zlength out0_2 = i |- _ => rewrite HL end. lia.
Qed.

(* ----- return_wit_1 ----- *)

Lemma problem_27_spec_holds: forall l out0,
  Zlength l = Zlength out0 ->
  char_range l ->
  (forall k, 0 <= k < Zlength l -> Znth k out0 0 = flip_char (Znth k l 0)) ->
  problem_27_spec l out0.
Proof.
  intros l out0 Hlen Hcr Hflip.
  unfold problem_27_spec.
  split.
  - rewrite !string_of_list_length.
    rewrite !Zlength_correct in Hlen.
    apply Nat2Z.inj. lia.
  - intros i c Hi Hget.
    rewrite string_of_list_length in Hi.
    pose proof Hi as Hi_l.
    apply string_of_list_get in Hi_l.
    rewrite Hi_l in Hget. inversion Hget. subst c. clear Hget Hi_l.
    set (zl := Znth (Z.of_nat i) l 0) in *.
    assert (Hzlrange: 0 <= zl <= 127).
    { unfold zl. unfold char_range in Hcr. apply Hcr.
      rewrite Zlength_correct. lia. }
    assert (Hout_len: (i < List.length out0)%nat).
    { rewrite !Zlength_correct in Hlen.
      assert (List.length l = List.length out0) by lia. lia. }
    assert (Hflip_i: Znth (Z.of_nat i) out0 0 = flip_char zl).
    { unfold zl. apply Hflip.
      rewrite Zlength_correct. lia. }
    repeat split.
    + intros HIsLow.
      rewrite string_of_list_get by auto.
      rewrite Hflip_i.
      apply IsLow_iff in HIsLow; auto.
      rewrite flip_char_low by lia.
      f_equal.
      symmetry. apply Upper_ascii_of_low. lia.
    + intros HIsUp.
      rewrite string_of_list_get by auto.
      rewrite Hflip_i.
      apply IsUp_iff in HIsUp; auto.
      rewrite flip_char_up by lia.
      f_equal.
      symmetry. apply Lower_ascii_of_up. lia.
    + intros [HnIsLow HnIsUp].
      rewrite string_of_list_get by auto.
      rewrite Hflip_i.
      rewrite IsLow_iff in HnIsLow by auto.
      rewrite IsUp_iff in HnIsUp by auto.
      rewrite flip_char_other; auto.
Qed.

Lemma proof_of_p027_filp_case_return_wit_1 : p027_filp_case_return_wit_1.
Proof.
  pre_process.
  Exists out0.
  assert (Hi_eq: i = len) by lia.
  replace i with len in * by lia.
  clear Hi_eq.
  rewrite (CharArray.undef_seg_empty out (len + 1)).
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.full out (len + 1) (out0 ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. intros k Hk. apply H8. lia.
    + dump_pre_spatial. intros k Hk.
      rewrite H10 by lia.
      apply flip_char_nonzero.
      * unfold char_range in H6. apply H6. lia.
      * apply H8. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. apply problem_27_spec_holds; auto.
      * lia.
      * intros. apply H10. lia.
Qed.
