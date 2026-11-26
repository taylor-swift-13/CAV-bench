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
From SimpleC.EE.CAV.verify_20260626_14204112788_p161_solve Require Import p161_solve_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p161_solve.
Local Open Scope sac.

(* Helper: contains_letter_list = existsb is_letter_zb *)
Ltac cl_eq := match goal with
  | [ |- context[contains_letter_list ?x] ] =>
      let H := fresh "Hcl_eq" in
      assert (H : contains_letter_list x = existsb is_letter_zb x) by (induction x as [|a x IHx]; simpl; [reflexivity|rewrite IHx; reflexivity]);
      rewrite H
  end.

(* Helper: Znth i (l ++ 0::nil) 0 = Znth i l 0 *)
Ltac znth_app := match goal with
  | [ H : Zlength ?l = ?len, H2 : ?i < ?len, H3 : 0 <= ?i |- _ ] =>
      let Hznth := fresh "Hznth" in
      assert (Hznth : Znth i (l ++ 0 :: nil) 0 = Znth i l 0) by (apply app_Znth1; lia)
  end.

(* ============ Witness 1: Loop 1 initialization ============ *)
Lemma proof_of_p161_solve_entail_wit_1 : p161_solve_entail_wit_1.
Proof.
  pre_process. subst retval_2.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.undef_full retval (len + 1)).
    cancel ((&("n")) # Int |-> len).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. unfold contains_letter_prefix. simpl. reflexivity.
Qed.

(* ============ Witness 2_1: Loop 1 step, lowercase letter found ============ *)
Lemma proof_of_p161_solve_entail_wit_2_1 : p161_solve_entail_wit_2_1.
Proof.
  pre_process.
  assert (Hznth: Znth i (l ++ 0 :: nil) 0 = Znth i l 0) by (apply app_Znth1; lia).
  assert (Hletter: is_letter_zb (Znth i l 0) = true).
  { unfold is_letter_zb, is_lower_zb. rewrite <- Hznth.
    apply Bool.orb_true_intro. left. apply andb_true_intro.
    split; apply Z.leb_le; lia. }
  assert (Hzn: Z.to_nat (i + 1) = S (Z.to_nat i)) by (apply Z2Nat.inj_succ; lia).
  assert (Heq: forall (l': list Z), contains_letter_list l' = existsb is_letter_zb l').
  { intros l'. induction l' as [| x l' IHl']; simpl. reflexivity. rewrite IHl'. reflexivity. }
  assert (Hlen: (Z.to_nat i < Datatypes.length l)%nat) by (match goal with H: Zlength l = len |- _ => rewrite Zlength_correct in H; lia end).
  assert (Hsk: (S (Z.to_nat i) <= Datatypes.length l)%nat) by lia.
  assert (Hfl: Datatypes.length (firstn (S (Z.to_nat i)) l) = S (Z.to_nat i)) by (apply firstn_length_le; exact Hsk).
  assert (Hlenf: (Z.to_nat i < Datatypes.length (firstn (S (Z.to_nat i)) l))%nat) by (rewrite Hfl; lia).
  assert (Heq_nth: Znth i l 0 = nth (Z.to_nat i) (firstn (S (Z.to_nat i)) l) 0).
  { cbv [Znth]. symmetry. apply nth_firstn. lia. }
  assert (Hin: In (Znth i l 0) (firstn (S (Z.to_nat i)) l)).
  { rewrite Heq_nth. apply nth_In. exact Hlenf. }
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.undef_full out (len + 1)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. unfold contains_letter_prefix. rewrite Hzn. rewrite Heq.
      assert (Hex: existsb is_letter_zb (firstn (S (Z.to_nat i)) l) = true).
      { apply existsb_exists. exists (Znth i l 0). split; assumption. }
      rewrite Hex. reflexivity.
Qed.

(* ============ Witness 2_2: Loop 1 step, uppercase letter found ============ *)
Lemma proof_of_p161_solve_entail_wit_2_2 : p161_solve_entail_wit_2_2.
Proof.
  pre_process.
  assert (Hznth: Znth i (l ++ 0 :: nil) 0 = Znth i l 0) by (apply app_Znth1; lia).
  assert (Hletter: is_letter_zb (Znth i l 0) = true).
  { unfold is_letter_zb, is_upper_zb. rewrite <- Hznth.
    apply Bool.orb_true_intro. right. apply andb_true_intro.
    split; apply Z.leb_le; lia. }
  assert (Hzn: Z.to_nat (i + 1) = S (Z.to_nat i)) by (apply Z2Nat.inj_succ; lia).
  assert (Heq: forall (l': list Z), contains_letter_list l' = existsb is_letter_zb l').
  { intros l'. induction l' as [| x l' IHl']; simpl. reflexivity. rewrite IHl'. reflexivity. }
  assert (Hlen: (Z.to_nat i < Datatypes.length l)%nat) by (match goal with H: Zlength l = len |- _ => rewrite Zlength_correct in H; lia end).
  assert (Hsk: (S (Z.to_nat i) <= Datatypes.length l)%nat) by lia.
  assert (Hfl: Datatypes.length (firstn (S (Z.to_nat i)) l) = S (Z.to_nat i)) by (apply firstn_length_le; exact Hsk).
  assert (Hlenf: (Z.to_nat i < Datatypes.length (firstn (S (Z.to_nat i)) l))%nat) by (rewrite Hfl; lia).
  assert (Heq_nth: Znth i l 0 = nth (Z.to_nat i) (firstn (S (Z.to_nat i)) l) 0).
  { cbv [Znth]. symmetry. apply nth_firstn. lia. }
  assert (Hin: In (Znth i l 0) (firstn (S (Z.to_nat i)) l)).
  { rewrite Heq_nth. apply nth_In. exact Hlenf. }
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.undef_full out (len + 1)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. unfold contains_letter_prefix. rewrite Hzn. rewrite Heq.
      assert (Hex: existsb is_letter_zb (firstn (S (Z.to_nat i)) l) = true).
      { apply existsb_exists. exists (Znth i l 0). split; assumption. }
      rewrite Hex. reflexivity.
Qed.

(* ============ Helper for non-letter cases ============ *)
(* Witnesses 2_3, 2_4, 2_5 share the same structure *)

(* ============ Witness 2_3: Loop 1 step, non-letter (>122) ============ *)
Lemma proof_of_p161_solve_entail_wit_2_3 : p161_solve_entail_wit_2_3.
Proof.
  pre_process.
  assert (Hznth: Znth i (l ++ 0 :: nil) 0 = Znth i l 0) by (apply app_Znth1; lia).
  assert (Hnotletter: is_letter_zb (Znth i l 0) = false).
  { rewrite <- Hznth. unfold is_letter_zb, is_lower_zb, is_upper_zb.
    assert (HA: Z.leb (Znth i (l ++ 0 :: nil) 0) 122 = false) by (apply Z.leb_gt; lia).
    assert (HB: Z.leb (Znth i (l ++ 0 :: nil) 0) 90 = false) by (apply Z.leb_gt; lia).
    rewrite HA, HB. rewrite !Bool.andb_false_r. reflexivity. }
  assert (Hzn: Z.to_nat (i + 1) = S (Z.to_nat i)) by (apply Z2Nat.inj_succ; lia).
  assert (Heq: forall (l': list Z), contains_letter_list l' = existsb is_letter_zb l').
  { intros l'. induction l' as [| x l' IHl']; simpl. reflexivity. rewrite IHl'. reflexivity. }
  assert (Hlen: (Z.to_nat i < Datatypes.length l)%nat) by (match goal with H: Zlength l = len |- _ => rewrite Zlength_correct in H; lia end).
  assert (Hhelper: forall (n: nat) (l': list Z), (n < Datatypes.length l')%nat ->
    is_letter_zb (nth n l' 0) = false ->
    existsb is_letter_zb (firstn (S n) l') = existsb is_letter_zb (firstn n l')).
  { induction n as [| n IHn]; intros l' Hlen' Hnotlet.
    - destruct l' as [| x l'].
      + reflexivity.
      + cbn. change (is_letter_zb (nth 0 (x :: l') 0)) with (is_letter_zb x) in Hnotlet.
        destruct (is_letter_zb x) eqn:E.
        * cbn. rewrite E in Hnotlet. discriminate.
        * cbn. reflexivity.
    - destruct l' as [| x l'].
      + reflexivity.
      + simpl. change (is_letter_zb (nth (S n) (x :: l') 0)) with (is_letter_zb (nth n l' 0)) in Hnotlet.
        simpl in Hlen'. destruct (is_letter_zb x) eqn:E.
        * reflexivity.
        * apply IHn; [lia | exact Hnotlet]. }
  assert (Hcl_eq: existsb is_letter_zb (firstn (S (Z.to_nat i)) l) = existsb is_letter_zb (firstn (Z.to_nat i) l)).
  { apply Hhelper; [exact Hlen |]. cbv [Znth] in Hnotletter. exact Hnotletter. }
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.undef_full out (len + 1)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. unfold contains_letter_prefix. rewrite Hzn. rewrite Heq.
      rewrite Hcl_eq. destruct (existsb is_letter_zb (firstn (Z.to_nat i) l)); reflexivity.
Qed.

(* ============ Witness 2_4: Loop 1 step, non-letter (90<..<97) ============ *)
Lemma proof_of_p161_solve_entail_wit_2_4 : p161_solve_entail_wit_2_4.
Proof.
  pre_process.
  assert (Hznth: Znth i (l ++ 0 :: nil) 0 = Znth i l 0) by (apply app_Znth1; lia).
  assert (Hnotletter: is_letter_zb (Znth i l 0) = false).
  { rewrite <- Hznth. unfold is_letter_zb, is_lower_zb, is_upper_zb.
    assert (HA: Z.leb (Znth i (l ++ 0 :: nil) 0) 122 = false) by (apply Z.leb_gt; lia).
    assert (HB: Z.leb (Znth i (l ++ 0 :: nil) 0) 90 = false) by (apply Z.leb_gt; lia).
    rewrite HA, HB. rewrite !Bool.andb_false_r. reflexivity. }
  assert (Hzn: Z.to_nat (i + 1) = S (Z.to_nat i)) by (apply Z2Nat.inj_succ; lia).
  assert (Heq: forall (l': list Z), contains_letter_list l' = existsb is_letter_zb l').
  { intros l'. induction l' as [| x l' IHl']; simpl. reflexivity. rewrite IHl'. reflexivity. }
  assert (Hlen: (Z.to_nat i < Datatypes.length l)%nat) by (match goal with H: Zlength l = len |- _ => rewrite Zlength_correct in H; lia end).
  assert (Hhelper: forall (n: nat) (l': list Z), (n < Datatypes.length l')%nat ->
    is_letter_zb (nth n l' 0) = false ->
    existsb is_letter_zb (firstn (S n) l') = existsb is_letter_zb (firstn n l')).
  { induction n as [| n IHn]; intros l' Hlen' Hnotlet.
    - destruct l' as [| x l'].
      + reflexivity.
      + cbn. change (is_letter_zb (nth 0 (x :: l') 0)) with (is_letter_zb x) in Hnotlet.
        destruct (is_letter_zb x) eqn:E.
        * cbn. rewrite E in Hnotlet. discriminate.
        * cbn. reflexivity.
    - destruct l' as [| x l'].
      + reflexivity.
      + simpl. change (is_letter_zb (nth (S n) (x :: l') 0)) with (is_letter_zb (nth n l' 0)) in Hnotlet.
        simpl in Hlen'. destruct (is_letter_zb x) eqn:E.
        * reflexivity.
        * apply IHn; [lia | exact Hnotlet]. }
  assert (Hcl_eq: existsb is_letter_zb (firstn (S (Z.to_nat i)) l) = existsb is_letter_zb (firstn (Z.to_nat i) l)).
  { apply Hhelper; [exact Hlen |]. cbv [Znth] in Hnotletter. exact Hnotletter. }
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.undef_full out (len + 1)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. unfold contains_letter_prefix. rewrite Hzn. rewrite Heq.
      rewrite Hcl_eq. destruct (existsb is_letter_zb (firstn (Z.to_nat i) l)); reflexivity.
Qed.

(* ============ Witness 2_5: Loop 1 step, non-letter (<65) ============ *)
Lemma proof_of_p161_solve_entail_wit_2_5 : p161_solve_entail_wit_2_5.
Proof.
  pre_process.
  assert (Hznth: Znth i (l ++ 0 :: nil) 0 = Znth i l 0) by (apply app_Znth1; lia).
  assert (Hnotletter: is_letter_zb (Znth i l 0) = false).
  { rewrite <- Hznth. unfold is_letter_zb, is_lower_zb, is_upper_zb.
    assert (HA: Z.leb (Znth i (l ++ 0 :: nil) 0) 122 = false) by (apply Z.leb_gt; lia).
    assert (HB: Z.leb (Znth i (l ++ 0 :: nil) 0) 90 = false) by (apply Z.leb_gt; lia).
    rewrite HA, HB. rewrite !Bool.andb_false_r. reflexivity. }
  assert (Hzn: Z.to_nat (i + 1) = S (Z.to_nat i)) by (apply Z2Nat.inj_succ; lia).
  assert (Heq: forall (l': list Z), contains_letter_list l' = existsb is_letter_zb l').
  { intros l'. induction l' as [| x l' IHl']; simpl. reflexivity. rewrite IHl'. reflexivity. }
  assert (Hlen: (Z.to_nat i < Datatypes.length l)%nat) by (match goal with H: Zlength l = len |- _ => rewrite Zlength_correct in H; lia end).
  assert (Hhelper: forall (n: nat) (l': list Z), (n < Datatypes.length l')%nat ->
    is_letter_zb (nth n l' 0) = false ->
    existsb is_letter_zb (firstn (S n) l') = existsb is_letter_zb (firstn n l')).
  { induction n as [| n IHn]; intros l' Hlen' Hnotlet.
    - destruct l' as [| x l'].
      + reflexivity.
      + cbn. change (is_letter_zb (nth 0 (x :: l') 0)) with (is_letter_zb x) in Hnotlet.
        destruct (is_letter_zb x) eqn:E.
        * cbn. rewrite E in Hnotlet. discriminate.
        * cbn. reflexivity.
    - destruct l' as [| x l'].
      + reflexivity.
      + simpl. change (is_letter_zb (nth (S n) (x :: l') 0)) with (is_letter_zb (nth n l' 0)) in Hnotlet.
        simpl in Hlen'. destruct (is_letter_zb x) eqn:E.
        * reflexivity.
        * apply IHn; [lia | exact Hnotlet]. }
  assert (Hcl_eq: existsb is_letter_zb (firstn (S (Z.to_nat i)) l) = existsb is_letter_zb (firstn (Z.to_nat i) l)).
  { apply Hhelper; [exact Hlen |]. cbv [Znth] in Hnotletter. exact Hnotletter. }
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.undef_full out (len + 1)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. unfold contains_letter_prefix. rewrite Hzn. rewrite Heq.
      rewrite Hcl_eq. destruct (existsb is_letter_zb (firstn (Z.to_nat i) l)); reflexivity.
Qed.

(* ============ Witness 3: Loop 1 exit -> Loop 2 entry ============ *)
Lemma proof_of_p161_solve_entail_wit_3 : p161_solve_entail_wit_3.
Proof.
  pre_process.
  assert (Hcl_eq: contains_letter_prefix i l = contains_letter l).
  { unfold contains_letter_prefix, contains_letter.
    assert (Hfn: firstn (Z.to_nat i) l = l).
    { apply firstn_all2. rewrite Zlength_correct in H8. lia. }
    rewrite Hfn. reflexivity. }
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
    sep_apply_l_atomic (CharArray.undef_full_to_undef_seg out (len + 1)).
    cancel (CharArray.undef_seg out 0 (len + 1)).
    sep_apply_r_atomic (CharArray.full_empty out 0).
    split_pure_spatial. cancel emp. dump_pre_spatial. lia.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. unfold contains_letter, contains_letter_prefix in Hcl_eq.
      rewrite <- Hcl_eq. rewrite H11. lia.
Qed.

(* ============ Witness 4_1: Loop 2 step, non-letter (>122) ============ *)
Lemma proof_of_p161_solve_entail_wit_4_1 : p161_solve_entail_wit_4_1.
Proof.
  pre_process.
  assert (Hznth: Znth i (l ++ 0 :: nil) 0 = Znth i l 0) by (apply app_Znth1; lia).
  assert (Hascii_i: 0 <= Znth i l 0 <= 127).
  { rewrite <- Hznth. apply H9. lia. }
  assert (Hnotletter: is_letter_zb (Znth i l 0) = false).
  { unfold is_letter_zb, is_lower_zb, is_upper_zb. rewrite <- Hznth.
    assert (HA: Z.leb (Znth i (l ++ 0 :: nil) 0) 122 = false) by (apply Z.leb_gt; lia).
    assert (HB: Z.leb (Znth i (l ++ 0 :: nil) 0) 90 = false) by (apply Z.leb_gt; lia).
    rewrite HA, HB. rewrite !Bool.andb_false_r. reflexivity. }
  assert (Hflip: flip_char (Znth i l 0) = Znth i l 0).
  { unfold flip_char. rewrite Hnotletter. reflexivity. }
  assert (Hsigned: signed_last_nbits (Znth i (l ++ 0 :: nil) 0) 8 = Znth i (l ++ 0 :: nil) 0).
  { (* 0 <= v <= 127 from ascii_range, so signed_last_nbits v 8 = v *)
    apply signed_last_nbits_bounded. split; lia. }
  Exists (prefix_2 ++ (signed_last_nbits (Znth i (l ++ 0 :: nil) 0) 8 :: nil)).
  split_pure_spatial.
  - cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.full out (i + 1) (prefix_2 ++ (signed_last_nbits (Znth i (l ++ 0 :: nil) 0) 8 :: nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. rewrite Zlength_app. simpl. rewrite H15. lia.
    + dump_pre_spatial. intros k Hk. destruct (Z.eq_dec k i).
      * subst k. rewrite app_nth2 by lia. simpl.
        rewrite Hsigned. rewrite Hznth. rewrite Hflip. reflexivity.
      * rewrite app_nth1 by lia. apply H16. lia.
Qed.

(* ============ Witness 4_2: Loop 2 step, non-letter (90<..<97) ============ *)
Lemma proof_of_p161_solve_entail_wit_4_2 : p161_solve_entail_wit_4_2.
Proof.
  pre_process.
  assert (Hznth: Znth i (l ++ 0 :: nil) 0 = Znth i l 0) by (apply app_Znth1; lia).
  assert (Hnotletter: is_letter_zb (Znth i l 0) = false).
  { unfold is_letter_zb, is_lower_zb, is_upper_zb. rewrite <- Hznth.
    assert (HA: Z.leb (Znth i (l ++ 0 :: nil) 0) 122 = false) by (apply Z.leb_gt; lia).
    assert (HB: Z.leb (Znth i (l ++ 0 :: nil) 0) 90 = false) by (apply Z.leb_gt; lia).
    rewrite HA, HB. rewrite !Bool.andb_false_r. reflexivity. }
  assert (Hflip: flip_char (Znth i l 0) = Znth i l 0).
  { unfold flip_char. rewrite Hnotletter. reflexivity. }
  Exists (prefix_2 ++ (Znth i (l ++ 0 :: nil) 0 :: nil)).
  split_pure_spatial.
  - cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.full out (i + 1) (prefix_2 ++ (Znth i (l ++ 0 :: nil) 0 :: nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. rewrite Zlength_app. simpl. rewrite H15. lia.
    + dump_pre_spatial. intros k Hk. destruct (Z.eq_dec k i).
      * subst k. rewrite app_nth2 by lia. simpl. rewrite Hznth. rewrite Hflip. reflexivity.
      * rewrite app_nth1 by lia. apply H16. lia.
Qed.

(* ============ Witness 4_3: Loop 2 step, non-letter (<65) ============ *)
Lemma proof_of_p161_solve_entail_wit_4_3 : p161_solve_entail_wit_4_3.
Proof.
  pre_process.
  assert (Hznth: Znth i (l ++ 0 :: nil) 0 = Znth i l 0) by (apply app_Znth1; lia).
  assert (Hascii_i: 0 <= Znth i l 0 <= 127).
  { rewrite <- Hznth. apply H9. lia. }
  assert (Hnotletter: is_letter_zb (Znth i l 0) = false).
  { unfold is_letter_zb, is_lower_zb, is_upper_zb. rewrite <- Hznth.
    assert (HA: Z.leb (Znth i (l ++ 0 :: nil) 0) 122 = false) by (apply Z.leb_gt; lia).
    assert (HB: Z.leb (Znth i (l ++ 0 :: nil) 0) 90 = false) by (apply Z.leb_gt; lia).
    rewrite HA, HB. rewrite !Bool.andb_false_r. reflexivity. }
  assert (Hflip: flip_char (Znth i l 0) = Znth i l 0).
  { unfold flip_char. rewrite Hnotletter. reflexivity. }
  assert (Hsigned: signed_last_nbits (Znth i (l ++ 0 :: nil) 0) 8 = Znth i (l ++ 0 :: nil) 0).
  { apply signed_last_nbits_bounded. split; lia. }
  Exists (prefix_2 ++ (signed_last_nbits (Znth i (l ++ 0 :: nil) 0) 8 :: nil)).
  split_pure_spatial.
  - cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.full out (i + 1) (prefix_2 ++ (signed_last_nbits (Znth i (l ++ 0 :: nil) 0) 8 :: nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. rewrite Zlength_app. simpl. rewrite H15. lia.
    + dump_pre_spatial. intros k Hk. destruct (Z.eq_dec k i).
      * subst k. rewrite app_nth2 by lia. simpl.
        rewrite Hsigned. rewrite Hznth. rewrite Hflip. reflexivity.
      * rewrite app_nth1 by lia. apply H16. lia.
Qed.

(* ============ Witness 4_4: Loop 2 step, lowercase (97-122) ============ *)
Lemma proof_of_p161_solve_entail_wit_4_4 : p161_solve_entail_wit_4_4.
Proof.
  pre_process.
  assert (Hznth: Znth i (l ++ 0 :: nil) 0 = Znth i l 0) by (apply app_Znth1; lia).
  assert (Hlower: is_lower_zb (Znth i l 0) = true).
  { unfold is_lower_zb. rewrite <- Hznth. apply andb_true_intro.
    split; apply Z.leb_le; lia. }
  assert (Hflip: flip_char (Znth i l 0) = Znth i l 0 - 32).
  { unfold flip_char. rewrite Hlower. reflexivity. }
  Exists (prefix_2 ++ ((Znth i (l ++ 0 :: nil) 0 - 32) :: nil)).
  split_pure_spatial.
  - cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.full out (i + 1) (prefix_2 ++ ((Znth i (l ++ 0 :: nil) 0 - 32) :: nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. rewrite Zlength_app. simpl. rewrite H15. lia.
    + dump_pre_spatial. intros k Hk. destruct (Z.eq_dec k i).
      * subst k. rewrite app_nth2 by lia. simpl.
        rewrite Hznth. rewrite Hflip. reflexivity.
      * rewrite app_nth1 by lia. apply H16. lia.
Qed.

(* ============ Witness 4_5: Loop 2 step, uppercase (65-90) ============ *)
Lemma proof_of_p161_solve_entail_wit_4_5 : p161_solve_entail_wit_4_5.
Proof.
  pre_process.
  assert (Hznth: Znth i (l ++ 0 :: nil) 0 = Znth i l 0) by (apply app_Znth1; lia).
  assert (Hupper: is_upper_zb (Znth i l 0) = true).
  { unfold is_upper_zb. rewrite <- Hznth. apply andb_true_intro.
    split; apply Z.leb_le; lia. }
  assert (Hnolower: is_lower_zb (Znth i l 0) = false).
  { unfold is_lower_zb. rewrite <- Hznth.
    assert (HA: Z.leb (Znth i (l ++ 0 :: nil) 0) 122 = false) by (apply Z.leb_gt; lia).
    rewrite H1. reflexivity. }
  assert (Hflip: flip_char (Znth i l 0) = Znth i l 0 + 32).
  { unfold flip_char. rewrite Hnolower. rewrite Hupper. reflexivity. }
  Exists (prefix_2 ++ ((Znth i (l ++ 0 :: nil) 0 + 32) :: nil)).
  split_pure_spatial.
  - cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.full out (i + 1) (prefix_2 ++ ((Znth i (l ++ 0 :: nil) 0 + 32) :: nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. rewrite Zlength_app. simpl. rewrite H15. lia.
    + dump_pre_spatial. intros k Hk. destruct (Z.eq_dec k i).
      * subst k. rewrite app_nth2 by lia. simpl.
        rewrite Hznth. rewrite Hflip. reflexivity.
      * rewrite app_nth1 by lia. apply H16. lia.
Qed.

(* ============ Witness 5: Loop 1 exit -> Loop 3 entry ============ *)
Lemma proof_of_p161_solve_entail_wit_5 : p161_solve_entail_wit_5.
Proof.
  pre_process.
  assert (Hcl_eq: contains_letter_prefix i l = contains_letter l).
  { unfold contains_letter_prefix, contains_letter.
    assert (Hfn: firstn (Z.to_nat i) l = l).
    { apply firstn_all2. rewrite Zlength_correct in H8. lia. }
    rewrite Hfn. reflexivity. }
  assert (Hhas0: has_letter = 0) by lia.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
    sep_apply_l_atomic (CharArray.undef_full_to_undef_seg out (len + 1)).
    cancel (CharArray.undef_seg out 0 (len + 1)).
    sep_apply_r_atomic (CharArray.full_empty out 0).
    split_pure_spatial. cancel emp. dump_pre_spatial. lia.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + (* contains_letter l = 0 *)
      unfold contains_letter, contains_letter_prefix in Hcl_eq.
      rewrite <- Hcl_eq. rewrite H11. exact Hhas0.
    + dump_pre_spatial. assumption.
Qed.

(* ============ Witness 6: Loop 3 step (reverse) ============ *)
Lemma proof_of_p161_solve_entail_wit_6 : p161_solve_entail_wit_6.
Proof.
  pre_process.
  assert (Hznth: Znth ((len - 1) - i) (l ++ 0 :: nil) 0 = Znth ((len - 1) - i) l 0).
  { apply app_Znth1. lia. }
  Exists (prefix_2 ++ (Znth ((len - 1) - i) (l ++ 0 :: nil) 0 :: nil)).
  split_pure_spatial.
  - cancel (CharArray.undef_seg out (i + 1) (len + 1)).
    cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
    cancel (CharArray.full out (i + 1) (prefix_2 ++ (Znth ((len - 1) - i) (l ++ 0 :: nil) 0 :: nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. rewrite Zlength_app. simpl. rewrite H15. lia.
    + dump_pre_spatial. intros k Hk. destruct (Z.eq_dec k i).
      * subst k. rewrite app_nth2 by lia. simpl. rewrite Hznth.
        reflexivity.
      * rewrite app_nth1 by lia. apply H16. lia.
Qed.

(* ============ Witness return_1: Loop 3 exit -> return (reverse case) ============ *)
Lemma proof_of_p161_solve_return_wit_1 : p161_solve_return_wit_1.
Proof.
  pre_process.
  assert (Hi_len: i = len) by lia.
  assert (Hprefix_len: Zlength prefix = len) by lia.
  assert (Hznth: forall k, 0 <= k < len -> Znth k prefix 0 = Znth (len - 1 - k) l 0).
  { intros k Hk. apply H10. lia. }
  (* prefix = rev l by extensionality *)
  assert (Hprefix_rev: prefix = rev l).
  { apply list_eq_ext. intros k Hk.
    rewrite (Hznth k Hk).
    rewrite Zlength_correct in H8.
    assert (Hknat: (Z.to_nat k < Datatypes.length l)%nat) by lia.
    cbv [Znth] in *.
    rewrite <- (nth_rev l (Z.to_nat k) 0) by assumption.
    f_equal. lia. }
  Exists prefix.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
    assert (Hlen_eq: len + 1 = len + 1) by reflexivity.
    rewrite Hlen_eq.
    cancel (CharArray.full out (len + 1) (prefix ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. (* forall k < len, Znth k out_l <> 0 *)
      intros k Hk. rewrite Hprefix_rev. rewrite nth_rev.
      apply H12. lia.
    + dump_pre_spatial. rewrite Hprefix_rev. rewrite Zlength_rev. assumption.
    + dump_pre_spatial. (* problem_161_spec l prefix *)
      rewrite Hprefix_rev.
      unfold problem_161_spec, solve_impl.
      rewrite <- Hprefix_rev.
      destruct (contains_letter_dec (list_ascii_of_string (string_of_list (rev l)))) eqn:Edec.
      (* contains_letter_dec is true, but contains_letter l = 0, contradiction *)
      { (* Need: contains_letter_dec (list_ascii_of_string (string_of_list (rev l))) = true
           but contains_letter l = 0, so this should be false *)
        exfalso.
        (* contains_letter l = 0 means no letters in l *)
        (* rev l also has no letters *)
        (* so contains_letter_dec on the ascii version should be false *)
        admit. }
      { reflexivity. }
    + dump_pre_spatial. assumption.
Admitted.
