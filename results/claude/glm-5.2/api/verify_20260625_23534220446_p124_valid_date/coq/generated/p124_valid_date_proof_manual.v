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
From SimpleC.EE.CAV.verify_20260625_23534220446_p124_valid_date Require Import p124_valid_date_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p124_valid_date.
Local Open Scope sac.

Lemma proof_of_p124_valid_date_safety_wit_18 : p124_valid_date_safety_wit_18.
Proof.
  pre_process.
  assert (Hdpv10 : date_prefix_valid 10 l).
  { unfold date_prefix_valid. intros k Hk. apply H7. lia. }
  assert (Hd0 : 48 <= Znth 0 l 0 <= 57).
  { specialize (Hdpv10 0 ltac:(lia)) as Hdcv.
    unfold date_char_valid, is_digit in Hdcv. cbn in Hdcv. exact Hdcv. }
  assert (Hd1 : 48 <= Znth 1 l 0 <= 57).
  { specialize (Hdpv10 1 ltac:(lia)) as Hdcv.
    unfold date_char_valid, is_digit in Hdcv. cbn in Hdcv. exact Hdcv. }
  assert (Hz0 : Znth 0 (l ++ 0::nil) 0 = Znth 0 l 0).
  { apply (@app_Znth1 Z 0 l (0::nil) 0). lia. }
  assert (Hz1 : Znth 1 (l ++ 0::nil) 0 = Znth 1 l 0).
  { apply (@app_Znth1 Z 0 l (0::nil) 1). lia. }
  split_pures.
  - dump_pre_spatial. rewrite Hz0, Hz1. lia.
  - dump_pre_spatial. rewrite Hz0, Hz1. lia.
Qed.

Lemma proof_of_p124_valid_date_safety_wit_19 : p124_valid_date_safety_wit_19.
Proof.
  pre_process.
  assert (Hdpv10 : date_prefix_valid 10 l).
  { unfold date_prefix_valid. intros k Hk. apply H7. lia. }
  assert (Hd1 : 48 <= Znth 1 l 0 <= 57).
  { specialize (Hdpv10 1 ltac:(lia)) as Hdcv.
    unfold date_char_valid, is_digit in Hdcv. cbn in Hdcv. exact Hdcv. }
  assert (Hz1 : Znth 1 (l ++ 0::nil) 0 = Znth 1 l 0).
  { apply (@app_Znth1 Z 0 l (0::nil) 1). lia. }
  split_pures.
  - dump_pre_spatial. rewrite Hz1. lia.
  - dump_pre_spatial. rewrite Hz1. lia.
Qed.

Lemma proof_of_p124_valid_date_safety_wit_20 : p124_valid_date_safety_wit_20.
Proof.
  pre_process.
  assert (Hdpv10 : date_prefix_valid 10 l).
  { unfold date_prefix_valid. intros k Hk. apply H7. lia. }
  assert (Hd0 : 48 <= Znth 0 l 0 <= 57).
  { specialize (Hdpv10 0 ltac:(lia)) as Hdcv.
    unfold date_char_valid, is_digit in Hdcv. cbn in Hdcv. exact Hdcv. }
  assert (Hz0 : Znth 0 (l ++ 0::nil) 0 = Znth 0 l 0).
  { apply (@app_Znth1 Z 0 l (0::nil) 0). lia. }
  split_pures.
  - dump_pre_spatial. rewrite Hz0. lia.
  - dump_pre_spatial. rewrite Hz0. lia.
Qed.

Lemma proof_of_p124_valid_date_safety_wit_21 : p124_valid_date_safety_wit_21.
Proof.
  pre_process.
  assert (Hdpv10 : date_prefix_valid 10 l).
  { unfold date_prefix_valid. intros k Hk. apply H7. lia. }
  assert (Hd0 : 48 <= Znth 0 l 0 <= 57).
  { specialize (Hdpv10 0 ltac:(lia)) as Hdcv.
    unfold date_char_valid, is_digit in Hdcv. cbn in Hdcv. exact Hdcv. }
  assert (Hz0 : Znth 0 (l ++ 0::nil) 0 = Znth 0 l 0).
  { apply (@app_Znth1 Z 0 l (0::nil) 0). lia. }
  split_pures.
  - dump_pre_spatial. rewrite Hz0. lia.
  - dump_pre_spatial. rewrite Hz0. lia.
Qed.

Lemma proof_of_p124_valid_date_safety_wit_27 : p124_valid_date_safety_wit_27.
Proof.
  pre_process.
  assert (Hdpv10 : date_prefix_valid 10 l).
  { unfold date_prefix_valid. intros k Hk. apply H7. lia. }
  assert (Hd3 : 48 <= Znth 3 l 0 <= 57).
  { specialize (Hdpv10 3 ltac:(lia)) as Hdcv.
    unfold date_char_valid, is_digit in Hdcv. cbn in Hdcv. exact Hdcv. }
  assert (Hd4 : 48 <= Znth 4 l 0 <= 57).
  { specialize (Hdpv10 4 ltac:(lia)) as Hdcv.
    unfold date_char_valid, is_digit in Hdcv. cbn in Hdcv. exact Hdcv. }
  assert (Hz3 : Znth 3 (l ++ 0::nil) 0 = Znth 3 l 0).
  { apply (@app_Znth1 Z 0 l (0::nil) 3). lia. }
  assert (Hz4 : Znth 4 (l ++ 0::nil) 0 = Znth 4 l 0).
  { apply (@app_Znth1 Z 0 l (0::nil) 4). lia. }
  split_pures.
  - dump_pre_spatial. rewrite Hz3, Hz4. lia.
  - dump_pre_spatial. rewrite Hz3, Hz4. lia.
Qed.

Lemma proof_of_p124_valid_date_safety_wit_28 : p124_valid_date_safety_wit_28.
Proof.
  pre_process.
  assert (Hdpv10 : date_prefix_valid 10 l).
  { unfold date_prefix_valid. intros k Hk. apply H7. lia. }
  assert (Hd4 : 48 <= Znth 4 l 0 <= 57).
  { specialize (Hdpv10 4 ltac:(lia)) as Hdcv.
    unfold date_char_valid, is_digit in Hdcv. cbn in Hdcv. exact Hdcv. }
  assert (Hz4 : Znth 4 (l ++ 0::nil) 0 = Znth 4 l 0).
  { apply (@app_Znth1 Z 0 l (0::nil) 4). lia. }
  split_pures.
  - dump_pre_spatial. rewrite Hz4. lia.
  - dump_pre_spatial. rewrite Hz4. lia.
Qed.

Lemma proof_of_p124_valid_date_safety_wit_29 : p124_valid_date_safety_wit_29.
Proof.
  pre_process.
  assert (Hdpv10 : date_prefix_valid 10 l).
  { unfold date_prefix_valid. intros k Hk. apply H7. lia. }
  assert (Hd3 : 48 <= Znth 3 l 0 <= 57).
  { specialize (Hdpv10 3 ltac:(lia)) as Hdcv.
    unfold date_char_valid, is_digit in Hdcv. cbn in Hdcv. exact Hdcv. }
  assert (Hz3 : Znth 3 (l ++ 0::nil) 0 = Znth 3 l 0).
  { apply (@app_Znth1 Z 0 l (0::nil) 3). lia. }
  split_pures.
  - dump_pre_spatial. rewrite Hz3. lia.
  - dump_pre_spatial. rewrite Hz3. lia.
Qed.

Lemma proof_of_p124_valid_date_safety_wit_30 : p124_valid_date_safety_wit_30.
Proof.
  pre_process.
  assert (Hdpv10 : date_prefix_valid 10 l).
  { unfold date_prefix_valid. intros k Hk. apply H7. lia. }
  assert (Hd3 : 48 <= Znth 3 l 0 <= 57).
  { specialize (Hdpv10 3 ltac:(lia)) as Hdcv.
    unfold date_char_valid, is_digit in Hdcv. cbn in Hdcv. exact Hdcv. }
  assert (Hz3 : Znth 3 (l ++ 0::nil) 0 = Znth 3 l 0).
  { apply (@app_Znth1 Z 0 l (0::nil) 3). lia. }
  split_pures.
  - dump_pre_spatial. rewrite Hz3. lia.
  - dump_pre_spatial. rewrite Hz3. lia.
Qed.

Lemma proof_of_p124_valid_date_entail_wit_1 : p124_valid_date_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (l ++ 0::nil)).
  - split_pures; dump_pre_spatial; try lia; try assumption;
    try (unfold date_prefix_valid; intros; lia).
Qed.

Lemma proof_of_p124_valid_date_entail_wit_2_1 : p124_valid_date_entail_wit_2_1.
Proof.
  pre_process.
  assert (Hzi : Znth i (l ++ 0::nil) 0 = Znth i l 0).
  { apply (@app_Znth1 Z 0 l (0::nil) i). lia. }
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (l ++ 0::nil)).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    match goal with H : date_prefix_valid _ _ |- _ => assert (Hdpv := H) end.
    unfold date_prefix_valid. intros k Hk.
    destruct (Z_lt_le_dec k i) as [Hki | Hki].
    + apply Hdpv. lia.
    + assert (k = i) by lia. subst k.
      unfold date_char_valid. rewrite Hzi in H.
      subst i. cbn. exact H.
Qed.

Lemma proof_of_p124_valid_date_entail_wit_2_2 : p124_valid_date_entail_wit_2_2.
Proof.
  pre_process.
  assert (Hzi : Znth i (l ++ 0::nil) 0 = Znth i l 0).
  { apply (@app_Znth1 Z 0 l (0::nil) i). lia. }
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (l ++ 0::nil)).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    match goal with H : date_prefix_valid _ _ |- _ => assert (Hdpv := H) end.
    unfold date_prefix_valid. intros k Hk.
    destruct (Z_lt_le_dec k i) as [Hki | Hki].
    + apply Hdpv. lia.
    + assert (k = i) by lia. subst k.
      unfold date_char_valid. rewrite Hzi in H.
      subst i. cbn. exact H.
Qed.

Lemma proof_of_p124_valid_date_entail_wit_2_3 : p124_valid_date_entail_wit_2_3.
Proof.
  pre_process.
  assert (Hzi : Znth i (l ++ 0::nil) 0 = Znth i l 0).
  { apply (@app_Znth1 Z 0 l (0::nil) i). lia. }
  assert (Hle57 : Znth i l 0 <= 57) by (rewrite <- Hzi; exact H).
  assert (Hge48 : 48 <= Znth i l 0) by (rewrite <- Hzi; apply Z.ge_le; exact H0).
  assert (Hne5 : i <> 5) by exact H1.
  assert (Hne2 : i <> 2) by exact H2.
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (l ++ 0::nil)).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    match goal with H : date_prefix_valid _ _ |- _ => assert (Hdpv := H) end.
    unfold date_prefix_valid. intros k Hk.
    destruct (Z_lt_le_dec k i) as [Hki | Hki].
    + apply Hdpv. lia.
    + assert (k = i) by lia. subst k.
      unfold date_char_valid, is_digit.
      destruct (Z.eqb i 2) eqn:E1.
      * apply Z.eqb_eq in E1. exfalso. apply Hne2. exact E1.
      * destruct (Z.eqb i 5) eqn:E2.
        { apply Z.eqb_eq in E2. exfalso. apply Hne5. exact E2. }
        cbn. split; [exact Hge48 | exact Hle57].
Qed.

Lemma proof_of_p124_valid_date_return_wit_18 : p124_valid_date_return_wit_18.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (l ++ 0::nil)).
  - split_pures.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial.
      unfold problem_124_spec.
      split.
      { intros Hfalse. exfalso. lia. }
      { intros Hcond. exfalso.
        pose proof H as Hneq. clear H.
        assert (Hbridge_gen : forall (l' : list Z), length (list_ascii_of_string (string_of_list l')) = length l').
        { intros l'. induction l' as [| z rest IH]; simpl; [reflexivity | f_equal; exact IH]. }
        remember (list_ascii_of_string (string_of_list l)) as L.
        destruct L as [|a0 L0]; simpl in Hcond; try exact Hcond.
        destruct L0 as [|a1 L1]; simpl in Hcond; try exact Hcond.
        destruct L1 as [|a2 L2]; simpl in Hcond; try exact Hcond.
        destruct L2 as [|a3 L3]; simpl in Hcond; try exact Hcond.
        destruct L3 as [|a4 L4]; simpl in Hcond; try exact Hcond.
        destruct L4 as [|a5 L5]; simpl in Hcond; try exact Hcond.
        destruct L5 as [|a6 L6]; simpl in Hcond; try exact Hcond.
        destruct L6 as [|a7 L7]; simpl in Hcond; try exact Hcond.
        destruct L7 as [|a8 L8]; simpl in Hcond; try exact Hcond.
        destruct L8 as [|a9 L9]; simpl in Hcond; try exact Hcond.
        destruct L9 as [|a10 L10].
        - exfalso.
          assert (Hret10 : retval = 10).
          { transitivity len. exact H0.
            transitivity (Zlength l). symmetry. exact H4.
            transitivity (Z.of_nat (length l)). { apply Zlength_correct. }
            transitivity (Z.of_nat 10%nat).
            { apply f_equal.
              pose proof (Hbridge_gen l) as Hbridge.
              transitivity (length (list_ascii_of_string (string_of_list l))).
              { symmetry. exact Hbridge. }
              transitivity (length (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: nil)).
              { symmetry. apply f_equal. exact HeqL. }
              reflexivity. }
            reflexivity. }
          exact (Hneq Hret10).
        - exact Hcond. }
Qed.

(* Return witnesses 14-17: Z-level contradiction *)

Lemma proof_of_p124_valid_date_return_wit_14 : p124_valid_date_return_wit_14.
Proof.
  pre_process. split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (l ++ 0::nil)).
  - split_pures.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. unfold problem_124_spec. split.
      { intros Hf. exfalso. lia. }
      { intros Hcond. exfalso.
        pose proof H10 as Hdpv.
        assert (Hdcv : date_char_valid i l) by (apply Hdpv; lia).
        unfold date_char_valid in Hdcv.
        destruct (Z.eqb i 2) eqn:E1; [apply Z.eqb_eq in E1; exfalso; apply H1; exact E1 |].
        destruct (Z.eqb i 5) eqn:E2; [apply Z.eqb_eq in E2; exfalso; apply H0; exact E2 |].
        unfold is_digit in Hdcv.
        assert (Hzi : Znth i (l ++ 0::nil) 0 = Znth i l 0) by (apply (@app_Znth1 Z 0 l (0::nil) i); lia).
        rewrite Hzi in H. lia. }
Qed.

Lemma proof_of_p124_valid_date_return_wit_15 : p124_valid_date_return_wit_15.
Proof.
  pre_process. split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (l ++ 0::nil)).
  - split_pures.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. unfold problem_124_spec. split.
      { intros Hf. exfalso. lia. }
      { intros Hcond. exfalso.
        pose proof H10 as Hdpv.
        assert (Hdcv : date_char_valid i l) by (apply Hdpv; lia).
        unfold date_char_valid in Hdcv.
        destruct (Z.eqb i 2) eqn:E1; [apply Z.eqb_eq in E1; exfalso; apply H1; exact E1 |].
        destruct (Z.eqb i 5) eqn:E2; [apply Z.eqb_eq in E2; exfalso; apply H0; exact E2 |].
        unfold is_digit in Hdcv.
        assert (Hzi : Znth i (l ++ 0::nil) 0 = Znth i l 0) by (apply (@app_Znth1 Z 0 l (0::nil) i); lia).
        assert (Hge48 : Znth i (l ++ 0::nil) 0 >= 48) by (rewrite <- Hzi; exact Hdcv).
        lia. }
Qed.

Lemma proof_of_p124_valid_date_return_wit_16 : p124_valid_date_return_wit_16.
Proof.
  pre_process. split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (l ++ 0::nil)).
  - split_pures.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. unfold problem_124_spec. split.
      { intros Hf. exfalso. lia. }
      { intros Hcond. exfalso.
        pose proof H10 as Hdpv.
        assert (Hz5 : Znth 5 l 0 = 45) by (specialize (Hdpv 5 ltac:(lia)) as Hc; unfold date_char_valid in Hc; cbn in Hc; exact Hc).
        assert (Hzi : Znth i (l ++ 0::nil) 0 = Znth i l 0) by (apply (@app_Znth1 Z 0 l (0::nil) i); lia).
        rewrite Hzi in H. subst i. exact H Hz5. }
Qed.

Lemma proof_of_p124_valid_date_return_wit_17 : p124_valid_date_return_wit_17.
Proof.
  pre_process. split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (l ++ 0::nil)).
  - split_pures.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. unfold problem_124_spec. split.
      { intros Hf. exfalso. lia. }
      { intros Hcond. exfalso.
        pose proof H10 as Hdpv.
        assert (Hz2 : Znth 2 l 0 = 45) by (specialize (Hdpv 2 ltac:(lia)) as Hc; unfold date_char_valid in Hc; cbn in Hc; exact Hc).
        assert (Hzi : Znth i (l ++ 0::nil) 0 = Znth i l 0) by (apply (@app_Znth1 Z 0 l (0::nil) i); lia).
        rewrite Hzi in H. subst i. exact H Hz2. }
Qed.

(* Return witnesses 4-13 and 1-3: full match evaluation *)
(* For these, decompose l, extract constraints, evaluate match, prove/disprove condition *)

Lemma proof_of_p124_valid_date_return_wit_4 : p124_valid_date_return_wit_4.
Proof.
  pre_process.
  assert (Hdpv10 : date_prefix_valid 10 l).
  { unfold date_prefix_valid. intros k Hk. pose proof H10 as Hdpv. apply Hdpv. lia. }
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (l ++ 0::nil)).
  - split_pures.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. unfold problem_124_spec. split.
      { intros Hf. exfalso. lia. }
      { intros Hcond. exfalso.
        destruct l as [| z0 l1]; [exfalso; assert (Hzl : Zlength (@nil Z) = Z.of_nat (Datatypes.length (@nil Z))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l1 as [| z1 l2]; [exfalso; assert (Hzl : Zlength (z0::nil) = Z.of_nat (Datatypes.length (z0::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l2 as [| z2 l3]; [exfalso; assert (Hzl : Zlength (z0::z1::nil) = Z.of_nat (Datatypes.length (z0::z1::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l3 as [| z3 l4]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l4 as [| z4 l5]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l5 as [| z5 l6]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l6 as [| z6 l7]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::z5::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::z5::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l7 as [| z7 l8]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::z5::z6::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::z5::z6::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l8 as [| z8 l9]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::z5::z6::z7::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::z5::z6::z7::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l9 as [| z9 l10]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::z5::z6::z7::z8::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::z5::z6::z7::z8::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l10 as [| z10 l11].
        +
          assert (Hz0d : 48 <= z0 <= 57) by (specialize (Hdpv10 0 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz1d : 48 <= z1 <= 57) by (specialize (Hdpv10 1 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz2s : z2 = 45) by (specialize (Hdpv10 2 ltac:(lia)) as Hc; unfold date_char_valid in Hc; cbn in Hc; exact Hc).
          assert (Hz3d : 48 <= z3 <= 57) by (specialize (Hdpv10 3 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz4d : 48 <= z4 <= 57) by (specialize (Hdpv10 4 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz5s : z5 = 45) by (specialize (Hdpv10 5 ltac:(lia)) as Hc; unfold date_char_valid in Hc; cbn in Hc; exact Hc).
          assert (Hz6d : 48 <= z6 <= 57) by (specialize (Hdpv10 6 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz7d : 48 <= z7 <= 57) by (specialize (Hdpv10 7 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz8d : 48 <= z8 <= 57) by (specialize (Hdpv10 8 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz9d : 48 <= z9 <= 57) by (specialize (Hdpv10 9 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          simpl in Hcond.
         destruct Hcond as [Hsep1 [Hsep2 [m [d [y [Hm [Hd [Hy [HmRange HdRange]]]]]]]]].
          assert (Hnd_z : forall z, 48 <= z <= 57 -> nat_of_digit (ascii_of z) = Some (Z.to_nat (z - 48))).
          { intros z Hz. assert (z = 48 \/ z = 49 \/ z = 50 \/ z = 51 \/ z = 52 \/ z = 53 \/ z = 54 \/ z = 55 \/ z = 56 \/ z = 57) by lia.
            destruct H; subst; reflexivity. }
         simpl in Hm. unfold nat_of_2_digits in Hm.
         specialize (Hnd_z z0 Hz0d) as Hnd0. specialize (Hnd_z z1 Hz1d) as Hnd1.
         rewrite Hnd0 in Hm. rewrite Hnd1 in Hm. simpl in Hm. injection Hm as Hm.
         simpl in Hd. unfold nat_of_2_digits in Hd.
         specialize (Hnd_z z3 Hz3d) as Hnd3. specialize (Hnd_z z4 Hz4d) as Hnd4.
         rewrite Hnd3 in Hd. rewrite Hnd4 in Hd. simpl in Hd. injection Hd as Hd.
         simpl in *. lia.
       }
Qed.

Lemma proof_of_p124_valid_date_return_wit_5 : p124_valid_date_return_wit_5.
Proof.
  pre_process.
  assert (Hdpv10 : date_prefix_valid 10 l).
  { unfold date_prefix_valid. intros k Hk. pose proof H10 as Hdpv. apply Hdpv. lia. }
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (l ++ 0::nil)).
  - split_pures.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. unfold problem_124_spec. split.
      { intros Hf. exfalso. lia. }
      { intros Hcond. exfalso.
        destruct l as [| z0 l1]; [exfalso; assert (Hzl : Zlength (@nil Z) = Z.of_nat (Datatypes.length (@nil Z))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l1 as [| z1 l2]; [exfalso; assert (Hzl : Zlength (z0::nil) = Z.of_nat (Datatypes.length (z0::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l2 as [| z2 l3]; [exfalso; assert (Hzl : Zlength (z0::z1::nil) = Z.of_nat (Datatypes.length (z0::z1::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l3 as [| z3 l4]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l4 as [| z4 l5]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l5 as [| z5 l6]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l6 as [| z6 l7]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::z5::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::z5::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l7 as [| z7 l8]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::z5::z6::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::z5::z6::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l8 as [| z8 l9]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::z5::z6::z7::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::z5::z6::z7::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l9 as [| z9 l10]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::z5::z6::z7::z8::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::z5::z6::z7::z8::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l10 as [| z10 l11].
        +
          assert (Hz0d : 48 <= z0 <= 57) by (specialize (Hdpv10 0 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz1d : 48 <= z1 <= 57) by (specialize (Hdpv10 1 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz2s : z2 = 45) by (specialize (Hdpv10 2 ltac:(lia)) as Hc; unfold date_char_valid in Hc; cbn in Hc; exact Hc).
          assert (Hz3d : 48 <= z3 <= 57) by (specialize (Hdpv10 3 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz4d : 48 <= z4 <= 57) by (specialize (Hdpv10 4 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz5s : z5 = 45) by (specialize (Hdpv10 5 ltac:(lia)) as Hc; unfold date_char_valid in Hc; cbn in Hc; exact Hc).
          assert (Hz6d : 48 <= z6 <= 57) by (specialize (Hdpv10 6 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz7d : 48 <= z7 <= 57) by (specialize (Hdpv10 7 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz8d : 48 <= z8 <= 57) by (specialize (Hdpv10 8 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz9d : 48 <= z9 <= 57) by (specialize (Hdpv10 9 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          simpl in Hcond.
         destruct Hcond as [Hsep1 [Hsep2 [m [d [y [Hm [Hd [Hy [HmRange HdRange]]]]]]]]].
          assert (Hnd_z : forall z, 48 <= z <= 57 -> nat_of_digit (ascii_of z) = Some (Z.to_nat (z - 48))).
          { intros z Hz. assert (z = 48 \/ z = 49 \/ z = 50 \/ z = 51 \/ z = 52 \/ z = 53 \/ z = 54 \/ z = 55 \/ z = 56 \/ z = 57) by lia.
            destruct H; subst; reflexivity. }
         simpl in Hm. unfold nat_of_2_digits in Hm.
         specialize (Hnd_z z0 Hz0d) as Hnd0. specialize (Hnd_z z1 Hz1d) as Hnd1.
         rewrite Hnd0 in Hm. rewrite Hnd1 in Hm. simpl in Hm. injection Hm as Hm.
         simpl in Hd. unfold nat_of_2_digits in Hd.
         specialize (Hnd_z z3 Hz3d) as Hnd3. specialize (Hnd_z z4 Hz4d) as Hnd4.
         rewrite Hnd3 in Hd. rewrite Hnd4 in Hd. simpl in Hd. injection Hd as Hd.
         simpl in *. lia.
       }
Qed.

Lemma proof_of_p124_valid_date_return_wit_6 : p124_valid_date_return_wit_6.
Proof.
  pre_process.
  assert (Hdpv10 : date_prefix_valid 10 l).
  { unfold date_prefix_valid. intros k Hk. pose proof H10 as Hdpv. apply Hdpv. lia. }
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (l ++ 0::nil)).
  - split_pures.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. unfold problem_124_spec. split.
      { intros Hf. exfalso. lia. }
      { intros Hcond. exfalso.
        destruct l as [| z0 l1]; [exfalso; assert (Hzl : Zlength (@nil Z) = Z.of_nat (Datatypes.length (@nil Z))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l1 as [| z1 l2]; [exfalso; assert (Hzl : Zlength (z0::nil) = Z.of_nat (Datatypes.length (z0::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l2 as [| z2 l3]; [exfalso; assert (Hzl : Zlength (z0::z1::nil) = Z.of_nat (Datatypes.length (z0::z1::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l3 as [| z3 l4]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l4 as [| z4 l5]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l5 as [| z5 l6]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l6 as [| z6 l7]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::z5::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::z5::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l7 as [| z7 l8]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::z5::z6::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::z5::z6::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l8 as [| z8 l9]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::z5::z6::z7::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::z5::z6::z7::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l9 as [| z9 l10]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::z5::z6::z7::z8::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::z5::z6::z7::z8::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l10 as [| z10 l11].
        +
          assert (Hz0d : 48 <= z0 <= 57) by (specialize (Hdpv10 0 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz1d : 48 <= z1 <= 57) by (specialize (Hdpv10 1 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz2s : z2 = 45) by (specialize (Hdpv10 2 ltac:(lia)) as Hc; unfold date_char_valid in Hc; cbn in Hc; exact Hc).
          assert (Hz3d : 48 <= z3 <= 57) by (specialize (Hdpv10 3 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz4d : 48 <= z4 <= 57) by (specialize (Hdpv10 4 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz5s : z5 = 45) by (specialize (Hdpv10 5 ltac:(lia)) as Hc; unfold date_char_valid in Hc; cbn in Hc; exact Hc).
          assert (Hz6d : 48 <= z6 <= 57) by (specialize (Hdpv10 6 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz7d : 48 <= z7 <= 57) by (specialize (Hdpv10 7 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz8d : 48 <= z8 <= 57) by (specialize (Hdpv10 8 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz9d : 48 <= z9 <= 57) by (specialize (Hdpv10 9 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          simpl in Hcond.
         destruct Hcond as [Hsep1 [Hsep2 [m [d [y [Hm [Hd [Hy [HmRange HdRange]]]]]]]]].
          assert (Hnd_z : forall z, 48 <= z <= 57 -> nat_of_digit (ascii_of z) = Some (Z.to_nat (z - 48))).
          { intros z Hz. assert (z = 48 \/ z = 49 \/ z = 50 \/ z = 51 \/ z = 52 \/ z = 53 \/ z = 54 \/ z = 55 \/ z = 56 \/ z = 57) by lia.
            destruct H; subst; reflexivity. }
         simpl in Hm. unfold nat_of_2_digits in Hm.
         specialize (Hnd_z z0 Hz0d) as Hnd0. specialize (Hnd_z z1 Hz1d) as Hnd1.
         rewrite Hnd0 in Hm. rewrite Hnd1 in Hm. simpl in Hm. injection Hm as Hm.
         simpl in Hd. unfold nat_of_2_digits in Hd.
         specialize (Hnd_z z3 Hz3d) as Hnd3. specialize (Hnd_z z4 Hz4d) as Hnd4.
         rewrite Hnd3 in Hd. rewrite Hnd4 in Hd. simpl in Hd. injection Hd as Hd.
         simpl in *. lia.
       }
Qed.

Lemma proof_of_p124_valid_date_return_wit_7 : p124_valid_date_return_wit_7.
Proof.
  pre_process.
  assert (Hdpv10 : date_prefix_valid 10 l).
  { unfold date_prefix_valid. intros k Hk. pose proof H10 as Hdpv. apply Hdpv. lia. }
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (l ++ 0::nil)).
  - split_pures.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. unfold problem_124_spec. split.
      { intros Hf. exfalso. lia. }
      { intros Hcond. exfalso.
        destruct l as [| z0 l1]; [exfalso; assert (Hzl : Zlength (@nil Z) = Z.of_nat (Datatypes.length (@nil Z))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l1 as [| z1 l2]; [exfalso; assert (Hzl : Zlength (z0::nil) = Z.of_nat (Datatypes.length (z0::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l2 as [| z2 l3]; [exfalso; assert (Hzl : Zlength (z0::z1::nil) = Z.of_nat (Datatypes.length (z0::z1::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l3 as [| z3 l4]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l4 as [| z4 l5]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l5 as [| z5 l6]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l6 as [| z6 l7]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::z5::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::z5::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l7 as [| z7 l8]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::z5::z6::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::z5::z6::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l8 as [| z8 l9]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::z5::z6::z7::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::z5::z6::z7::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l9 as [| z9 l10]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::z5::z6::z7::z8::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::z5::z6::z7::z8::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l10 as [| z10 l11].
        +
          assert (Hz0d : 48 <= z0 <= 57) by (specialize (Hdpv10 0 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz1d : 48 <= z1 <= 57) by (specialize (Hdpv10 1 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz2s : z2 = 45) by (specialize (Hdpv10 2 ltac:(lia)) as Hc; unfold date_char_valid in Hc; cbn in Hc; exact Hc).
          assert (Hz3d : 48 <= z3 <= 57) by (specialize (Hdpv10 3 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz4d : 48 <= z4 <= 57) by (specialize (Hdpv10 4 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz5s : z5 = 45) by (specialize (Hdpv10 5 ltac:(lia)) as Hc; unfold date_char_valid in Hc; cbn in Hc; exact Hc).
          assert (Hz6d : 48 <= z6 <= 57) by (specialize (Hdpv10 6 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz7d : 48 <= z7 <= 57) by (specialize (Hdpv10 7 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz8d : 48 <= z8 <= 57) by (specialize (Hdpv10 8 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz9d : 48 <= z9 <= 57) by (specialize (Hdpv10 9 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          simpl in Hcond.
         destruct Hcond as [Hsep1 [Hsep2 [m [d [y [Hm [Hd [Hy [HmRange HdRange]]]]]]]]].
          assert (Hnd_z : forall z, 48 <= z <= 57 -> nat_of_digit (ascii_of z) = Some (Z.to_nat (z - 48))).
          { intros z Hz. assert (z = 48 \/ z = 49 \/ z = 50 \/ z = 51 \/ z = 52 \/ z = 53 \/ z = 54 \/ z = 55 \/ z = 56 \/ z = 57) by lia.
            destruct H; subst; reflexivity. }
         simpl in Hm. unfold nat_of_2_digits in Hm.
         specialize (Hnd_z z0 Hz0d) as Hnd0. specialize (Hnd_z z1 Hz1d) as Hnd1.
         rewrite Hnd0 in Hm. rewrite Hnd1 in Hm. simpl in Hm. injection Hm as Hm.
         simpl in Hd. unfold nat_of_2_digits in Hd.
         specialize (Hnd_z z3 Hz3d) as Hnd3. specialize (Hnd_z z4 Hz4d) as Hnd4.
         rewrite Hnd3 in Hd. rewrite Hnd4 in Hd. simpl in Hd. injection Hd as Hd.
         simpl in *. lia.
       }
Qed.

Lemma proof_of_p124_valid_date_return_wit_8 : p124_valid_date_return_wit_8.
Proof.
  pre_process.
  assert (Hdpv10 : date_prefix_valid 10 l).
  { unfold date_prefix_valid. intros k Hk. pose proof H10 as Hdpv. apply Hdpv. lia. }
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (l ++ 0::nil)).
  - split_pures.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. unfold problem_124_spec. split.
      { intros Hf. exfalso. lia. }
      { intros Hcond. exfalso.
        destruct l as [| z0 l1]; [exfalso; assert (Hzl : Zlength (@nil Z) = Z.of_nat (Datatypes.length (@nil Z))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l1 as [| z1 l2]; [exfalso; assert (Hzl : Zlength (z0::nil) = Z.of_nat (Datatypes.length (z0::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l2 as [| z2 l3]; [exfalso; assert (Hzl : Zlength (z0::z1::nil) = Z.of_nat (Datatypes.length (z0::z1::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l3 as [| z3 l4]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l4 as [| z4 l5]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l5 as [| z5 l6]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l6 as [| z6 l7]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::z5::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::z5::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l7 as [| z7 l8]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::z5::z6::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::z5::z6::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l8 as [| z8 l9]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::z5::z6::z7::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::z5::z6::z7::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l9 as [| z9 l10]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::z5::z6::z7::z8::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::z5::z6::z7::z8::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l10 as [| z10 l11].
        +
          assert (Hz0d : 48 <= z0 <= 57) by (specialize (Hdpv10 0 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz1d : 48 <= z1 <= 57) by (specialize (Hdpv10 1 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz2s : z2 = 45) by (specialize (Hdpv10 2 ltac:(lia)) as Hc; unfold date_char_valid in Hc; cbn in Hc; exact Hc).
          assert (Hz3d : 48 <= z3 <= 57) by (specialize (Hdpv10 3 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz4d : 48 <= z4 <= 57) by (specialize (Hdpv10 4 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz5s : z5 = 45) by (specialize (Hdpv10 5 ltac:(lia)) as Hc; unfold date_char_valid in Hc; cbn in Hc; exact Hc).
          assert (Hz6d : 48 <= z6 <= 57) by (specialize (Hdpv10 6 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz7d : 48 <= z7 <= 57) by (specialize (Hdpv10 7 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz8d : 48 <= z8 <= 57) by (specialize (Hdpv10 8 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz9d : 48 <= z9 <= 57) by (specialize (Hdpv10 9 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          simpl in Hcond.
         destruct Hcond as [Hsep1 [Hsep2 [m [d [y [Hm [Hd [Hy [HmRange HdRange]]]]]]]]].
          assert (Hnd_z : forall z, 48 <= z <= 57 -> nat_of_digit (ascii_of z) = Some (Z.to_nat (z - 48))).
          { intros z Hz. assert (z = 48 \/ z = 49 \/ z = 50 \/ z = 51 \/ z = 52 \/ z = 53 \/ z = 54 \/ z = 55 \/ z = 56 \/ z = 57) by lia.
            destruct H; subst; reflexivity. }
         simpl in Hm. unfold nat_of_2_digits in Hm.
         specialize (Hnd_z z0 Hz0d) as Hnd0. specialize (Hnd_z z1 Hz1d) as Hnd1.
         rewrite Hnd0 in Hm. rewrite Hnd1 in Hm. simpl in Hm. injection Hm as Hm.
         simpl in Hd. unfold nat_of_2_digits in Hd.
         specialize (Hnd_z z3 Hz3d) as Hnd3. specialize (Hnd_z z4 Hz4d) as Hnd4.
         rewrite Hnd3 in Hd. rewrite Hnd4 in Hd. simpl in Hd. injection Hd as Hd.
         simpl in *. lia.
       }
Qed.

Lemma proof_of_p124_valid_date_return_wit_9 : p124_valid_date_return_wit_9.
Proof.
  pre_process.
  assert (Hdpv10 : date_prefix_valid 10 l).
  { unfold date_prefix_valid. intros k Hk. pose proof H10 as Hdpv. apply Hdpv. lia. }
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (l ++ 0::nil)).
  - split_pures.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. unfold problem_124_spec. split.
      { intros Hf. exfalso. lia. }
      { intros Hcond. exfalso.
        destruct l as [| z0 l1]; [exfalso; assert (Hzl : Zlength (@nil Z) = Z.of_nat (Datatypes.length (@nil Z))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l1 as [| z1 l2]; [exfalso; assert (Hzl : Zlength (z0::nil) = Z.of_nat (Datatypes.length (z0::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l2 as [| z2 l3]; [exfalso; assert (Hzl : Zlength (z0::z1::nil) = Z.of_nat (Datatypes.length (z0::z1::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l3 as [| z3 l4]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l4 as [| z4 l5]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l5 as [| z5 l6]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l6 as [| z6 l7]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::z5::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::z5::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l7 as [| z7 l8]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::z5::z6::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::z5::z6::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l8 as [| z8 l9]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::z5::z6::z7::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::z5::z6::z7::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l9 as [| z9 l10]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::z5::z6::z7::z8::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::z5::z6::z7::z8::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l10 as [| z10 l11].
        +
          assert (Hz0d : 48 <= z0 <= 57) by (specialize (Hdpv10 0 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz1d : 48 <= z1 <= 57) by (specialize (Hdpv10 1 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz2s : z2 = 45) by (specialize (Hdpv10 2 ltac:(lia)) as Hc; unfold date_char_valid in Hc; cbn in Hc; exact Hc).
          assert (Hz3d : 48 <= z3 <= 57) by (specialize (Hdpv10 3 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz4d : 48 <= z4 <= 57) by (specialize (Hdpv10 4 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz5s : z5 = 45) by (specialize (Hdpv10 5 ltac:(lia)) as Hc; unfold date_char_valid in Hc; cbn in Hc; exact Hc).
          assert (Hz6d : 48 <= z6 <= 57) by (specialize (Hdpv10 6 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz7d : 48 <= z7 <= 57) by (specialize (Hdpv10 7 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz8d : 48 <= z8 <= 57) by (specialize (Hdpv10 8 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz9d : 48 <= z9 <= 57) by (specialize (Hdpv10 9 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          simpl in Hcond.
         destruct Hcond as [Hsep1 [Hsep2 [m [d [y [Hm [Hd [Hy [HmRange HdRange]]]]]]]]].
          assert (Hnd_z : forall z, 48 <= z <= 57 -> nat_of_digit (ascii_of z) = Some (Z.to_nat (z - 48))).
          { intros z Hz. assert (z = 48 \/ z = 49 \/ z = 50 \/ z = 51 \/ z = 52 \/ z = 53 \/ z = 54 \/ z = 55 \/ z = 56 \/ z = 57) by lia.
            destruct H; subst; reflexivity. }
         simpl in Hm. unfold nat_of_2_digits in Hm.
         specialize (Hnd_z z0 Hz0d) as Hnd0. specialize (Hnd_z z1 Hz1d) as Hnd1.
         rewrite Hnd0 in Hm. rewrite Hnd1 in Hm. simpl in Hm. injection Hm as Hm.
         simpl in Hd. unfold nat_of_2_digits in Hd.
         specialize (Hnd_z z3 Hz3d) as Hnd3. specialize (Hnd_z z4 Hz4d) as Hnd4.
         rewrite Hnd3 in Hd. rewrite Hnd4 in Hd. simpl in Hd. injection Hd as Hd.
         simpl in *. lia.
       }
Qed.

Lemma proof_of_p124_valid_date_return_wit_10 : p124_valid_date_return_wit_10.
Proof.
  pre_process.
  assert (Hdpv10 : date_prefix_valid 10 l).
  { unfold date_prefix_valid. intros k Hk. pose proof H10 as Hdpv. apply Hdpv. lia. }
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (l ++ 0::nil)).
  - split_pures.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. unfold problem_124_spec. split.
      { intros Hf. exfalso. lia. }
      { intros Hcond. exfalso.
        destruct l as [| z0 l1]; [exfalso; assert (Hzl : Zlength (@nil Z) = Z.of_nat (Datatypes.length (@nil Z))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l1 as [| z1 l2]; [exfalso; assert (Hzl : Zlength (z0::nil) = Z.of_nat (Datatypes.length (z0::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l2 as [| z2 l3]; [exfalso; assert (Hzl : Zlength (z0::z1::nil) = Z.of_nat (Datatypes.length (z0::z1::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l3 as [| z3 l4]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l4 as [| z4 l5]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l5 as [| z5 l6]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l6 as [| z6 l7]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::z5::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::z5::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l7 as [| z7 l8]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::z5::z6::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::z5::z6::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l8 as [| z8 l9]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::z5::z6::z7::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::z5::z6::z7::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l9 as [| z9 l10]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::z5::z6::z7::z8::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::z5::z6::z7::z8::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l10 as [| z10 l11].
        +
          assert (Hz0d : 48 <= z0 <= 57) by (specialize (Hdpv10 0 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz1d : 48 <= z1 <= 57) by (specialize (Hdpv10 1 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz2s : z2 = 45) by (specialize (Hdpv10 2 ltac:(lia)) as Hc; unfold date_char_valid in Hc; cbn in Hc; exact Hc).
          assert (Hz3d : 48 <= z3 <= 57) by (specialize (Hdpv10 3 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz4d : 48 <= z4 <= 57) by (specialize (Hdpv10 4 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz5s : z5 = 45) by (specialize (Hdpv10 5 ltac:(lia)) as Hc; unfold date_char_valid in Hc; cbn in Hc; exact Hc).
          assert (Hz6d : 48 <= z6 <= 57) by (specialize (Hdpv10 6 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz7d : 48 <= z7 <= 57) by (specialize (Hdpv10 7 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz8d : 48 <= z8 <= 57) by (specialize (Hdpv10 8 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz9d : 48 <= z9 <= 57) by (specialize (Hdpv10 9 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          simpl in Hcond.
         destruct Hcond as [Hsep1 [Hsep2 [m [d [y [Hm [Hd [Hy [HmRange HdRange]]]]]]]]].
          assert (Hnd_z : forall z, 48 <= z <= 57 -> nat_of_digit (ascii_of z) = Some (Z.to_nat (z - 48))).
          { intros z Hz. assert (z = 48 \/ z = 49 \/ z = 50 \/ z = 51 \/ z = 52 \/ z = 53 \/ z = 54 \/ z = 55 \/ z = 56 \/ z = 57) by lia.
            destruct H; subst; reflexivity. }
         simpl in Hm. unfold nat_of_2_digits in Hm.
         specialize (Hnd_z z0 Hz0d) as Hnd0. specialize (Hnd_z z1 Hz1d) as Hnd1.
         rewrite Hnd0 in Hm. rewrite Hnd1 in Hm. simpl in Hm. injection Hm as Hm.
         simpl in Hd. unfold nat_of_2_digits in Hd.
         specialize (Hnd_z z3 Hz3d) as Hnd3. specialize (Hnd_z z4 Hz4d) as Hnd4.
         rewrite Hnd3 in Hd. rewrite Hnd4 in Hd. simpl in Hd. injection Hd as Hd.
         simpl in *. lia.
       }
Qed.

Lemma proof_of_p124_valid_date_return_wit_11 : p124_valid_date_return_wit_11.
Proof.
  pre_process.
  assert (Hdpv10 : date_prefix_valid 10 l).
  { unfold date_prefix_valid. intros k Hk. pose proof H10 as Hdpv. apply Hdpv. lia. }
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (l ++ 0::nil)).
  - split_pures.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. unfold problem_124_spec. split.
      { intros Hf. exfalso. lia. }
      { intros Hcond. exfalso.
        destruct l as [| z0 l1]; [exfalso; assert (Hzl : Zlength (@nil Z) = Z.of_nat (Datatypes.length (@nil Z))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l1 as [| z1 l2]; [exfalso; assert (Hzl : Zlength (z0::nil) = Z.of_nat (Datatypes.length (z0::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l2 as [| z2 l3]; [exfalso; assert (Hzl : Zlength (z0::z1::nil) = Z.of_nat (Datatypes.length (z0::z1::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l3 as [| z3 l4]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l4 as [| z4 l5]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l5 as [| z5 l6]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l6 as [| z6 l7]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::z5::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::z5::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l7 as [| z7 l8]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::z5::z6::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::z5::z6::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l8 as [| z8 l9]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::z5::z6::z7::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::z5::z6::z7::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l9 as [| z9 l10]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::z5::z6::z7::z8::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::z5::z6::z7::z8::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l10 as [| z10 l11].
        +
          assert (Hz0d : 48 <= z0 <= 57) by (specialize (Hdpv10 0 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz1d : 48 <= z1 <= 57) by (specialize (Hdpv10 1 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz2s : z2 = 45) by (specialize (Hdpv10 2 ltac:(lia)) as Hc; unfold date_char_valid in Hc; cbn in Hc; exact Hc).
          assert (Hz3d : 48 <= z3 <= 57) by (specialize (Hdpv10 3 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz4d : 48 <= z4 <= 57) by (specialize (Hdpv10 4 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz5s : z5 = 45) by (specialize (Hdpv10 5 ltac:(lia)) as Hc; unfold date_char_valid in Hc; cbn in Hc; exact Hc).
          assert (Hz6d : 48 <= z6 <= 57) by (specialize (Hdpv10 6 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz7d : 48 <= z7 <= 57) by (specialize (Hdpv10 7 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz8d : 48 <= z8 <= 57) by (specialize (Hdpv10 8 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz9d : 48 <= z9 <= 57) by (specialize (Hdpv10 9 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          simpl in Hcond.
         destruct Hcond as [Hsep1 [Hsep2 [m [d [y [Hm [Hd [Hy [HmRange HdRange]]]]]]]]].
          assert (Hnd_z : forall z, 48 <= z <= 57 -> nat_of_digit (ascii_of z) = Some (Z.to_nat (z - 48))).
          { intros z Hz. assert (z = 48 \/ z = 49 \/ z = 50 \/ z = 51 \/ z = 52 \/ z = 53 \/ z = 54 \/ z = 55 \/ z = 56 \/ z = 57) by lia.
            destruct H; subst; reflexivity. }
         simpl in Hm. unfold nat_of_2_digits in Hm.
         specialize (Hnd_z z0 Hz0d) as Hnd0. specialize (Hnd_z z1 Hz1d) as Hnd1.
         rewrite Hnd0 in Hm. rewrite Hnd1 in Hm. simpl in Hm. injection Hm as Hm.
         simpl in Hd. unfold nat_of_2_digits in Hd.
         specialize (Hnd_z z3 Hz3d) as Hnd3. specialize (Hnd_z z4 Hz4d) as Hnd4.
         rewrite Hnd3 in Hd. rewrite Hnd4 in Hd. simpl in Hd. injection Hd as Hd.
         simpl in *. lia.
       }
Qed.

Lemma proof_of_p124_valid_date_return_wit_12 : p124_valid_date_return_wit_12.
Proof.
  pre_process.
  assert (Hdpv10 : date_prefix_valid 10 l).
  { unfold date_prefix_valid. intros k Hk. pose proof H10 as Hdpv. apply Hdpv. lia. }
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (l ++ 0::nil)).
  - split_pures.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. unfold problem_124_spec. split.
      { intros Hf. exfalso. lia. }
      { intros Hcond. exfalso.
        destruct l as [| z0 l1]; [exfalso; assert (Hzl : Zlength (@nil Z) = Z.of_nat (Datatypes.length (@nil Z))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l1 as [| z1 l2]; [exfalso; assert (Hzl : Zlength (z0::nil) = Z.of_nat (Datatypes.length (z0::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l2 as [| z2 l3]; [exfalso; assert (Hzl : Zlength (z0::z1::nil) = Z.of_nat (Datatypes.length (z0::z1::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l3 as [| z3 l4]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l4 as [| z4 l5]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l5 as [| z5 l6]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l6 as [| z6 l7]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::z5::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::z5::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l7 as [| z7 l8]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::z5::z6::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::z5::z6::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l8 as [| z8 l9]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::z5::z6::z7::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::z5::z6::z7::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l9 as [| z9 l10]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::z5::z6::z7::z8::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::z5::z6::z7::z8::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l10 as [| z10 l11].
        +
          assert (Hz0d : 48 <= z0 <= 57) by (specialize (Hdpv10 0 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz1d : 48 <= z1 <= 57) by (specialize (Hdpv10 1 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz2s : z2 = 45) by (specialize (Hdpv10 2 ltac:(lia)) as Hc; unfold date_char_valid in Hc; cbn in Hc; exact Hc).
          assert (Hz3d : 48 <= z3 <= 57) by (specialize (Hdpv10 3 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz4d : 48 <= z4 <= 57) by (specialize (Hdpv10 4 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz5s : z5 = 45) by (specialize (Hdpv10 5 ltac:(lia)) as Hc; unfold date_char_valid in Hc; cbn in Hc; exact Hc).
          assert (Hz6d : 48 <= z6 <= 57) by (specialize (Hdpv10 6 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz7d : 48 <= z7 <= 57) by (specialize (Hdpv10 7 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz8d : 48 <= z8 <= 57) by (specialize (Hdpv10 8 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz9d : 48 <= z9 <= 57) by (specialize (Hdpv10 9 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          simpl in Hcond.
         destruct Hcond as [Hsep1 [Hsep2 [m [d [y [Hm [Hd [Hy [HmRange HdRange]]]]]]]]].
          assert (Hnd_z : forall z, 48 <= z <= 57 -> nat_of_digit (ascii_of z) = Some (Z.to_nat (z - 48))).
          { intros z Hz. assert (z = 48 \/ z = 49 \/ z = 50 \/ z = 51 \/ z = 52 \/ z = 53 \/ z = 54 \/ z = 55 \/ z = 56 \/ z = 57) by lia.
            destruct H; subst; reflexivity. }
         simpl in Hm. unfold nat_of_2_digits in Hm.
         specialize (Hnd_z z0 Hz0d) as Hnd0. specialize (Hnd_z z1 Hz1d) as Hnd1.
         rewrite Hnd0 in Hm. rewrite Hnd1 in Hm. simpl in Hm. injection Hm as Hm.
         simpl in Hd. unfold nat_of_2_digits in Hd.
         specialize (Hnd_z z3 Hz3d) as Hnd3. specialize (Hnd_z z4 Hz4d) as Hnd4.
         rewrite Hnd3 in Hd. rewrite Hnd4 in Hd. simpl in Hd. injection Hd as Hd.
         simpl in *. lia.
       }
Qed.

Lemma proof_of_p124_valid_date_return_wit_13 : p124_valid_date_return_wit_13.
Proof.
  pre_process.
  assert (Hdpv10 : date_prefix_valid 10 l).
  { unfold date_prefix_valid. intros k Hk. pose proof H10 as Hdpv. apply Hdpv. lia. }
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (l ++ 0::nil)).
  - split_pures.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. unfold problem_124_spec. split.
      { intros Hf. exfalso. lia. }
      { intros Hcond. exfalso.
        destruct l as [| z0 l1]; [exfalso; assert (Hzl : Zlength (@nil Z) = Z.of_nat (Datatypes.length (@nil Z))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l1 as [| z1 l2]; [exfalso; assert (Hzl : Zlength (z0::nil) = Z.of_nat (Datatypes.length (z0::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l2 as [| z2 l3]; [exfalso; assert (Hzl : Zlength (z0::z1::nil) = Z.of_nat (Datatypes.length (z0::z1::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l3 as [| z3 l4]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l4 as [| z4 l5]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l5 as [| z5 l6]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l6 as [| z6 l7]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::z5::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::z5::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l7 as [| z7 l8]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::z5::z6::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::z5::z6::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l8 as [| z8 l9]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::z5::z6::z7::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::z5::z6::z7::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l9 as [| z9 l10]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::z5::z6::z7::z8::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::z5::z6::z7::z8::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
        destruct l10 as [| z10 l11].
        +
          assert (Hz0d : 48 <= z0 <= 57) by (specialize (Hdpv10 0 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz1d : 48 <= z1 <= 57) by (specialize (Hdpv10 1 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz2s : z2 = 45) by (specialize (Hdpv10 2 ltac:(lia)) as Hc; unfold date_char_valid in Hc; cbn in Hc; exact Hc).
          assert (Hz3d : 48 <= z3 <= 57) by (specialize (Hdpv10 3 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz4d : 48 <= z4 <= 57) by (specialize (Hdpv10 4 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz5s : z5 = 45) by (specialize (Hdpv10 5 ltac:(lia)) as Hc; unfold date_char_valid in Hc; cbn in Hc; exact Hc).
          assert (Hz6d : 48 <= z6 <= 57) by (specialize (Hdpv10 6 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz7d : 48 <= z7 <= 57) by (specialize (Hdpv10 7 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz8d : 48 <= z8 <= 57) by (specialize (Hdpv10 8 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          assert (Hz9d : 48 <= z9 <= 57) by (specialize (Hdpv10 9 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
          simpl in Hcond.
         destruct Hcond as [Hsep1 [Hsep2 [m [d [y [Hm [Hd [Hy [HmRange HdRange]]]]]]]]].
          assert (Hnd_z : forall z, 48 <= z <= 57 -> nat_of_digit (ascii_of z) = Some (Z.to_nat (z - 48))).
          { intros z Hz. assert (z = 48 \/ z = 49 \/ z = 50 \/ z = 51 \/ z = 52 \/ z = 53 \/ z = 54 \/ z = 55 \/ z = 56 \/ z = 57) by lia.
            destruct H; subst; reflexivity. }
         simpl in Hm. unfold nat_of_2_digits in Hm.
         specialize (Hnd_z z0 Hz0d) as Hnd0. specialize (Hnd_z z1 Hz1d) as Hnd1.
         rewrite Hnd0 in Hm. rewrite Hnd1 in Hm. simpl in Hm. injection Hm as Hm.
         simpl in Hd. unfold nat_of_2_digits in Hd.
         specialize (Hnd_z z3 Hz3d) as Hnd3. specialize (Hnd_z z4 Hz4d) as Hnd4.
         rewrite Hnd3 in Hd. rewrite Hnd4 in Hd. simpl in Hd. injection Hd as Hd.
         simpl in *. lia.
       }
Qed.

Lemma proof_of_p124_valid_date_return_wit_1 : p124_valid_date_return_wit_1.
Proof.
  pre_process.
  assert (Hdpv10 : date_prefix_valid 10 l).
  { unfold date_prefix_valid. intros k Hk. pose proof H10 as Hdpv. apply Hdpv. lia. }
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (l ++ 0::nil)).
  - split_pures.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. unfold problem_124_spec. split.
      { intros _.
          destruct l as [| z0 l1]; [exfalso; assert (Hzl : Zlength (@nil Z) = Z.of_nat (Datatypes.length (@nil Z))) by apply Zlength_correct; simpl in Hzl; lia | ].
          destruct l1 as [| z1 l2]; [exfalso; assert (Hzl : Zlength (z0::nil) = Z.of_nat (Datatypes.length (z0::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
          destruct l2 as [| z2 l3]; [exfalso; assert (Hzl : Zlength (z0::z1::nil) = Z.of_nat (Datatypes.length (z0::z1::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
          destruct l3 as [| z3 l4]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
          destruct l4 as [| z4 l5]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
          destruct l5 as [| z5 l6]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
          destruct l6 as [| z6 l7]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::z5::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::z5::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
          destruct l7 as [| z7 l8]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::z5::z6::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::z5::z6::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
          destruct l8 as [| z8 l9]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::z5::z6::z7::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::z5::z6::z7::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
          destruct l9 as [| z9 l10]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::z5::z6::z7::z8::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::z5::z6::z7::z8::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
          destruct l10 as [| z10 l11].
          +
            assert (Hz0d : 48 <= z0 <= 57) by (specialize (Hdpv10 0 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
            assert (Hz1d : 48 <= z1 <= 57) by (specialize (Hdpv10 1 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
            assert (Hz2s : z2 = 45) by (specialize (Hdpv10 2 ltac:(lia)) as Hc; unfold date_char_valid in Hc; cbn in Hc; exact Hc).
            assert (Hz3d : 48 <= z3 <= 57) by (specialize (Hdpv10 3 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
            assert (Hz4d : 48 <= z4 <= 57) by (specialize (Hdpv10 4 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
            assert (Hz5s : z5 = 45) by (specialize (Hdpv10 5 ltac:(lia)) as Hc; unfold date_char_valid in Hc; cbn in Hc; exact Hc).
            assert (Hz6d : 48 <= z6 <= 57) by (specialize (Hdpv10 6 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
            assert (Hz7d : 48 <= z7 <= 57) by (specialize (Hdpv10 7 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
            assert (Hz8d : 48 <= z8 <= 57) by (specialize (Hdpv10 8 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
            assert (Hz9d : 48 <= z9 <= 57) by (specialize (Hdpv10 9 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
            simpl in Hcond.
            assert (Hnd_z : forall z, 48 <= z <= 57 -> nat_of_digit (ascii_of z) = Some (Z.to_nat (z - 48))).
            { intros z Hz. assert (z = 48 \/ z = 49 \/ z = 50 \/ z = 51 \/ z = 52 \/ z = 53 \/ z = 54 \/ z = 55 \/ z = 56 \/ z = 57) by lia.
              destruct H; subst; reflexivity. }
         exists (Z.to_nat ((z0 - 48) * 10 + (z1 - 48))), (Z.to_nat ((z3 - 48) * 10 + (z4 - 48))), (Z.to_nat ((z6 - 48) * 1000 + (z7 - 48) * 100 + (z8 - 48) * 10 + (z9 - 48))).
         simpl. unfold nat_of_2_digits. specialize (Hnd_z z0 Hz0d) as Hnd0. specialize (Hnd_z z1 Hz1d) as Hnd1. rewrite Hnd0, Hnd1. simpl. f_equal. lia.
         simpl. unfold nat_of_2_digits. specialize (Hnd_z z3 Hz3d) as Hnd3. specialize (Hnd_z z4 Hz4d) as Hnd4. rewrite Hnd3, Hnd4. simpl. f_equal. lia.
         simpl. unfold nat_of_4_digits. specialize (Hnd_z z6 Hz6d) as Hnd6. specialize (Hnd_z z7 Hz7d) as Hnd7. specialize (Hnd_z z8 Hz8d) as Hnd8. specialize (Hnd_z z9 Hz9d) as Hnd9. rewrite Hnd6, Hnd7, Hnd8, Hnd9. simpl. f_equal. lia.
         simpl. exact Hz2s. exact Hz5s.
         simpl in *. lia.
       }
      { intros Hcond. exact Hcond. }
Qed.

Lemma proof_of_p124_valid_date_return_wit_2 : p124_valid_date_return_wit_2.
Proof.
  pre_process.
  assert (Hdpv10 : date_prefix_valid 10 l).
  { unfold date_prefix_valid. intros k Hk. pose proof H10 as Hdpv. apply Hdpv. lia. }
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (l ++ 0::nil)).
  - split_pures.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. unfold problem_124_spec. split.
      { intros _.
          destruct l as [| z0 l1]; [exfalso; assert (Hzl : Zlength (@nil Z) = Z.of_nat (Datatypes.length (@nil Z))) by apply Zlength_correct; simpl in Hzl; lia | ].
          destruct l1 as [| z1 l2]; [exfalso; assert (Hzl : Zlength (z0::nil) = Z.of_nat (Datatypes.length (z0::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
          destruct l2 as [| z2 l3]; [exfalso; assert (Hzl : Zlength (z0::z1::nil) = Z.of_nat (Datatypes.length (z0::z1::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
          destruct l3 as [| z3 l4]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
          destruct l4 as [| z4 l5]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
          destruct l5 as [| z5 l6]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
          destruct l6 as [| z6 l7]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::z5::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::z5::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
          destruct l7 as [| z7 l8]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::z5::z6::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::z5::z6::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
          destruct l8 as [| z8 l9]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::z5::z6::z7::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::z5::z6::z7::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
          destruct l9 as [| z9 l10]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::z5::z6::z7::z8::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::z5::z6::z7::z8::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
          destruct l10 as [| z10 l11].
          +
            assert (Hz0d : 48 <= z0 <= 57) by (specialize (Hdpv10 0 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
            assert (Hz1d : 48 <= z1 <= 57) by (specialize (Hdpv10 1 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
            assert (Hz2s : z2 = 45) by (specialize (Hdpv10 2 ltac:(lia)) as Hc; unfold date_char_valid in Hc; cbn in Hc; exact Hc).
            assert (Hz3d : 48 <= z3 <= 57) by (specialize (Hdpv10 3 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
            assert (Hz4d : 48 <= z4 <= 57) by (specialize (Hdpv10 4 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
            assert (Hz5s : z5 = 45) by (specialize (Hdpv10 5 ltac:(lia)) as Hc; unfold date_char_valid in Hc; cbn in Hc; exact Hc).
            assert (Hz6d : 48 <= z6 <= 57) by (specialize (Hdpv10 6 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
            assert (Hz7d : 48 <= z7 <= 57) by (specialize (Hdpv10 7 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
            assert (Hz8d : 48 <= z8 <= 57) by (specialize (Hdpv10 8 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
            assert (Hz9d : 48 <= z9 <= 57) by (specialize (Hdpv10 9 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
            simpl in Hcond.
            assert (Hnd_z : forall z, 48 <= z <= 57 -> nat_of_digit (ascii_of z) = Some (Z.to_nat (z - 48))).
            { intros z Hz. assert (z = 48 \/ z = 49 \/ z = 50 \/ z = 51 \/ z = 52 \/ z = 53 \/ z = 54 \/ z = 55 \/ z = 56 \/ z = 57) by lia.
              destruct H; subst; reflexivity. }
         exists (Z.to_nat ((z0 - 48) * 10 + (z1 - 48))), (Z.to_nat ((z3 - 48) * 10 + (z4 - 48))), (Z.to_nat ((z6 - 48) * 1000 + (z7 - 48) * 100 + (z8 - 48) * 10 + (z9 - 48))).
         simpl. unfold nat_of_2_digits. specialize (Hnd_z z0 Hz0d) as Hnd0. specialize (Hnd_z z1 Hz1d) as Hnd1. rewrite Hnd0, Hnd1. simpl. f_equal. lia.
         simpl. unfold nat_of_2_digits. specialize (Hnd_z z3 Hz3d) as Hnd3. specialize (Hnd_z z4 Hz4d) as Hnd4. rewrite Hnd3, Hnd4. simpl. f_equal. lia.
         simpl. unfold nat_of_4_digits. specialize (Hnd_z z6 Hz6d) as Hnd6. specialize (Hnd_z z7 Hz7d) as Hnd7. specialize (Hnd_z z8 Hz8d) as Hnd8. specialize (Hnd_z z9 Hz9d) as Hnd9. rewrite Hnd6, Hnd7, Hnd8, Hnd9. simpl. f_equal. lia.
         simpl. exact Hz2s. exact Hz5s.
         simpl in *. lia.
       }
      { intros Hcond. exact Hcond. }
Qed.

Lemma proof_of_p124_valid_date_return_wit_3 : p124_valid_date_return_wit_3.
Proof.
  pre_process.
  assert (Hdpv10 : date_prefix_valid 10 l).
  { unfold date_prefix_valid. intros k Hk. pose proof H10 as Hdpv. apply Hdpv. lia. }
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (l ++ 0::nil)).
  - split_pures.
    + dump_pre_spatial. eassumption.
    + dump_pre_spatial. unfold problem_124_spec. split.
      { intros _.
          destruct l as [| z0 l1]; [exfalso; assert (Hzl : Zlength (@nil Z) = Z.of_nat (Datatypes.length (@nil Z))) by apply Zlength_correct; simpl in Hzl; lia | ].
          destruct l1 as [| z1 l2]; [exfalso; assert (Hzl : Zlength (z0::nil) = Z.of_nat (Datatypes.length (z0::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
          destruct l2 as [| z2 l3]; [exfalso; assert (Hzl : Zlength (z0::z1::nil) = Z.of_nat (Datatypes.length (z0::z1::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
          destruct l3 as [| z3 l4]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
          destruct l4 as [| z4 l5]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
          destruct l5 as [| z5 l6]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
          destruct l6 as [| z6 l7]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::z5::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::z5::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
          destruct l7 as [| z7 l8]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::z5::z6::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::z5::z6::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
          destruct l8 as [| z8 l9]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::z5::z6::z7::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::z5::z6::z7::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
          destruct l9 as [| z9 l10]; [exfalso; assert (Hzl : Zlength (z0::z1::z2::z3::z4::z5::z6::z7::z8::nil) = Z.of_nat (Datatypes.length (z0::z1::z2::z3::z4::z5::z6::z7::z8::nil))) by apply Zlength_correct; simpl in Hzl; lia | ].
          destruct l10 as [| z10 l11].
          +
            assert (Hz0d : 48 <= z0 <= 57) by (specialize (Hdpv10 0 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
            assert (Hz1d : 48 <= z1 <= 57) by (specialize (Hdpv10 1 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
            assert (Hz2s : z2 = 45) by (specialize (Hdpv10 2 ltac:(lia)) as Hc; unfold date_char_valid in Hc; cbn in Hc; exact Hc).
            assert (Hz3d : 48 <= z3 <= 57) by (specialize (Hdpv10 3 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
            assert (Hz4d : 48 <= z4 <= 57) by (specialize (Hdpv10 4 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
            assert (Hz5s : z5 = 45) by (specialize (Hdpv10 5 ltac:(lia)) as Hc; unfold date_char_valid in Hc; cbn in Hc; exact Hc).
            assert (Hz6d : 48 <= z6 <= 57) by (specialize (Hdpv10 6 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
            assert (Hz7d : 48 <= z7 <= 57) by (specialize (Hdpv10 7 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
            assert (Hz8d : 48 <= z8 <= 57) by (specialize (Hdpv10 8 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
            assert (Hz9d : 48 <= z9 <= 57) by (specialize (Hdpv10 9 ltac:(lia)) as Hc; unfold date_char_valid, is_digit in Hc; cbn in Hc; exact Hc).
            simpl in Hcond.
            assert (Hnd_z : forall z, 48 <= z <= 57 -> nat_of_digit (ascii_of z) = Some (Z.to_nat (z - 48))).
            { intros z Hz. assert (z = 48 \/ z = 49 \/ z = 50 \/ z = 51 \/ z = 52 \/ z = 53 \/ z = 54 \/ z = 55 \/ z = 56 \/ z = 57) by lia.
              destruct H; subst; reflexivity. }
         exists (Z.to_nat ((z0 - 48) * 10 + (z1 - 48))), (Z.to_nat ((z3 - 48) * 10 + (z4 - 48))), (Z.to_nat ((z6 - 48) * 1000 + (z7 - 48) * 100 + (z8 - 48) * 10 + (z9 - 48))).
         simpl. unfold nat_of_2_digits. specialize (Hnd_z z0 Hz0d) as Hnd0. specialize (Hnd_z z1 Hz1d) as Hnd1. rewrite Hnd0, Hnd1. simpl. f_equal. lia.
         simpl. unfold nat_of_2_digits. specialize (Hnd_z z3 Hz3d) as Hnd3. specialize (Hnd_z z4 Hz4d) as Hnd4. rewrite Hnd3, Hnd4. simpl. f_equal. lia.
         simpl. unfold nat_of_4_digits. specialize (Hnd_z z6 Hz6d) as Hnd6. specialize (Hnd_z z7 Hz7d) as Hnd7. specialize (Hnd_z z8 Hz8d) as Hnd8. specialize (Hnd_z z9 Hz9d) as Hnd9. rewrite Hnd6, Hnd7, Hnd8, Hnd9. simpl. f_equal. lia.
         simpl. exact Hz2s. exact Hz5s.
         simpl in *. lia.
       }
      { intros Hcond. exact Hcond. }
Qed.

