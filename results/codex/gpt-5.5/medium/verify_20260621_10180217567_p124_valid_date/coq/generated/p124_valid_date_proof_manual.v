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
From SimpleC.EE.CAV.verify_20260621_10180217567_p124_valid_date Require Import p124_valid_date_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p124_valid_date.
Local Open Scope sac.

Lemma proof_of_p124_valid_date_safety_wit_18 : p124_valid_date_safety_wit_18.
Proof.
  pre_process.
  assert (D0: is_digit (Znth 0 l 0)).
  { specialize (H8 0 ltac:(lia)).
    unfold date_char_valid in H8; simpl in H8; exact H8. }
  assert (D1: is_digit (Znth 1 l 0)).
  { specialize (H8 1 ltac:(lia)).
    unfold date_char_valid in H8; simpl in H8; exact H8. }
  unfold is_digit in D0, D1.
  rewrite !app_Znth1 by lia.
  split_pures; dump_pre_spatial; lia.
Qed. 

Lemma proof_of_p124_valid_date_safety_wit_19 : p124_valid_date_safety_wit_19.
Proof.
  pre_process.
  assert (D1: is_digit (Znth 1 l 0)).
  { specialize (H8 1 ltac:(lia)).
    unfold date_char_valid in H8; simpl in H8; exact H8. }
  unfold is_digit in D1.
  rewrite !app_Znth1 by lia.
  split_pures; dump_pre_spatial; lia.
Qed. 

Lemma proof_of_p124_valid_date_safety_wit_20 : p124_valid_date_safety_wit_20.
Proof.
  pre_process.
  assert (D0: is_digit (Znth 0 l 0)).
  { specialize (H8 0 ltac:(lia)).
    unfold date_char_valid in H8; simpl in H8; exact H8. }
  unfold is_digit in D0.
  rewrite !app_Znth1 by lia.
  split_pures; dump_pre_spatial; lia.
Qed. 

Lemma proof_of_p124_valid_date_safety_wit_21 : p124_valid_date_safety_wit_21.
Proof.
  pre_process.
  assert (D0: is_digit (Znth 0 l 0)).
  { specialize (H8 0 ltac:(lia)).
    unfold date_char_valid in H8; simpl in H8; exact H8. }
  unfold is_digit in D0.
  rewrite !app_Znth1 by lia.
  split_pures; dump_pre_spatial; lia.
Qed. 

Lemma proof_of_p124_valid_date_safety_wit_27 : p124_valid_date_safety_wit_27.
Proof.
  pre_process.
  assert (D3: is_digit (Znth 3 l 0)).
  { specialize (H8 3 ltac:(lia)).
    unfold date_char_valid in H8; simpl in H8; exact H8. }
  assert (D4: is_digit (Znth 4 l 0)).
  { specialize (H8 4 ltac:(lia)).
    unfold date_char_valid in H8; simpl in H8; exact H8. }
  unfold is_digit in D3, D4.
  rewrite !app_Znth1 by lia.
  split_pures; dump_pre_spatial; lia.
Qed. 

Lemma proof_of_p124_valid_date_safety_wit_28 : p124_valid_date_safety_wit_28.
Proof.
  pre_process.
  assert (D4: is_digit (Znth 4 l 0)).
  { specialize (H8 4 ltac:(lia)).
    unfold date_char_valid in H8; simpl in H8; exact H8. }
  unfold is_digit in D4.
  rewrite !app_Znth1 by lia.
  split_pures; dump_pre_spatial; lia.
Qed. 

Lemma proof_of_p124_valid_date_safety_wit_29 : p124_valid_date_safety_wit_29.
Proof.
  pre_process.
  assert (D3: is_digit (Znth 3 l 0)).
  { specialize (H8 3 ltac:(lia)).
    unfold date_char_valid in H8; simpl in H8; exact H8. }
  unfold is_digit in D3.
  rewrite !app_Znth1 by lia.
  split_pures; dump_pre_spatial; lia.
Qed. 

Lemma proof_of_p124_valid_date_safety_wit_30 : p124_valid_date_safety_wit_30.
Proof.
  pre_process.
  assert (D3: is_digit (Znth 3 l 0)).
  { specialize (H8 3 ltac:(lia)).
    unfold date_char_valid in H8; simpl in H8; exact H8. }
  unfold is_digit in D3.
  rewrite !app_Znth1 by lia.
  split_pures; dump_pre_spatial; lia.
Qed. 

Lemma proof_of_p124_valid_date_entail_wit_1 : p124_valid_date_entail_wit_1.
Proof.
  pre_process; subst.
  split_pure_spatial.
  - cancel (CharArray.full date_pre (10 + 1) (l ++ 0 :: nil)).
    cancel (&( "n") # Int |-> 10).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold date_prefix_valid; intros; lia.
Qed. 

Lemma proof_of_p124_valid_date_entail_wit_2_1 : p124_valid_date_entail_wit_2_1.
Proof.
  pre_process; subst.
  rewrite app_Znth1 in H by lia.
  split_pure_spatial.
  - cancel (CharArray.full date_pre (Zlength l + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold date_prefix_valid in *; intros k Hk.
    destruct (Z.eq_dec k 5) as [-> | Hneq].
    + unfold date_char_valid; simpl; exact H.
    + apply H11; lia.
Qed. 

Lemma proof_of_p124_valid_date_entail_wit_2_2 : p124_valid_date_entail_wit_2_2.
Proof.
  pre_process; subst.
  rewrite app_Znth1 in H by lia.
  split_pure_spatial.
  - cancel (CharArray.full date_pre (Zlength l + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold date_prefix_valid in *; intros k Hk.
    destruct (Z.eq_dec k 2) as [-> | Hneq].
    + unfold date_char_valid; simpl; exact H.
    + apply H10; lia.
Qed. 

Lemma proof_of_p124_valid_date_entail_wit_2_3 : p124_valid_date_entail_wit_2_3.
Proof.
  pre_process.
  rewrite app_Znth1 in H by lia.
  rewrite app_Znth1 in H0 by lia.
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold date_prefix_valid in *; intros k Hk.
    destruct (Z.eq_dec k i) as [-> | Hneq].
    + unfold date_char_valid.
      replace (Z.eqb i 2) with false by (symmetry; apply Z.eqb_neq; lia).
      replace (Z.eqb i 5) with false by (symmetry; apply Z.eqb_neq; lia).
      simpl. unfold is_digit; lia.
    + apply H12; lia.
Qed. 

Lemma proof_of_p124_valid_date_return_wit_1 : p124_valid_date_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. match goal with Hnz : forall k_2 : Z, 0 <= k_2 < _ -> Znth k_2 _ 0 <> 0 |- _ => exact Hnz end.
    + dump_pre_spatial.
      subst len.
      assert (HLen10: Zlength l = 10) by lia.
      rewrite !app_Znth1 in * by lia.
      destruct l as [|a0 l0].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l0 as [|a1 l1].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l1 as [|a2 l2].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l2 as [|a3 l3].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l3 as [|a4 l4].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l4 as [|a5 l5].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l5 as [|a6 l6].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l6 as [|a7 l7].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l7 as [|a8 l8].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l8 as [|a9 l9].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l9 as [|r l10].
      2: { rewrite Zlength_cons in HLen10; pose proof (Zlength_nonneg l10); lia. }
      rewrite Zlength_nil in HLen10.
      cbn in *.
      change (Pos.to_nat 1) with 1%nat in *.
      change (Pos.to_nat 3) with 3%nat in *.
      change (Pos.to_nat 4) with 4%nat in *.
      assert (Hdigit: forall z, 48 <= z <= 57 ->
        nat_of_digit (ascii_of z) = Some (Z.to_nat (z - 48))).
      { intros z Hz.
        assert (z = 48 \/ z = 49 \/ z = 50 \/ z = 51 \/ z = 52 \/
                z = 53 \/ z = 54 \/ z = 55 \/ z = 56 \/ z = 57) as Hzcase by lia.
        repeat (destruct Hzcase as [-> | Hzcase]); try subst z;
          cbv [nat_of_digit ascii_of]; reflexivity. }
      assert (D0: is_digit a0).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 0 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D1: is_digit a1).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 1 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (S2: a2 = 45).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 2 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D3: is_digit a3).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 3 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D4: is_digit a4).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 4 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (S5: a5 = 45).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 5 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D6: is_digit a6).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 6 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D7: is_digit a7).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 7 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D8: is_digit a8).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 8 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D9: is_digit a9).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 9 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      unfold is_digit in *.
      unfold problem_124_spec.
      cbn.
      rewrite S2, S5.
      rewrite !Hdigit by lia.
      split; intro Hdummy.
      * repeat split; try reflexivity.
        eexists; eexists; eexists.
        repeat split; try reflexivity; try (zify; lia).
        match goal with
        | |- (?d <= days_in_month_nat ?m)%nat =>
            let mm := fresh "mm" in
            remember m as mm;
            destruct mm as [|[|[|[|[|[|[|[|[|[|[|[|[|mm]]]]]]]]]]]]]; simpl in *; zify; lia
        end.
      * reflexivity.
Qed. 

Lemma proof_of_p124_valid_date_return_wit_2 : p124_valid_date_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. match goal with Hnz : forall k_2 : Z, 0 <= k_2 < _ -> Znth k_2 _ 0 <> 0 |- _ => exact Hnz end.
    + dump_pre_spatial.
      subst len.
      assert (HLen10: Zlength l = 10) by lia.
      rewrite !app_Znth1 in * by lia.
      destruct l as [|a0 l0].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l0 as [|a1 l1].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l1 as [|a2 l2].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l2 as [|a3 l3].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l3 as [|a4 l4].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l4 as [|a5 l5].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l5 as [|a6 l6].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l6 as [|a7 l7].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l7 as [|a8 l8].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l8 as [|a9 l9].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l9 as [|r l10].
      2: { rewrite Zlength_cons in HLen10; pose proof (Zlength_nonneg l10); lia. }
      rewrite Zlength_nil in HLen10.
      cbn in *.
      change (Pos.to_nat 1) with 1%nat in *.
      change (Pos.to_nat 3) with 3%nat in *.
      change (Pos.to_nat 4) with 4%nat in *.
      assert (Hdigit: forall z, 48 <= z <= 57 ->
        nat_of_digit (ascii_of z) = Some (Z.to_nat (z - 48))).
      { intros z Hz.
        assert (z = 48 \/ z = 49 \/ z = 50 \/ z = 51 \/ z = 52 \/
                z = 53 \/ z = 54 \/ z = 55 \/ z = 56 \/ z = 57) as Hzcase by lia.
        repeat (destruct Hzcase as [-> | Hzcase]); try subst z;
          cbv [nat_of_digit ascii_of]; reflexivity. }
      assert (D0: is_digit a0).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 0 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D1: is_digit a1).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 1 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (S2: a2 = 45).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 2 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D3: is_digit a3).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 3 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D4: is_digit a4).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 4 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (S5: a5 = 45).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 5 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D6: is_digit a6).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 6 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D7: is_digit a7).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 7 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D8: is_digit a8).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 8 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D9: is_digit a9).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 9 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      unfold is_digit in *.
      unfold problem_124_spec.
      cbn.
      rewrite S2, S5.
      rewrite !Hdigit by lia.
      split; intro Hdummy.
      * repeat split; try reflexivity.
        eexists; eexists; eexists.
        repeat split; try reflexivity; try (zify; lia).
        match goal with
        | |- (?d <= days_in_month_nat ?m)%nat =>
            let mm := fresh "mm" in
            remember m as mm;
            destruct mm as [|[|[|[|[|[|[|[|[|[|[|[|[|mm]]]]]]]]]]]]]; simpl in *; zify; lia
        end.
      * reflexivity.
Qed. 

Lemma proof_of_p124_valid_date_return_wit_3 : p124_valid_date_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. match goal with Hnz : forall k_2 : Z, 0 <= k_2 < _ -> Znth k_2 _ 0 <> 0 |- _ => exact Hnz end.
    + dump_pre_spatial.
      subst len.
      assert (HLen10: Zlength l = 10) by lia.
      rewrite !app_Znth1 in * by lia.
      destruct l as [|a0 l0].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l0 as [|a1 l1].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l1 as [|a2 l2].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l2 as [|a3 l3].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l3 as [|a4 l4].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l4 as [|a5 l5].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l5 as [|a6 l6].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l6 as [|a7 l7].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l7 as [|a8 l8].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l8 as [|a9 l9].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l9 as [|r l10].
      2: { rewrite Zlength_cons in HLen10; pose proof (Zlength_nonneg l10); lia. }
      rewrite Zlength_nil in HLen10.
      cbn in *.
      change (Pos.to_nat 1) with 1%nat in *.
      change (Pos.to_nat 3) with 3%nat in *.
      change (Pos.to_nat 4) with 4%nat in *.
      assert (Hdigit: forall z, 48 <= z <= 57 ->
        nat_of_digit (ascii_of z) = Some (Z.to_nat (z - 48))).
      { intros z Hz.
        assert (z = 48 \/ z = 49 \/ z = 50 \/ z = 51 \/ z = 52 \/
                z = 53 \/ z = 54 \/ z = 55 \/ z = 56 \/ z = 57) as Hzcase by lia.
        repeat (destruct Hzcase as [-> | Hzcase]); try subst z;
          cbv [nat_of_digit ascii_of]; reflexivity. }
      assert (D0: is_digit a0).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 0 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D1: is_digit a1).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 1 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (S2: a2 = 45).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 2 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D3: is_digit a3).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 3 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D4: is_digit a4).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 4 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (S5: a5 = 45).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 5 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D6: is_digit a6).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 6 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D7: is_digit a7).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 7 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D8: is_digit a8).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 8 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D9: is_digit a9).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 9 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      unfold is_digit in *.
      unfold problem_124_spec.
      cbn.
      rewrite S2, S5.
      rewrite !Hdigit by lia.
      split; intro Hdummy.
      * repeat split; try reflexivity.
        eexists; eexists; eexists.
        repeat split; try reflexivity; try (zify; lia).
        match goal with
        | |- (?d <= days_in_month_nat ?m)%nat =>
            let mm := fresh "mm" in
            remember m as mm;
            destruct mm as [|[|[|[|[|[|[|[|[|[|[|[|[|mm]]]]]]]]]]]]]; simpl in *; zify; lia
        end.
      * reflexivity.
Qed. 

Lemma proof_of_p124_valid_date_return_wit_4 : p124_valid_date_return_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. match goal with Hnz : forall k_2 : Z, 0 <= k_2 < _ -> Znth k_2 _ 0 <> 0 |- _ => exact Hnz end.
    + dump_pre_spatial.
      subst len.
      assert (HLen10: Zlength l = 10) by lia.
      rewrite !app_Znth1 in * by lia.
      destruct l as [|a0 l0].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l0 as [|a1 l1].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l1 as [|a2 l2].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l2 as [|a3 l3].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l3 as [|a4 l4].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l4 as [|a5 l5].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l5 as [|a6 l6].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l6 as [|a7 l7].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l7 as [|a8 l8].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l8 as [|a9 l9].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l9 as [|r l10].
      2: { rewrite Zlength_cons in HLen10; pose proof (Zlength_nonneg l10); lia. }
      rewrite Zlength_nil in HLen10.
      cbn in *.
      change (Pos.to_nat 1) with 1%nat in *.
      change (Pos.to_nat 3) with 3%nat in *.
      change (Pos.to_nat 4) with 4%nat in *.
      assert (Hdigit: forall z, 48 <= z <= 57 ->
        nat_of_digit (ascii_of z) = Some (Z.to_nat (z - 48))).
      { intros z Hz.
        assert (z = 48 \/ z = 49 \/ z = 50 \/ z = 51 \/ z = 52 \/
                z = 53 \/ z = 54 \/ z = 55 \/ z = 56 \/ z = 57) as Hzcase by lia.
        repeat (destruct Hzcase as [-> | Hzcase]); try subst z;
          cbv [nat_of_digit ascii_of]; reflexivity. }
      assert (D0: is_digit a0).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 0 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D1: is_digit a1).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 1 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (S2: a2 = 45).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 2 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D3: is_digit a3).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 3 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D4: is_digit a4).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 4 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (S5: a5 = 45).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 5 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D6: is_digit a6).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 6 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D7: is_digit a7).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 7 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D8: is_digit a8).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 8 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D9: is_digit a9).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 9 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      unfold is_digit in *.
      unfold problem_124_spec.
      cbn.
      rewrite S2, S5.
      rewrite !Hdigit by lia.
      split; intro HR.
      * lia.
      * destruct HR as [Hsep2 [Hsep5 [m [d [y [Hm [Hd [Hy [Hmrange Hdrange]]]]]]]]].
        inversion Hm; subst m; clear Hm.
        inversion Hd; subst d; clear Hd.
        match goal with
        | Hdrange : (1 <= ?d <= days_in_month_nat ?m)%nat |- _ =>
            let mm := fresh "mm" in
            remember m as mm;
            destruct mm as [|[|[|[|[|[|[|[|[|[|[|[|[|mm]]]]]]]]]]]]]; simpl in *; zify; lia
        end.
Qed. 

Lemma proof_of_p124_valid_date_return_wit_5 : p124_valid_date_return_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. match goal with Hnz : forall k_2 : Z, 0 <= k_2 < _ -> Znth k_2 _ 0 <> 0 |- _ => exact Hnz end.
    + dump_pre_spatial.
      subst len.
      assert (HLen10: Zlength l = 10) by lia.
      rewrite !app_Znth1 in * by lia.
      destruct l as [|a0 l0].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l0 as [|a1 l1].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l1 as [|a2 l2].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l2 as [|a3 l3].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l3 as [|a4 l4].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l4 as [|a5 l5].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l5 as [|a6 l6].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l6 as [|a7 l7].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l7 as [|a8 l8].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l8 as [|a9 l9].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l9 as [|r l10].
      2: { rewrite Zlength_cons in HLen10; pose proof (Zlength_nonneg l10); lia. }
      rewrite Zlength_nil in HLen10.
      cbn in *.
      change (Pos.to_nat 1) with 1%nat in *.
      change (Pos.to_nat 3) with 3%nat in *.
      change (Pos.to_nat 4) with 4%nat in *.
      assert (Hdigit: forall z, 48 <= z <= 57 ->
        nat_of_digit (ascii_of z) = Some (Z.to_nat (z - 48))).
      { intros z Hz.
        assert (z = 48 \/ z = 49 \/ z = 50 \/ z = 51 \/ z = 52 \/
                z = 53 \/ z = 54 \/ z = 55 \/ z = 56 \/ z = 57) as Hzcase by lia.
        repeat (destruct Hzcase as [-> | Hzcase]); try subst z;
          cbv [nat_of_digit ascii_of]; reflexivity. }
      assert (D0: is_digit a0).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 0 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D1: is_digit a1).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 1 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (S2: a2 = 45).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 2 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D3: is_digit a3).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 3 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D4: is_digit a4).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 4 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (S5: a5 = 45).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 5 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D6: is_digit a6).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 6 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D7: is_digit a7).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 7 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D8: is_digit a8).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 8 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D9: is_digit a9).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 9 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      unfold is_digit in *.
      unfold problem_124_spec.
      cbn.
      rewrite S2, S5.
      rewrite !Hdigit by lia.
      split; intro HR.
      * lia.
      * destruct HR as [Hsep2 [Hsep5 [m [d [y [Hm [Hd [Hy [Hmrange Hdrange]]]]]]]]].
        inversion Hm; subst m; clear Hm.
        inversion Hd; subst d; clear Hd.
        match goal with
        | Hdrange : (1 <= ?d <= days_in_month_nat ?m)%nat |- _ =>
            let mm := fresh "mm" in
            remember m as mm;
            destruct mm as [|[|[|[|[|[|[|[|[|[|[|[|[|mm]]]]]]]]]]]]]; simpl in *; zify; lia
        end.
Qed. 

Lemma proof_of_p124_valid_date_return_wit_6 : p124_valid_date_return_wit_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. match goal with Hnz : forall k_2 : Z, 0 <= k_2 < _ -> Znth k_2 _ 0 <> 0 |- _ => exact Hnz end.
    + dump_pre_spatial.
      subst len.
      assert (HLen10: Zlength l = 10) by lia.
      rewrite !app_Znth1 in * by lia.
      destruct l as [|a0 l0].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l0 as [|a1 l1].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l1 as [|a2 l2].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l2 as [|a3 l3].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l3 as [|a4 l4].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l4 as [|a5 l5].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l5 as [|a6 l6].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l6 as [|a7 l7].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l7 as [|a8 l8].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l8 as [|a9 l9].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l9 as [|r l10].
      2: { rewrite Zlength_cons in HLen10; pose proof (Zlength_nonneg l10); lia. }
      rewrite Zlength_nil in HLen10.
      cbn in *.
      change (Pos.to_nat 1) with 1%nat in *.
      change (Pos.to_nat 3) with 3%nat in *.
      change (Pos.to_nat 4) with 4%nat in *.
      assert (Hdigit: forall z, 48 <= z <= 57 ->
        nat_of_digit (ascii_of z) = Some (Z.to_nat (z - 48))).
      { intros z Hz.
        assert (z = 48 \/ z = 49 \/ z = 50 \/ z = 51 \/ z = 52 \/
                z = 53 \/ z = 54 \/ z = 55 \/ z = 56 \/ z = 57) as Hzcase by lia.
        repeat (destruct Hzcase as [-> | Hzcase]); try subst z;
          cbv [nat_of_digit ascii_of]; reflexivity. }
      assert (D0: is_digit a0).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 0 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D1: is_digit a1).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 1 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (S2: a2 = 45).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 2 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D3: is_digit a3).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 3 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D4: is_digit a4).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 4 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (S5: a5 = 45).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 5 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D6: is_digit a6).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 6 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D7: is_digit a7).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 7 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D8: is_digit a8).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 8 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D9: is_digit a9).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 9 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      unfold is_digit in *.
      unfold problem_124_spec.
      cbn.
      rewrite S2, S5.
      rewrite !Hdigit by lia.
      split; intro HR.
      * lia.
      * destruct HR as [Hsep2 [Hsep5 [m [d [y [Hm [Hd [Hy [Hmrange Hdrange]]]]]]]]].
        inversion Hm; subst m; clear Hm.
        inversion Hd; subst d; clear Hd.
        match goal with
        | Hdrange : (1 <= ?d <= days_in_month_nat ?m)%nat |- _ =>
            let mm := fresh "mm" in
            remember m as mm;
            destruct mm as [|[|[|[|[|[|[|[|[|[|[|[|[|mm]]]]]]]]]]]]]; simpl in *; zify; lia
        end.
Qed. 

Lemma proof_of_p124_valid_date_return_wit_7 : p124_valid_date_return_wit_7.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. match goal with Hnz : forall k_2 : Z, 0 <= k_2 < _ -> Znth k_2 _ 0 <> 0 |- _ => exact Hnz end.
    + dump_pre_spatial.
      subst len.
      assert (HLen10: Zlength l = 10) by lia.
      rewrite !app_Znth1 in * by lia.
      destruct l as [|a0 l0].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l0 as [|a1 l1].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l1 as [|a2 l2].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l2 as [|a3 l3].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l3 as [|a4 l4].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l4 as [|a5 l5].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l5 as [|a6 l6].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l6 as [|a7 l7].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l7 as [|a8 l8].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l8 as [|a9 l9].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l9 as [|r l10].
      2: { rewrite Zlength_cons in HLen10; pose proof (Zlength_nonneg l10); lia. }
      rewrite Zlength_nil in HLen10.
      cbn in *.
      change (Pos.to_nat 1) with 1%nat in *.
      change (Pos.to_nat 3) with 3%nat in *.
      change (Pos.to_nat 4) with 4%nat in *.
      assert (Hdigit: forall z, 48 <= z <= 57 ->
        nat_of_digit (ascii_of z) = Some (Z.to_nat (z - 48))).
      { intros z Hz.
        assert (z = 48 \/ z = 49 \/ z = 50 \/ z = 51 \/ z = 52 \/
                z = 53 \/ z = 54 \/ z = 55 \/ z = 56 \/ z = 57) as Hzcase by lia.
        repeat (destruct Hzcase as [-> | Hzcase]); try subst z;
          cbv [nat_of_digit ascii_of]; reflexivity. }
      assert (D0: is_digit a0).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 0 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D1: is_digit a1).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 1 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (S2: a2 = 45).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 2 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D3: is_digit a3).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 3 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D4: is_digit a4).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 4 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (S5: a5 = 45).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 5 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D6: is_digit a6).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 6 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D7: is_digit a7).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 7 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D8: is_digit a8).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 8 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D9: is_digit a9).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 9 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      unfold is_digit in *.
      unfold problem_124_spec.
      cbn.
      rewrite S2, S5.
      rewrite !Hdigit by lia.
      split; intro HR.
      * lia.
      * destruct HR as [Hsep2 [Hsep5 [m [d [y [Hm [Hd [Hy [Hmrange Hdrange]]]]]]]]].
        inversion Hm; subst m; clear Hm.
        inversion Hd; subst d; clear Hd.
        match goal with
        | Hdrange : (1 <= ?d <= days_in_month_nat ?m)%nat |- _ =>
            let mm := fresh "mm" in
            remember m as mm;
            destruct mm as [|[|[|[|[|[|[|[|[|[|[|[|[|mm]]]]]]]]]]]]]; simpl in *; zify; lia
        end.
Qed. 

Lemma proof_of_p124_valid_date_return_wit_8 : p124_valid_date_return_wit_8.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. match goal with Hnz : forall k_2 : Z, 0 <= k_2 < _ -> Znth k_2 _ 0 <> 0 |- _ => exact Hnz end.
    + dump_pre_spatial.
      subst len.
      assert (HLen10: Zlength l = 10) by lia.
      rewrite !app_Znth1 in * by lia.
      destruct l as [|a0 l0].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l0 as [|a1 l1].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l1 as [|a2 l2].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l2 as [|a3 l3].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l3 as [|a4 l4].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l4 as [|a5 l5].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l5 as [|a6 l6].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l6 as [|a7 l7].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l7 as [|a8 l8].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l8 as [|a9 l9].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l9 as [|r l10].
      2: { rewrite Zlength_cons in HLen10; pose proof (Zlength_nonneg l10); lia. }
      rewrite Zlength_nil in HLen10.
      cbn in *.
      change (Pos.to_nat 1) with 1%nat in *.
      change (Pos.to_nat 3) with 3%nat in *.
      change (Pos.to_nat 4) with 4%nat in *.
      assert (Hdigit: forall z, 48 <= z <= 57 ->
        nat_of_digit (ascii_of z) = Some (Z.to_nat (z - 48))).
      { intros z Hz.
        assert (z = 48 \/ z = 49 \/ z = 50 \/ z = 51 \/ z = 52 \/
                z = 53 \/ z = 54 \/ z = 55 \/ z = 56 \/ z = 57) as Hzcase by lia.
        repeat (destruct Hzcase as [-> | Hzcase]); try subst z;
          cbv [nat_of_digit ascii_of]; reflexivity. }
      assert (D0: is_digit a0).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 0 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D1: is_digit a1).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 1 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (S2: a2 = 45).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 2 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D3: is_digit a3).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 3 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D4: is_digit a4).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 4 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (S5: a5 = 45).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 5 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D6: is_digit a6).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 6 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D7: is_digit a7).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 7 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D8: is_digit a8).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 8 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D9: is_digit a9).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 9 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      unfold is_digit in *.
      unfold problem_124_spec.
      cbn.
      rewrite S2, S5.
      rewrite !Hdigit by lia.
      split; intro HR.
      * lia.
      * destruct HR as [Hsep2 [Hsep5 [m [d [y [Hm [Hd [Hy [Hmrange Hdrange]]]]]]]]].
        inversion Hm; subst m; clear Hm.
        inversion Hd; subst d; clear Hd.
        match goal with
        | Hdrange : (1 <= ?d <= days_in_month_nat ?m)%nat |- _ =>
            let mm := fresh "mm" in
            remember m as mm;
            destruct mm as [|[|[|[|[|[|[|[|[|[|[|[|[|mm]]]]]]]]]]]]]; simpl in *; zify; lia
        end.
Qed. 

Lemma proof_of_p124_valid_date_return_wit_9 : p124_valid_date_return_wit_9.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. match goal with Hnz : forall k_2 : Z, 0 <= k_2 < _ -> Znth k_2 _ 0 <> 0 |- _ => exact Hnz end.
    + dump_pre_spatial.
      subst len.
      assert (HLen10: Zlength l = 10) by lia.
      rewrite !app_Znth1 in * by lia.
      destruct l as [|a0 l0].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l0 as [|a1 l1].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l1 as [|a2 l2].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l2 as [|a3 l3].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l3 as [|a4 l4].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l4 as [|a5 l5].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l5 as [|a6 l6].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l6 as [|a7 l7].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l7 as [|a8 l8].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l8 as [|a9 l9].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l9 as [|r l10].
      2: { rewrite Zlength_cons in HLen10; pose proof (Zlength_nonneg l10); lia. }
      rewrite Zlength_nil in HLen10.
      cbn in *.
      change (Pos.to_nat 1) with 1%nat in *.
      change (Pos.to_nat 3) with 3%nat in *.
      change (Pos.to_nat 4) with 4%nat in *.
      assert (Hdigit: forall z, 48 <= z <= 57 ->
        nat_of_digit (ascii_of z) = Some (Z.to_nat (z - 48))).
      { intros z Hz.
        assert (z = 48 \/ z = 49 \/ z = 50 \/ z = 51 \/ z = 52 \/
                z = 53 \/ z = 54 \/ z = 55 \/ z = 56 \/ z = 57) as Hzcase by lia.
        repeat (destruct Hzcase as [-> | Hzcase]); try subst z;
          cbv [nat_of_digit ascii_of]; reflexivity. }
      assert (D0: is_digit a0).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 0 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D1: is_digit a1).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 1 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (S2: a2 = 45).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 2 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D3: is_digit a3).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 3 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D4: is_digit a4).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 4 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (S5: a5 = 45).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 5 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D6: is_digit a6).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 6 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D7: is_digit a7).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 7 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D8: is_digit a8).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 8 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D9: is_digit a9).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 9 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      unfold is_digit in *.
      unfold problem_124_spec.
      cbn.
      rewrite S2, S5.
      rewrite !Hdigit by lia.
      split; intro HR.
      * lia.
      * destruct HR as [Hsep2 [Hsep5 [m [d [y [Hm [Hd [Hy [Hmrange Hdrange]]]]]]]]].
        inversion Hm; subst m; clear Hm.
        inversion Hd; subst d; clear Hd.
        match goal with
        | Hdrange : (1 <= ?d <= days_in_month_nat ?m)%nat |- _ =>
            let mm := fresh "mm" in
            remember m as mm;
            destruct mm as [|[|[|[|[|[|[|[|[|[|[|[|[|mm]]]]]]]]]]]]]; simpl in *; zify; lia
        end.
Qed. 

Lemma proof_of_p124_valid_date_return_wit_10 : p124_valid_date_return_wit_10.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. match goal with Hnz : forall k_2 : Z, 0 <= k_2 < _ -> Znth k_2 _ 0 <> 0 |- _ => exact Hnz end.
    + dump_pre_spatial.
      subst len.
      assert (HLen10: Zlength l = 10) by lia.
      rewrite !app_Znth1 in * by lia.
      destruct l as [|a0 l0].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l0 as [|a1 l1].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l1 as [|a2 l2].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l2 as [|a3 l3].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l3 as [|a4 l4].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l4 as [|a5 l5].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l5 as [|a6 l6].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l6 as [|a7 l7].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l7 as [|a8 l8].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l8 as [|a9 l9].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l9 as [|r l10].
      2: { rewrite Zlength_cons in HLen10; pose proof (Zlength_nonneg l10); lia. }
      rewrite Zlength_nil in HLen10.
      cbn in *.
      change (Pos.to_nat 1) with 1%nat in *.
      change (Pos.to_nat 3) with 3%nat in *.
      change (Pos.to_nat 4) with 4%nat in *.
      assert (Hdigit: forall z, 48 <= z <= 57 ->
        nat_of_digit (ascii_of z) = Some (Z.to_nat (z - 48))).
      { intros z Hz.
        assert (z = 48 \/ z = 49 \/ z = 50 \/ z = 51 \/ z = 52 \/
                z = 53 \/ z = 54 \/ z = 55 \/ z = 56 \/ z = 57) as Hzcase by lia.
        repeat (destruct Hzcase as [-> | Hzcase]); try subst z;
          cbv [nat_of_digit ascii_of]; reflexivity. }
      assert (D0: is_digit a0).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 0 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D1: is_digit a1).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 1 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (S2: a2 = 45).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 2 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D3: is_digit a3).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 3 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D4: is_digit a4).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 4 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (S5: a5 = 45).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 5 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D6: is_digit a6).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 6 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D7: is_digit a7).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 7 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D8: is_digit a8).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 8 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D9: is_digit a9).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 9 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      unfold is_digit in *.
      unfold problem_124_spec.
      cbn.
      rewrite S2, S5.
      rewrite !Hdigit by lia.
      split; intro HR.
      * lia.
      * destruct HR as [Hsep2 [Hsep5 [m [d [y [Hm [Hd [Hy [Hmrange Hdrange]]]]]]]]].
        inversion Hm; subst m; clear Hm.
        inversion Hd; subst d; clear Hd.
        match goal with
        | Hdrange : (1 <= ?d <= days_in_month_nat ?m)%nat |- _ =>
            let mm := fresh "mm" in
            remember m as mm;
            destruct mm as [|[|[|[|[|[|[|[|[|[|[|[|[|mm]]]]]]]]]]]]]; simpl in *; zify; lia
        end.
Qed. 

Lemma proof_of_p124_valid_date_return_wit_11 : p124_valid_date_return_wit_11.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. match goal with Hnz : forall k_2 : Z, 0 <= k_2 < _ -> Znth k_2 _ 0 <> 0 |- _ => exact Hnz end.
    + dump_pre_spatial.
      subst len.
      assert (HLen10: Zlength l = 10) by lia.
      rewrite !app_Znth1 in * by lia.
      destruct l as [|a0 l0].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l0 as [|a1 l1].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l1 as [|a2 l2].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l2 as [|a3 l3].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l3 as [|a4 l4].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l4 as [|a5 l5].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l5 as [|a6 l6].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l6 as [|a7 l7].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l7 as [|a8 l8].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l8 as [|a9 l9].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l9 as [|r l10].
      2: { rewrite Zlength_cons in HLen10; pose proof (Zlength_nonneg l10); lia. }
      rewrite Zlength_nil in HLen10.
      cbn in *.
      change (Pos.to_nat 1) with 1%nat in *.
      change (Pos.to_nat 3) with 3%nat in *.
      change (Pos.to_nat 4) with 4%nat in *.
      assert (Hdigit: forall z, 48 <= z <= 57 ->
        nat_of_digit (ascii_of z) = Some (Z.to_nat (z - 48))).
      { intros z Hz.
        assert (z = 48 \/ z = 49 \/ z = 50 \/ z = 51 \/ z = 52 \/
                z = 53 \/ z = 54 \/ z = 55 \/ z = 56 \/ z = 57) as Hzcase by lia.
        repeat (destruct Hzcase as [-> | Hzcase]); try subst z;
          cbv [nat_of_digit ascii_of]; reflexivity. }
      assert (D0: is_digit a0).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 0 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D1: is_digit a1).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 1 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (S2: a2 = 45).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 2 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D3: is_digit a3).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 3 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D4: is_digit a4).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 4 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (S5: a5 = 45).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 5 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D6: is_digit a6).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 6 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D7: is_digit a7).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 7 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D8: is_digit a8).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 8 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D9: is_digit a9).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 9 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      unfold is_digit in *.
      unfold problem_124_spec.
      cbn.
      rewrite S2, S5.
      rewrite !Hdigit by lia.
      split; intro HR.
      * lia.
      * destruct HR as [Hsep2 [Hsep5 [m [d [y [Hm [Hd [Hy [Hmrange Hdrange]]]]]]]]].
        inversion Hm; subst m; clear Hm.
        inversion Hd; subst d; clear Hd.
        match goal with
        | Hdrange : (1 <= ?d <= days_in_month_nat ?m)%nat |- _ =>
            let mm := fresh "mm" in
            remember m as mm;
            destruct mm as [|[|[|[|[|[|[|[|[|[|[|[|[|mm]]]]]]]]]]]]]; simpl in *; zify; lia
        end.
Qed. 

Lemma proof_of_p124_valid_date_return_wit_12 : p124_valid_date_return_wit_12.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. match goal with Hnz : forall k_2 : Z, 0 <= k_2 < _ -> Znth k_2 _ 0 <> 0 |- _ => exact Hnz end.
    + dump_pre_spatial.
      subst len.
      assert (HLen10: Zlength l = 10) by lia.
      rewrite !app_Znth1 in * by lia.
      destruct l as [|a0 l0].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l0 as [|a1 l1].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l1 as [|a2 l2].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l2 as [|a3 l3].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l3 as [|a4 l4].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l4 as [|a5 l5].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l5 as [|a6 l6].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l6 as [|a7 l7].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l7 as [|a8 l8].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l8 as [|a9 l9].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l9 as [|r l10].
      2: { rewrite Zlength_cons in HLen10; pose proof (Zlength_nonneg l10); lia. }
      rewrite Zlength_nil in HLen10.
      cbn in *.
      change (Pos.to_nat 1) with 1%nat in *.
      change (Pos.to_nat 3) with 3%nat in *.
      change (Pos.to_nat 4) with 4%nat in *.
      assert (Hdigit: forall z, 48 <= z <= 57 ->
        nat_of_digit (ascii_of z) = Some (Z.to_nat (z - 48))).
      { intros z Hz.
        assert (z = 48 \/ z = 49 \/ z = 50 \/ z = 51 \/ z = 52 \/
                z = 53 \/ z = 54 \/ z = 55 \/ z = 56 \/ z = 57) as Hzcase by lia.
        repeat (destruct Hzcase as [-> | Hzcase]); try subst z;
          cbv [nat_of_digit ascii_of]; reflexivity. }
      assert (D0: is_digit a0).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 0 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D1: is_digit a1).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 1 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (S2: a2 = 45).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 2 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D3: is_digit a3).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 3 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D4: is_digit a4).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 4 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (S5: a5 = 45).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 5 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D6: is_digit a6).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 6 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D7: is_digit a7).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 7 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D8: is_digit a8).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 8 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D9: is_digit a9).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 9 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      unfold is_digit in *.
      unfold problem_124_spec.
      cbn.
      rewrite S2, S5.
      rewrite !Hdigit by lia.
      split; intro HR.
      * lia.
      * destruct HR as [Hsep2 [Hsep5 [m [d [y [Hm [Hd [Hy [Hmrange Hdrange]]]]]]]]].
        inversion Hm; subst m; clear Hm.
        inversion Hd; subst d; clear Hd.
        match goal with
        | Hdrange : (1 <= ?d <= days_in_month_nat ?m)%nat |- _ =>
            let mm := fresh "mm" in
            remember m as mm;
            destruct mm as [|[|[|[|[|[|[|[|[|[|[|[|[|mm]]]]]]]]]]]]]; simpl in *; zify; lia
        end.
Qed. 

Lemma proof_of_p124_valid_date_return_wit_13 : p124_valid_date_return_wit_13.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. match goal with Hnz : forall k_2 : Z, 0 <= k_2 < _ -> Znth k_2 _ 0 <> 0 |- _ => exact Hnz end.
    + dump_pre_spatial.
      subst len.
      assert (HLen10: Zlength l = 10) by lia.
      rewrite !app_Znth1 in * by lia.
      destruct l as [|a0 l0].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l0 as [|a1 l1].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l1 as [|a2 l2].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l2 as [|a3 l3].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l3 as [|a4 l4].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l4 as [|a5 l5].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l5 as [|a6 l6].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l6 as [|a7 l7].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l7 as [|a8 l8].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l8 as [|a9 l9].
      { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l9 as [|r l10].
      2: { rewrite Zlength_cons in HLen10; pose proof (Zlength_nonneg l10); lia. }
      rewrite Zlength_nil in HLen10.
      cbn in *.
      change (Pos.to_nat 1) with 1%nat in *.
      change (Pos.to_nat 3) with 3%nat in *.
      change (Pos.to_nat 4) with 4%nat in *.
      assert (Hdigit: forall z, 48 <= z <= 57 ->
        nat_of_digit (ascii_of z) = Some (Z.to_nat (z - 48))).
      { intros z Hz.
        assert (z = 48 \/ z = 49 \/ z = 50 \/ z = 51 \/ z = 52 \/
                z = 53 \/ z = 54 \/ z = 55 \/ z = 56 \/ z = 57) as Hzcase by lia.
        repeat (destruct Hzcase as [-> | Hzcase]); try subst z;
          cbv [nat_of_digit ascii_of]; reflexivity. }
      assert (D0: is_digit a0).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 0 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D1: is_digit a1).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 1 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (S2: a2 = 45).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 2 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D3: is_digit a3).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 3 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D4: is_digit a4).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 4 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (S5: a5 = 45).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 5 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D6: is_digit a6).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 6 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D7: is_digit a7).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 7 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D8: is_digit a8).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 8 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      assert (D9: is_digit a9).
      { match goal with Hpref : date_prefix_valid _ _ |- _ =>
          specialize (Hpref 9 ltac:(lia));
          unfold date_char_valid in Hpref; cbn in Hpref; exact Hpref
        end. }
      unfold is_digit in *.
      unfold problem_124_spec.
      cbn.
      rewrite S2, S5.
      rewrite !Hdigit by lia.
      split; intro HR.
      * lia.
      * destruct HR as [Hsep2 [Hsep5 [m [d [y [Hm [Hd [Hy [Hmrange Hdrange]]]]]]]]].
        inversion Hm; subst m; clear Hm.
        inversion Hd; subst d; clear Hd.
        match goal with
        | Hdrange : (1 <= ?d <= days_in_month_nat ?m)%nat |- _ =>
            let mm := fresh "mm" in
            remember m as mm;
            destruct mm as [|[|[|[|[|[|[|[|[|[|[|[|[|mm]]]]]]]]]]]]]; simpl in *; zify; lia
        end.
Qed. 

Lemma proof_of_p124_valid_date_return_wit_14 : p124_valid_date_return_wit_14.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. match goal with Hnz : forall k_2 : Z, 0 <= k_2 < _ -> Znth k_2 _ 0 <> 0 |- _ => exact Hnz end.
    + dump_pre_spatial.
      subst len.
      assert (HLen10: Zlength l = 10) by lia.
      rewrite !app_Znth1 in * by lia.
      destruct l as [|a0 l0]. { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l0 as [|a1 l1]. { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l1 as [|a2 l2]. { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l2 as [|a3 l3]. { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l3 as [|a4 l4]. { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l4 as [|a5 l5]. { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l5 as [|a6 l6]. { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l6 as [|a7 l7]. { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l7 as [|a8 l8]. { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l8 as [|a9 l9]. { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l9 as [|r l10].
      2: { rewrite Zlength_cons in HLen10; pose proof (Zlength_nonneg l10); lia. }
      rewrite Zlength_nil in HLen10.
      unfold ascii_range in H7.
      assert (P0: 0 <= 0 < Zlength (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: nil)) by (rewrite !Zlength_cons, Zlength_nil; lia).
      pose proof (H7 0 P0) as HA0.
      assert (A0: 0 <= a0 < 256) by exact HA0.
      assert (P1: 0 <= 1 < Zlength (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: nil)) by (rewrite !Zlength_cons, Zlength_nil; lia).
      pose proof (H7 1 P1) as HA1.
      assert (A1: 0 <= a1 < 256) by exact HA1.
      assert (P3: 0 <= 3 < Zlength (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: nil)) by (rewrite !Zlength_cons, Zlength_nil; lia).
      pose proof (H7 3 P3) as HA3.
      assert (A3: 0 <= a3 < 256) by exact HA3.
      assert (P4: 0 <= 4 < Zlength (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: nil)) by (rewrite !Zlength_cons, Zlength_nil; lia).
      pose proof (H7 4 P4) as HA4.
      assert (A4: 0 <= a4 < 256) by exact HA4.
      assert (P6: 0 <= 6 < Zlength (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: nil)) by (rewrite !Zlength_cons, Zlength_nil; lia).
      pose proof (H7 6 P6) as HA6.
      assert (A6: 0 <= a6 < 256) by exact HA6.
      assert (P7: 0 <= 7 < Zlength (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: nil)) by (rewrite !Zlength_cons, Zlength_nil; lia).
      pose proof (H7 7 P7) as HA7.
      assert (A7: 0 <= a7 < 256) by exact HA7.
      assert (P8: 0 <= 8 < Zlength (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: nil)) by (rewrite !Zlength_cons, Zlength_nil; lia).
      pose proof (H7 8 P8) as HA8.
      assert (A8: 0 <= a8 < 256) by exact HA8.
      assert (P9: 0 <= 9 < Zlength (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: nil)) by (rewrite !Zlength_cons, Zlength_nil; lia).
      pose proof (H7 9 P9) as HA9.
      assert (A9: 0 <= a9 < 256) by exact HA9.
      cbn in *.
      change (Pos.to_nat 1) with 1%nat in *.
      change (Pos.to_nat 3) with 3%nat in *.
      change (Pos.to_nat 4) with 4%nat in *.
      assert (Hdigit_some_range: forall z n, 0 <= z < 256 ->
        nat_of_digit (ascii_of z) = Some n -> 48 <= z <= 57).
      { intros z n Hz Hsome.
        assert (Hnat: nat_of_ascii (ascii_of z) = Z.to_nat z).
        { unfold ascii_of. rewrite nat_ascii_embedding by lia. reflexivity. }
        remember (ascii_of z) as c.
        destruct c as [b0 b1 b2 b3 b4 b5 b6 b7].
        repeat match goal with b : bool |- _ => destruct b end;
          cbn in *; try discriminate; lia. }
      unfold problem_124_spec.
      cbn.
      split; intro HR.
      * lia.
      * destruct HR as [Hsep2 [Hsep5 [m [d [y [Hm [Hd [Hy [Hmrange Hdrange]]]]]]]]].
        unfold nat_of_2_digits in Hm, Hd.
        destruct (nat_of_digit (ascii_of a0)) eqn:E0; try discriminate.
        destruct (nat_of_digit (ascii_of a1)) eqn:E1; try discriminate.
        inversion Hm; subst m; clear Hm.
        destruct (nat_of_digit (ascii_of a3)) eqn:E3; try discriminate.
        destruct (nat_of_digit (ascii_of a4)) eqn:E4; try discriminate.
        inversion Hd; subst d; clear Hd.
        unfold nat_of_4_digits in Hy.
        destruct (nat_of_digit (ascii_of a6)) eqn:E6; try discriminate.
        destruct (nat_of_digit (ascii_of a7)) eqn:E7; try discriminate.
        destruct (nat_of_digit (ascii_of a8)) eqn:E8; try discriminate.
        destruct (nat_of_digit (ascii_of a9)) eqn:E9; try discriminate.
        inversion Hy; subst y; clear Hy.
        assert (R0: 48 <= a0 <= 57) by (apply (Hdigit_some_range a0 n); [exact A0 | exact E0]).
        assert (R1: 48 <= a1 <= 57) by (apply (Hdigit_some_range a1 n0); [exact A1 | exact E1]).
        assert (R3: 48 <= a3 <= 57) by (apply (Hdigit_some_range a3 n1); [exact A3 | exact E3]).
        assert (R4: 48 <= a4 <= 57) by (apply (Hdigit_some_range a4 n2); [exact A4 | exact E4]).
        assert (R6: 48 <= a6 <= 57) by (apply (Hdigit_some_range a6 n3); [exact A6 | exact E6]).
        assert (R7: 48 <= a7 <= 57) by (apply (Hdigit_some_range a7 n4); [exact A7 | exact E7]).
        assert (R8: 48 <= a8 <= 57) by (apply (Hdigit_some_range a8 n5); [exact A8 | exact E8]).
        assert (R9: 48 <= a9 <= 57) by (apply (Hdigit_some_range a9 n6); [exact A9 | exact E9]).
        assert (i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8 \/ i = 9) as Hicases by lia.
        repeat match goal with Hcase : _ \/ _ |- _ => destruct Hcase as [Hcase | Hcase] end; subst; cbn in *;
        try change (Pos.to_nat 1) with 1%nat in *;
        try change (Pos.to_nat 3) with 3%nat in *;
        try change (Pos.to_nat 4) with 4%nat in *;
        try change (Pos.to_nat 6) with 6%nat in *;
        try change (Pos.to_nat 7) with 7%nat in *;
        try change (Pos.to_nat 8) with 8%nat in *;
        try change (Pos.to_nat 9) with 9%nat in *; cbn in *; lia.
Qed. 

Lemma proof_of_p124_valid_date_return_wit_15 : p124_valid_date_return_wit_15.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. match goal with Hnz : forall k_2 : Z, 0 <= k_2 < _ -> Znth k_2 _ 0 <> 0 |- _ => exact Hnz end.
    + dump_pre_spatial.
      subst len.
      assert (HLen10: Zlength l = 10) by lia.
      rewrite !app_Znth1 in * by lia.
      destruct l as [|a0 l0]. { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l0 as [|a1 l1]. { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l1 as [|a2 l2]. { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l2 as [|a3 l3]. { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l3 as [|a4 l4]. { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l4 as [|a5 l5]. { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l5 as [|a6 l6]. { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l6 as [|a7 l7]. { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l7 as [|a8 l8]. { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l8 as [|a9 l9]. { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l9 as [|r l10].
      2: { rewrite Zlength_cons in HLen10; pose proof (Zlength_nonneg l10); lia. }
      rewrite Zlength_nil in HLen10.
      unfold ascii_range in H8.
      assert (P0: 0 <= 0 < Zlength (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: nil)) by (rewrite !Zlength_cons, Zlength_nil; lia).
      pose proof (H8 0 P0) as HA0.
      assert (A0: 0 <= a0 < 256) by exact HA0.
      assert (P1: 0 <= 1 < Zlength (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: nil)) by (rewrite !Zlength_cons, Zlength_nil; lia).
      pose proof (H8 1 P1) as HA1.
      assert (A1: 0 <= a1 < 256) by exact HA1.
      assert (P3: 0 <= 3 < Zlength (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: nil)) by (rewrite !Zlength_cons, Zlength_nil; lia).
      pose proof (H8 3 P3) as HA3.
      assert (A3: 0 <= a3 < 256) by exact HA3.
      assert (P4: 0 <= 4 < Zlength (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: nil)) by (rewrite !Zlength_cons, Zlength_nil; lia).
      pose proof (H8 4 P4) as HA4.
      assert (A4: 0 <= a4 < 256) by exact HA4.
      assert (P6: 0 <= 6 < Zlength (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: nil)) by (rewrite !Zlength_cons, Zlength_nil; lia).
      pose proof (H8 6 P6) as HA6.
      assert (A6: 0 <= a6 < 256) by exact HA6.
      assert (P7: 0 <= 7 < Zlength (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: nil)) by (rewrite !Zlength_cons, Zlength_nil; lia).
      pose proof (H8 7 P7) as HA7.
      assert (A7: 0 <= a7 < 256) by exact HA7.
      assert (P8: 0 <= 8 < Zlength (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: nil)) by (rewrite !Zlength_cons, Zlength_nil; lia).
      pose proof (H8 8 P8) as HA8.
      assert (A8: 0 <= a8 < 256) by exact HA8.
      assert (P9: 0 <= 9 < Zlength (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: nil)) by (rewrite !Zlength_cons, Zlength_nil; lia).
      pose proof (H8 9 P9) as HA9.
      assert (A9: 0 <= a9 < 256) by exact HA9.
      cbn in *.
      change (Pos.to_nat 1) with 1%nat in *.
      change (Pos.to_nat 3) with 3%nat in *.
      change (Pos.to_nat 4) with 4%nat in *.
      assert (Hdigit_some_range: forall z n, 0 <= z < 256 ->
        nat_of_digit (ascii_of z) = Some n -> 48 <= z <= 57).
      { intros z n Hz Hsome.
        assert (Hnat: nat_of_ascii (ascii_of z) = Z.to_nat z).
        { unfold ascii_of. rewrite nat_ascii_embedding by lia. reflexivity. }
        remember (ascii_of z) as c.
        destruct c as [b0 b1 b2 b3 b4 b5 b6 b7].
        repeat match goal with b : bool |- _ => destruct b end;
          cbn in *; try discriminate; lia. }
      unfold problem_124_spec.
      cbn.
      split; intro HR.
      * lia.
      * destruct HR as [Hsep2 [Hsep5 [m [d [y [Hm [Hd [Hy [Hmrange Hdrange]]]]]]]]].
        unfold nat_of_2_digits in Hm, Hd.
        destruct (nat_of_digit (ascii_of a0)) eqn:E0; try discriminate.
        destruct (nat_of_digit (ascii_of a1)) eqn:E1; try discriminate.
        inversion Hm; subst m; clear Hm.
        destruct (nat_of_digit (ascii_of a3)) eqn:E3; try discriminate.
        destruct (nat_of_digit (ascii_of a4)) eqn:E4; try discriminate.
        inversion Hd; subst d; clear Hd.
        unfold nat_of_4_digits in Hy.
        destruct (nat_of_digit (ascii_of a6)) eqn:E6; try discriminate.
        destruct (nat_of_digit (ascii_of a7)) eqn:E7; try discriminate.
        destruct (nat_of_digit (ascii_of a8)) eqn:E8; try discriminate.
        destruct (nat_of_digit (ascii_of a9)) eqn:E9; try discriminate.
        inversion Hy; subst y; clear Hy.
        assert (R0: 48 <= a0 <= 57) by (apply (Hdigit_some_range a0 n); [exact A0 | exact E0]).
        assert (R1: 48 <= a1 <= 57) by (apply (Hdigit_some_range a1 n0); [exact A1 | exact E1]).
        assert (R3: 48 <= a3 <= 57) by (apply (Hdigit_some_range a3 n1); [exact A3 | exact E3]).
        assert (R4: 48 <= a4 <= 57) by (apply (Hdigit_some_range a4 n2); [exact A4 | exact E4]).
        assert (R6: 48 <= a6 <= 57) by (apply (Hdigit_some_range a6 n3); [exact A6 | exact E6]).
        assert (R7: 48 <= a7 <= 57) by (apply (Hdigit_some_range a7 n4); [exact A7 | exact E7]).
        assert (R8: 48 <= a8 <= 57) by (apply (Hdigit_some_range a8 n5); [exact A8 | exact E8]).
        assert (R9: 48 <= a9 <= 57) by (apply (Hdigit_some_range a9 n6); [exact A9 | exact E9]).
        assert (i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8 \/ i = 9) as Hicases by lia.
        repeat match goal with Hcase : _ \/ _ |- _ => destruct Hcase as [Hcase | Hcase] end; subst; cbn in *;
        try change (Pos.to_nat 1) with 1%nat in *;
        try change (Pos.to_nat 3) with 3%nat in *;
        try change (Pos.to_nat 4) with 4%nat in *;
        try change (Pos.to_nat 6) with 6%nat in *;
        try change (Pos.to_nat 7) with 7%nat in *;
        try change (Pos.to_nat 8) with 8%nat in *;
        try change (Pos.to_nat 9) with 9%nat in *; cbn in *; lia.
Qed. 

Lemma proof_of_p124_valid_date_return_wit_16 : p124_valid_date_return_wit_16.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. match goal with Hnz : forall k_2 : Z, 0 <= k_2 < _ -> Znth k_2 _ 0 <> 0 |- _ => exact Hnz end.
    + dump_pre_spatial.
      subst i len.
      assert (HLen10: Zlength l = 10) by lia.
      rewrite !app_Znth1 in * by lia.
      destruct l as [|a0 l0]. { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l0 as [|a1 l1]. { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l1 as [|a2 l2]. { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l2 as [|a3 l3]. { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l3 as [|a4 l4]. { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l4 as [|a5 l5]. { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l5 as [|a6 l6]. { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l6 as [|a7 l7]. { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l7 as [|a8 l8]. { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l8 as [|a9 l9]. { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l9 as [|r l10].
      2: { rewrite Zlength_cons in HLen10; pose proof (Zlength_nonneg l10); lia. }
      rewrite Zlength_nil in HLen10.
      unfold ascii_range in H7.
      assert (Psep: 0 <= 5 < Zlength (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: nil)) by (rewrite !Zlength_cons, Zlength_nil; lia).
      pose proof (H7 5 Psep) as HAsep.
      assert (Asep: 0 <= a5 < 256) by exact HAsep.
      assert (Hsep_eq: forall z, 0 <= z < 256 -> ascii_of z = "-"%char -> z = 45).
      { intros z Hz Heq.
        apply f_equal with (f := nat_of_ascii) in Heq.
        unfold ascii_of in Heq.
        rewrite nat_ascii_embedding in Heq by lia.
        cbn in Heq; lia. }
      unfold problem_124_spec; cbn.
      split; intro HR.
      * lia.
      * destruct HR as [Hsep2 [Hsep5 HR]].
        assert (a5 = 45) by (apply Hsep_eq; [exact Asep | exact Hsep5]).
        cbn in *; try change (Pos.to_nat 5) with 5%nat in *; cbn in *; lia.
Qed. 

Lemma proof_of_p124_valid_date_return_wit_17 : p124_valid_date_return_wit_17.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. match goal with Hnz : forall k_2 : Z, 0 <= k_2 < _ -> Znth k_2 _ 0 <> 0 |- _ => exact Hnz end.
    + dump_pre_spatial.
      subst i len.
      assert (HLen10: Zlength l = 10) by lia.
      rewrite !app_Znth1 in * by lia.
      destruct l as [|a0 l0]. { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l0 as [|a1 l1]. { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l1 as [|a2 l2]. { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l2 as [|a3 l3]. { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l3 as [|a4 l4]. { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l4 as [|a5 l5]. { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l5 as [|a6 l6]. { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l6 as [|a7 l7]. { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l7 as [|a8 l8]. { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l8 as [|a9 l9]. { rewrite Zlength_nil in HLen10; lia. }
      rewrite Zlength_cons in HLen10.
      destruct l9 as [|r l10].
      2: { rewrite Zlength_cons in HLen10; pose proof (Zlength_nonneg l10); lia. }
      rewrite Zlength_nil in HLen10.
      unfold ascii_range in H6.
      assert (Psep: 0 <= 2 < Zlength (a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: a7 :: a8 :: a9 :: nil)) by (rewrite !Zlength_cons, Zlength_nil; lia).
      pose proof (H6 2 Psep) as HAsep.
      assert (Asep: 0 <= a2 < 256) by exact HAsep.
      assert (Hsep_eq: forall z, 0 <= z < 256 -> ascii_of z = "-"%char -> z = 45).
      { intros z Hz Heq.
        apply f_equal with (f := nat_of_ascii) in Heq.
        unfold ascii_of in Heq.
        rewrite nat_ascii_embedding in Heq by lia.
        cbn in Heq; lia. }
      unfold problem_124_spec; cbn.
      split; intro HR.
      * lia.
      * destruct HR as [Hsep2 [Hsep5 HR]].
        assert (a2 = 45) by (apply Hsep_eq; [exact Asep | exact Hsep2]).
        cbn in *; try change (Pos.to_nat 2) with 2%nat in *; cbn in *; lia.
Qed. 

Lemma proof_of_p124_valid_date_return_wit_18 : p124_valid_date_return_wit_18.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full date_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. match goal with Hnz : forall k_2 : Z, 0 <= k_2 < _ -> Znth k_2 _ 0 <> 0 |- _ => exact Hnz end.
    + dump_pre_spatial.
      assert (Hascii_len_all: forall xs, length (list_ascii_of_string (string_of_list xs)) = length xs).
      { intro xs; induction xs; simpl; [reflexivity | f_equal; exact IHxs]. }
      pose proof (Hascii_len_all l) as Hascii_len.
      unfold problem_124_spec.
      split; intro HR.
      * lia.
      * destruct (list_ascii_of_string (string_of_list l)) as [|c0 t0] eqn:E; try contradiction.
        destruct t0 as [|c1 t1]; try contradiction.
        destruct t1 as [|c2 t2]; try contradiction.
        destruct t2 as [|c3 t3]; try contradiction.
        destruct t3 as [|c4 t4]; try contradiction.
        destruct t4 as [|c5 t5]; try contradiction.
        destruct t5 as [|c6 t6]; try contradiction.
        destruct t6 as [|c7 t7]; try contradiction.
        destruct t7 as [|c8 t8]; try contradiction.
        destruct t8 as [|c9 t9]; try contradiction.
        destruct t9 as [|cextra trest]; try contradiction.
        simpl in Hascii_len.
        rewrite Zlength_correct in *.
        lia.
Qed. 
