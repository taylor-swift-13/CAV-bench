Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Lia.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260704_16235910640_p066_digitSum Require Import p066_digitSum_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p066_digitSum.
Local Open Scope sac.

Lemma proof_of_p066_digitSum_safety_wit_5 : p066_digitSum_safety_wit_5.
Proof.
  pre_process.
  assert (Hidx : 0 <= i < Zlength l) by (rewrite H4; lia).
  assert (Hi_lt : i < Zlength l) by exact (proj2 Hidx).
  rewrite (app_Znth1 0 l (0 :: nil) i) by exact Hidx.
  pose proof (H7 i H9 Hi_lt) as Hbound.
  destruct Hbound as [_ Hbound].
  split_pures.
  - dump_pre_spatial. rewrite H11. lia.
  - dump_pre_spatial. rewrite H11. lia.
Qed.

Lemma proof_of_p066_digitSum_entail_wit_1 : p066_digitSum_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
    cancel (&("n") # Int |-> len).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial.
      unfold sum_upper_upto.
      simpl.
      reflexivity.
Qed.

Lemma proof_of_p066_digitSum_entail_wit_2_1 : p066_digitSum_entail_wit_2_1.
Proof.
  pre_process.
  assert (Hsum_app :
    forall xs x,
      sum_upper_list (xs ++ x :: nil) =
      sum_upper_list xs + (if is_upper x then x else 0)).
  {
    intros xs x.
    induction xs as [| a xs IH]; simpl.
    - lia.
    - rewrite IH. lia.
  }
  assert (Hidx : 0 <= i < Zlength l) by (rewrite H4; lia).
  assert (Hnat : (0 <= Z.to_nat i < length l)%nat) by (rewrite Zlength_correct in Hidx; lia).
  assert (
    Hstep :
      sum_upper_upto (i + 1) l =
      sum_upper_upto i l + (if is_upper (Znth i l 0) then Znth i l 0 else 0)).
  {
    unfold sum_upper_upto.
    rewrite Z2Nat.inj_add by lia.
    simpl.
    change (Pos.to_nat 1) with 1%nat.
    pose proof (@sublist_one_ele' Z 0 (Z.to_nat i) l Hnat) as Hsub.
    unfold Nsublist in Hsub.
    simpl in Hsub.
    rewrite Hsub.
    rewrite Hsum_app.
    unfold Znth.
    reflexivity.
  }
  assert (Hcur : Znth i (l ++ 0 :: nil) 0 = Znth i l 0) by (apply app_Znth1; exact Hidx).
  rewrite Hcur in H.
  rewrite Hcur in H0.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite H11.
      rewrite Hstep.
      assert (Hlo : Z.leb 65 (Znth i l 0) = true) by (apply Z.leb_le; lia).
      assert (Hhi : Z.leb (Znth i l 0) 90 = true) by (apply Z.leb_le; lia).
      unfold is_upper.
      rewrite Hlo, Hhi.
      simpl.
      lia.
Qed.

Lemma proof_of_p066_digitSum_entail_wit_2_2 : p066_digitSum_entail_wit_2_2.
Proof.
  pre_process.
  assert (Hsum_app :
    forall xs x,
      sum_upper_list (xs ++ x :: nil) =
      sum_upper_list xs + (if is_upper x then x else 0)).
  {
    intros xs x.
    induction xs as [| a xs IH]; simpl.
    - lia.
    - rewrite IH. lia.
  }
  assert (Hidx : 0 <= i < Zlength l) by (rewrite H3; lia).
  assert (Hnat : (0 <= Z.to_nat i < length l)%nat) by (rewrite Zlength_correct in Hidx; lia).
  assert (
    Hstep :
      sum_upper_upto (i + 1) l =
      sum_upper_upto i l + (if is_upper (Znth i l 0) then Znth i l 0 else 0)).
  {
    unfold sum_upper_upto.
    rewrite Z2Nat.inj_add by lia.
    simpl.
    change (Pos.to_nat 1) with 1%nat.
    pose proof (@sublist_one_ele' Z 0 (Z.to_nat i) l Hnat) as Hsub.
    unfold Nsublist in Hsub.
    simpl in Hsub.
    rewrite Hsub.
    rewrite Hsum_app.
    unfold Znth.
    reflexivity.
  }
  assert (Hcur : Znth i (l ++ 0 :: nil) 0 = Znth i l 0) by (apply app_Znth1; exact Hidx).
  rewrite Hcur in H.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite H10.
      rewrite Hstep.
      assert (Hlt65 : Z.leb 65 (Znth i l 0) = false) by (apply Z.leb_gt; lia).
      unfold is_upper.
      rewrite Hlt65.
      simpl.
      lia.
Qed.

Lemma proof_of_p066_digitSum_entail_wit_2_3 : p066_digitSum_entail_wit_2_3.
Proof.
  pre_process.
  assert (Hsum_app :
    forall xs x,
      sum_upper_list (xs ++ x :: nil) =
      sum_upper_list xs + (if is_upper x then x else 0)).
  {
    intros xs x.
    induction xs as [| a xs IH]; simpl.
    - lia.
    - rewrite IH. lia.
  }
  assert (Hidx : 0 <= i < Zlength l) by (rewrite H4; lia).
  assert (Hnat : (0 <= Z.to_nat i < length l)%nat) by (rewrite Zlength_correct in Hidx; lia).
  assert (
    Hstep :
      sum_upper_upto (i + 1) l =
      sum_upper_upto i l + (if is_upper (Znth i l 0) then Znth i l 0 else 0)).
  {
    unfold sum_upper_upto.
    rewrite Z2Nat.inj_add by lia.
    simpl.
    change (Pos.to_nat 1) with 1%nat.
    pose proof (@sublist_one_ele' Z 0 (Z.to_nat i) l Hnat) as Hsub.
    unfold Nsublist in Hsub.
    simpl in Hsub.
    rewrite Hsub.
    rewrite Hsum_app.
    unfold Znth.
    reflexivity.
  }
  assert (Hcur : Znth i (l ++ 0 :: nil) 0 = Znth i l 0) by (apply app_Znth1; exact Hidx).
  rewrite Hcur in H.
  rewrite Hcur in H0.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite H11.
      rewrite Hstep.
      assert (Hlo : Z.leb 65 (Znth i l 0) = true) by (apply Z.leb_le; lia).
      assert (Hgt90 : Z.leb (Znth i l 0) 90 = false) by (apply Z.leb_gt; lia).
      unfold is_upper.
      rewrite Hlo, Hgt90.
      simpl.
      lia.
Qed.

Lemma proof_of_p066_digitSum_return_wit_1 : p066_digitSum_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial.
      unfold problem_66_spec.
      assert (Hi : i = len) by lia.
      subst i.
      rewrite H9.
      unfold sum_upper_upto.
      rewrite Zlength_correct in H2.
      rewrite <- H2.
      rewrite Nat2Z.id.
      rewrite firstn_all2 by lia.
      reflexivity.
Qed.
