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
From SimpleC.EE.CAV.verify_20260720_18522915451_p066_digitSum Require Import p066_digitSum_goal.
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
  split_pures.
  - dump_pre_spatial.
    rewrite app_Znth1 by lia.
    rewrite H7.
    assert (Hilt : i < Zlength l) by (rewrite H4; lia).
    destruct (H10 i H2 Hilt) as [_ Hboth].
    lia.
  - dump_pre_spatial.
    rewrite app_Znth1 by lia.
    rewrite H7.
    assert (Hilt : i < Zlength l) by (rewrite H4; lia).
    destruct (H10 i H2 Hilt) as [_ Hboth].
    lia.
Qed.

Lemma proof_of_p066_digitSum_entail_wit_1 : p066_digitSum_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
    solve [entailer!].
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. unfold sum_upper_upto. simpl. reflexivity.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p066_digitSum_entail_wit_2_1 : p066_digitSum_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite app_Znth1 by lia.
      rewrite H7.
      assert (Hstep : sum_upper_upto (i + 1) l = sum_upper_upto i l + (if is_upper (Znth i l 0) then Znth i l 0 else 0)).
      { unfold sum_upper_upto.
        change (firstn (Z.to_nat (i + 1)) l) with (sublist 0 (i + 1) l).
        change (firstn (Z.to_nat i) l) with (sublist 0 i l).
        rewrite (sublist_split 0 (i + 1) i l) by lia.
        rewrite (sublist_single 0 i l) by lia.
        assert (Happ : forall (a b : list Z), sum_upper_list (a ++ b) = sum_upper_list a + sum_upper_list b).
        { induction a; intro b; simpl.
          - lia.
          - rewrite IHa. lia. }
        rewrite Happ.
        simpl.
        lia. }
      rewrite app_Znth1 in H by lia.
      rewrite app_Znth1 in H0 by lia.
      assert (Hupper : is_upper (Znth i l 0) = true).
      { unfold is_upper. apply andb_true_iff. split; apply Z.leb_le; lia. }
      rewrite Hupper in Hstep. simpl in Hstep.
      lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p066_digitSum_entail_wit_2_2 : p066_digitSum_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite H6.
      assert (Hstep : sum_upper_upto (i + 1) l = sum_upper_upto i l + (if is_upper (Znth i l 0) then Znth i l 0 else 0)).
      { unfold sum_upper_upto.
        change (firstn (Z.to_nat (i + 1)) l) with (sublist 0 (i + 1) l).
        change (firstn (Z.to_nat i) l) with (sublist 0 i l).
        rewrite (sublist_split 0 (i + 1) i l) by lia.
        rewrite (sublist_single 0 i l) by lia.
        assert (Happ : forall (a b : list Z), sum_upper_list (a ++ b) = sum_upper_list a + sum_upper_list b).
        { induction a; intro b; simpl.
          - lia.
          - rewrite IHa. lia. }
        rewrite Happ.
        simpl.
        lia. }
      rewrite app_Znth1 in H by lia.
      assert (Hfalse : is_upper (Znth i l 0) = false).
      { unfold is_upper.
        assert (Hf : Z.leb 65 (Znth i l 0) = false) by (apply Z.leb_gt; lia).
        rewrite Hf. reflexivity. }
      rewrite Hfalse in Hstep. simpl in Hstep.
      lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p066_digitSum_entail_wit_2_3 : p066_digitSum_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite H7.
      assert (Hstep : sum_upper_upto (i + 1) l = sum_upper_upto i l + (if is_upper (Znth i l 0) then Znth i l 0 else 0)).
      { unfold sum_upper_upto.
        change (firstn (Z.to_nat (i + 1)) l) with (sublist 0 (i + 1) l).
        change (firstn (Z.to_nat i) l) with (sublist 0 i l).
        rewrite (sublist_split 0 (i + 1) i l) by lia.
        rewrite (sublist_single 0 i l) by lia.
        assert (Happ : forall (a b : list Z), sum_upper_list (a ++ b) = sum_upper_list a + sum_upper_list b).
        { induction a; intro b; simpl.
          - lia.
          - rewrite IHa. lia. }
        rewrite Happ.
        simpl.
        lia. }
      rewrite app_Znth1 in H by lia.
      assert (Hfalse : is_upper (Znth i l 0) = false).
      { unfold is_upper.
        assert (Hf : Z.leb (Znth i l 0) 90 = false) by (apply Z.leb_gt; lia).
        rewrite Hf. rewrite andb_false_r. reflexivity. }
      rewrite Hfalse in Hstep. simpl in Hstep.
      lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p066_digitSum_return_wit_1 : p066_digitSum_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_66_spec.
      rewrite H5.
      assert (Hi : i = len) by lia.
      rewrite Hi.
      unfold sum_upper_upto.
      rewrite firstn_all2 by (rewrite Zlength_correct in H2; lia).
      reflexivity.
Qed.
