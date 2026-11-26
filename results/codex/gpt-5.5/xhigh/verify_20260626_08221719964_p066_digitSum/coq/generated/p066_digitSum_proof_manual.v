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
From SimpleC.EE.CAV.verify_20260626_08221719964_p066_digitSum Require Import p066_digitSum_goal.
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
    match goal with
    | Hrange : digit_sum_int_range l,
      Hsum : sum = sum_upper_upto i l |- _ =>
        destruct (Hrange i ltac:(lia) ltac:(lia)) as [_ Hbound];
        rewrite Hsum;
        lia
    end.
  - dump_pre_spatial.
    rewrite app_Znth1 by lia.
    match goal with
    | Hrange : digit_sum_int_range l,
      Hsum : sum = sum_upper_upto i l |- _ =>
        destruct (Hrange i ltac:(lia) ltac:(lia)) as [_ Hbound];
        rewrite Hsum;
        lia
    end.
Qed. 

Lemma proof_of_p066_digitSum_entail_wit_1 : p066_digitSum_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. unfold sum_upper_upto. simpl. reflexivity.
Qed. 

Lemma proof_of_p066_digitSum_entail_wit_2_1 : p066_digitSum_entail_wit_2_1.
Proof.
  pre_process.
  assert (Hznth_app : Znth i (l ++ 0 :: nil) 0 = Znth i l 0).
  { rewrite app_Znth1 by lia. reflexivity. }
  rewrite Hznth_app in *.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Hupper : is_upper (Znth i l 0) = true).
      {
        unfold is_upper.
        apply andb_true_intro.
        split; apply Z.leb_le; lia.
      }
      assert (Hstep :
        sum_upper_upto (i + 1) l =
        sum_upper_upto i l + Znth i l 0).
      {
        unfold sum_upper_upto.
        assert (Hsum_app_single : forall xs x,
          sum_upper_list (xs ++ (x :: nil)) =
          sum_upper_list xs + (if is_upper x then x else 0)).
        {
          induction xs as [|a xs IH]; intros x; simpl.
          - lia.
          - rewrite IH. lia.
        }
        assert (Hfirstn :
          firstn (Z.to_nat (i + 1)) l =
          firstn (Z.to_nat i) l ++ (Znth i l 0 :: nil)).
        {
          rewrite (firstn_skipSn 0 (Z.to_nat i) l) at 1.
          - rewrite firstn_app.
            rewrite firstn_all2.
            + rewrite length_firstn.
              replace (Z.to_nat (i + 1) -
                       Nat.min (Z.to_nat i) (length l))%nat with 1%nat
                by (rewrite Zlength_correct in *; lia).
              simpl.
              unfold Znth.
              reflexivity.
            + rewrite length_firstn.
              rewrite Zlength_correct in *.
              lia.
          - rewrite Zlength_correct in *.
            lia.
        }
        rewrite Hfirstn.
        rewrite Hsum_app_single.
        rewrite Hupper.
        lia.
      }
      rewrite Hstep.
      lia.
Qed. 

Lemma proof_of_p066_digitSum_entail_wit_2_2 : p066_digitSum_entail_wit_2_2.
Proof.
  pre_process.
  assert (Hznth_app : Znth i (l ++ 0 :: nil) 0 = Znth i l 0).
  { rewrite app_Znth1 by lia. reflexivity. }
  rewrite Hznth_app in *.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Hupper_false : is_upper (Znth i l 0) = false).
      {
        unfold is_upper.
        apply andb_false_intro1.
        apply Z.leb_gt.
        lia.
      }
      assert (Hstutter :
        sum_upper_upto (i + 1) l = sum_upper_upto i l).
      {
        unfold sum_upper_upto.
        assert (Hsum_app_single : forall xs x,
          sum_upper_list (xs ++ (x :: nil)) =
          sum_upper_list xs + (if is_upper x then x else 0)).
        {
          induction xs as [|a xs IH]; intros x; simpl.
          - lia.
          - rewrite IH. lia.
        }
        assert (Hfirstn :
          firstn (Z.to_nat (i + 1)) l =
          firstn (Z.to_nat i) l ++ (Znth i l 0 :: nil)).
        {
          rewrite (firstn_skipSn 0 (Z.to_nat i) l) at 1.
          - rewrite firstn_app.
            rewrite firstn_all2.
            + rewrite length_firstn.
              replace (Z.to_nat (i + 1) -
                       Nat.min (Z.to_nat i) (length l))%nat with 1%nat
                by (rewrite Zlength_correct in *; lia).
              simpl.
              unfold Znth.
              reflexivity.
            + rewrite length_firstn.
              rewrite Zlength_correct in *.
              lia.
          - rewrite Zlength_correct in *.
            lia.
        }
        rewrite Hfirstn.
        rewrite Hsum_app_single.
        rewrite Hupper_false.
        lia.
      }
      rewrite Hstutter.
      assumption.
Qed. 

Lemma proof_of_p066_digitSum_entail_wit_2_3 : p066_digitSum_entail_wit_2_3.
Proof.
  pre_process.
  assert (Hznth_app : Znth i (l ++ 0 :: nil) 0 = Znth i l 0).
  { rewrite app_Znth1 by lia. reflexivity. }
  rewrite Hznth_app in *.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Hupper_false : is_upper (Znth i l 0) = false).
      {
        unfold is_upper.
        apply andb_false_intro2.
        apply Z.leb_gt.
        lia.
      }
      assert (Hstutter :
        sum_upper_upto (i + 1) l = sum_upper_upto i l).
      {
        unfold sum_upper_upto.
        assert (Hsum_app_single : forall xs x,
          sum_upper_list (xs ++ (x :: nil)) =
          sum_upper_list xs + (if is_upper x then x else 0)).
        {
          induction xs as [|a xs IH]; intros x; simpl.
          - lia.
          - rewrite IH. lia.
        }
        assert (Hfirstn :
          firstn (Z.to_nat (i + 1)) l =
          firstn (Z.to_nat i) l ++ (Znth i l 0 :: nil)).
        {
          rewrite (firstn_skipSn 0 (Z.to_nat i) l) at 1.
          - rewrite firstn_app.
            rewrite firstn_all2.
            + rewrite length_firstn.
              replace (Z.to_nat (i + 1) -
                       Nat.min (Z.to_nat i) (length l))%nat with 1%nat
                by (rewrite Zlength_correct in *; lia).
              simpl.
              unfold Znth.
              reflexivity.
            + rewrite length_firstn.
              rewrite Zlength_correct in *.
              lia.
          - rewrite Zlength_correct in *.
            lia.
        }
        rewrite Hfirstn.
        rewrite Hsum_app_single.
        rewrite Hupper_false.
        lia.
      }
      rewrite Hstutter.
      assumption.
Qed. 

Lemma proof_of_p066_digitSum_return_wit_1 : p066_digitSum_return_wit_1.
Proof.
  pre_process.
  assert (Hi_eq : i = len) by lia.
  subst i.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold problem_66_spec.
      rewrite H9.
      unfold sum_upper_upto.
      assert (Hnatlen : Z.to_nat len = length l).
      {
        rewrite <- H2.
        rewrite Zlength_correct.
        apply Nat2Z.id.
      }
      rewrite Hnatlen.
      rewrite firstn_all.
      reflexivity.
Qed. 
