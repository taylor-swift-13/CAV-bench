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
From SimpleC.EE.CAV.verify_20260618_00194615902_p067_fruit_distribution Require Import p067_fruit_distribution_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p067_fruit_distribution.
Local Open Scope sac.

Lemma proof_of_p067_fruit_distribution_safety_wit_12 : p067_fruit_distribution_safety_wit_12.
Proof.
  pre_process.
  assert (Hdigit : is_digit (Znth i l 0)).
  { unfold is_digit. lia. }
  lazymatch goal with
  | Hsafe : fruit_state_safe _ |- _ =>
      unfold fruit_state_safe in Hsafe;
      destruct Hsafe as [_ Hsafe];
      assert (Hi : 0 <= i < Zlength l) by lia;
      specialize (Hsafe i Hi Hdigit);
      assert (Hcur_eq : fruit_cur_prefix i l = cur) by lia;
      rewrite Hcur_eq in Hsafe;
      destruct Hsafe as [Hneg | Hrange]
  end.
  - lia.
  - unfold int_cur_mul10_bound, int_max, int_min in *.
    split.
    + unfold CRules.coq_prop, coq_prop in *. simpl in *. lia.
    + unfold CRules.coq_prop, coq_prop in *. simpl in *. lia.
Qed.

Lemma proof_of_p067_fruit_distribution_safety_wit_14 : p067_fruit_distribution_safety_wit_14.
Proof.
  pre_process.
  assert (Hdigit : is_digit (Znth i l 0)).
  { unfold is_digit. lia. }
  lazymatch goal with
  | Hsafe : fruit_state_safe _ |- _ =>
      unfold fruit_state_safe in Hsafe;
      destruct Hsafe as [_ Hsafe];
      assert (Hi : 0 <= i < Zlength l) by lia;
      specialize (Hsafe i Hi Hdigit);
      assert (Hcur_eq : fruit_cur_prefix i l = cur) by lia;
      rewrite Hcur_eq in Hsafe;
      destruct Hsafe as [Hneg | Hrange]
  end.
  - lia.
  - unfold int_cur_mul10_bound, int_max, int_min in *.
    split.
    + unfold CRules.coq_prop, coq_prop in *. simpl in *. lia.
    + unfold CRules.coq_prop, coq_prop in *. simpl in *. lia.
Qed.

Lemma proof_of_p067_fruit_distribution_safety_wit_65 : p067_fruit_distribution_safety_wit_65.
Proof.
  pre_process.
  assert (Hi_eq : i = len) by lia.
  lazymatch goal with
  | Hsafe : fruit_output_safe l total_pre |- _ =>
      unfold fruit_output_safe, fruit_output, fruit_final_num1, fruit_final_num2,
        fruit_flush_num1, fruit_flush_num2 in Hsafe;
      lazymatch goal with
      | Hzlen : Zlength l = len |- _ => rewrite Hzlen in Hsafe
      end;
      rewrite Hi_eq in *;
      lazymatch goal with
      | Hn1 : num1 = fruit_num1_prefix len l |- _ => rewrite <- Hn1 in Hsafe
      end;
      lazymatch goal with
      | Hn2 : num2 = fruit_num2_prefix len l |- _ => rewrite <- Hn2 in Hsafe
      end;
      lazymatch goal with
      | Hcur : cur = fruit_cur_prefix len l |- _ => rewrite <- Hcur in Hsafe
      end
  end.
  apply split_pure_and_spatial_goals.
  - apply derivable1s_coq_prop_r. destruct H13, H18. lia.
  - apply derivable1s_coq_prop_r. destruct H13, H18. lia.
Qed.

Lemma proof_of_p067_fruit_distribution_safety_wit_66 : p067_fruit_distribution_safety_wit_66.
Proof.
  pre_process.
  assert (Hi_eq : i = len) by lia.
  lazymatch goal with
  | Hsafe : fruit_output_safe l total_pre |- _ =>
      unfold fruit_output_safe, fruit_output, fruit_final_num1, fruit_final_num2,
        fruit_flush_num1, fruit_flush_num2 in Hsafe;
      lazymatch goal with
      | Hzlen : Zlength l = len |- _ => rewrite Hzlen in Hsafe
      end;
      rewrite Hi_eq in *;
      lazymatch goal with
      | Hn1 : num1 = fruit_num1_prefix len l |- _ => rewrite <- Hn1 in Hsafe
      end;
      lazymatch goal with
      | Hn2 : num2 = fruit_num2_prefix len l |- _ => rewrite <- Hn2 in Hsafe
      end;
      lazymatch goal with
      | Hcur : cur = fruit_cur_prefix len l |- _ => rewrite <- Hcur in Hsafe
      end
  end.
  unfold CRules.derivable1, CRules.andp, CRules.coq_prop, coq_prop in *. simpl in *.
  intros. destruct H15. split; lia.
Qed.

Lemma proof_of_p067_fruit_distribution_safety_wit_67 : p067_fruit_distribution_safety_wit_67.
Proof.
  pre_process.
  assert (Hi_eq : i = len) by lia.
  lazymatch goal with
  | Hsafe : fruit_output_safe l total_pre |- _ =>
      unfold fruit_output_safe, fruit_output, fruit_final_num1, fruit_final_num2,
        fruit_flush_num1, fruit_flush_num2 in Hsafe;
      lazymatch goal with
      | Hzlen : Zlength l = len |- _ => rewrite Hzlen in Hsafe
      end;
      rewrite Hi_eq in *;
      lazymatch goal with
      | Hn1 : num1 = fruit_num1_prefix len l |- _ => rewrite <- Hn1 in Hsafe
      end;
      lazymatch goal with
      | Hn2 : num2 = fruit_num2_prefix len l |- _ => rewrite <- Hn2 in Hsafe
      end;
      lazymatch goal with
      | Hcur : cur = fruit_cur_prefix len l |- _ => rewrite <- Hcur in Hsafe
      end
  end.
  unfold CRules.derivable1, CRules.andp, CRules.coq_prop, coq_prop in *. simpl in *.
  intros. destruct H15. split; lia.
Qed.

Lemma proof_of_p067_fruit_distribution_safety_wit_68 : p067_fruit_distribution_safety_wit_68.
Proof.
  pre_process.
  assert (Hi_eq : i = len) by lia.
  lazymatch goal with
  | Hsafe : fruit_output_safe l total_pre |- _ =>
      unfold fruit_output_safe, fruit_output, fruit_final_num1, fruit_final_num2,
        fruit_flush_num1, fruit_flush_num2 in Hsafe;
      lazymatch goal with
      | Hzlen : Zlength l = len |- _ => rewrite Hzlen in Hsafe
      end;
      rewrite Hi_eq in *;
      lazymatch goal with
      | Hn1 : num1 = fruit_num1_prefix len l |- _ => rewrite <- Hn1 in Hsafe
      end;
      lazymatch goal with
      | Hn2 : num2 = fruit_num2_prefix len l |- _ => rewrite <- Hn2 in Hsafe
      end;
      lazymatch goal with
      | Hcur : cur = fruit_cur_prefix len l |- _ => rewrite <- Hcur in Hsafe
      end
  end.
  unfold CRules.derivable1, CRules.andp, CRules.coq_prop, coq_prop in *. simpl in *.
  intros. destruct H14. split; lia.
Qed.
