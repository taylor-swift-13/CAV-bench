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
From SimpleC.EE.CAV.verify_20260623_183947872_p003_below_zero Require Import p003_below_zero_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p003_below_zero_safety_wit_3 : p003_below_zero_safety_wit_3.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  match goal with
  | Hsum : num = sum (sublist 0 i l),
    Hbounds : forall k : Z,
        0 <= k /\ k < operations_size_pre ->
        INT_MIN <= sum (sublist 0 (k + 1) l) /\
        sum (sublist 0 (k + 1) l) <= INT_MAX
    |- _ =>
      assert (Hnext_bounds :
        INT_MIN <= sum (sublist 0 (i + 1) l) /\
        sum (sublist 0 (i + 1) l) <= INT_MAX)
        by (apply Hbounds; lia);
      assert (Hstep : num + Znth i l 0 = sum (sublist 0 (i + 1) l))
      by (rewrite Hsum;
          rewrite (sublist_split 0 (i + 1) i l) by lia;
          rewrite sum_app;
          rewrite (sublist_single 0 i l) by lia;
          simpl;
          lia)
  end.
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p003_below_zero_entail_wit_1 : p003_below_zero_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p003_below_zero_entail_wit_2 : p003_below_zero_entail_wit_2.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  split_pures.
  split_pure_spatial.
  - cancel (IntArray.full operations_pre operations_size_pre l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      match goal with
      | Hsum : num = sum (sublist 0 i l) |- _ =>
        rewrite Hsum;
        rewrite (sublist_split 0 (i + 1) i l) by lia;
        rewrite sum_app;
        rewrite (sublist_single 0 i l) by lia;
        simpl;
        lia
      end.
Qed.

Lemma proof_of_p003_below_zero_entail_wit_3 : p003_below_zero_entail_wit_3.
Proof.
  pre_process.
  split_pures.
  split_pure_spatial.
  - cancel (IntArray.full operations_pre operations_size_pre l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      intros k_2 [Hk_nonneg Hk_lt].
      destruct (Z_lt_dec k_2 i) as [Hk_before | Hk_not_before].
      * match goal with
        | Hprefix : forall k : Z,
            0 <= k /\ k < i -> 0 <= sum (sublist 0 (k + 1) l)
          |- _ =>
          apply Hprefix;
          lia
        end.
      * assert (k_2 = i) by lia.
        subst k_2.
        match goal with
        | Hnum_nonneg : num >= 0,
          Hsum : num = sum (sublist 0 (i + 1) l)
          |- _ =>
          rewrite <- Hsum;
          lia
        end.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p003_below_zero_return_wit_1 : p003_below_zero_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = operations_size_pre) by lia.
  subst i.
  Left.
  split_pure_spatial.
  - cancel (IntArray.full operations_pre operations_size_pre l).
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      intros k [Hk_nonneg Hk_lt].
      match goal with
      | Hprefix : forall k_4 : Z,
          0 <= k_4 /\ k_4 < operations_size_pre ->
          0 <= sum (sublist 0 (k_4 + 1) l)
        |- _ =>
        apply Hprefix;
        lia
      end.
Qed.
