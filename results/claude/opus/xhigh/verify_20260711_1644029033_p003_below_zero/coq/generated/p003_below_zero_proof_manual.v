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
From SimpleC.EE.CAV.verify_20260711_1644029033_p003_below_zero Require Import p003_below_zero_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

(* Key running-sum step lemma:
   sum of the first (i+1) elements = sum of the first i elements + element i. *)

Lemma proof_of_p003_below_zero_safety_wit_3 : p003_below_zero_safety_wit_3.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  subst num.
  assert (Hstep : sum (sublist 0 (i + 1) l) = sum (sublist 0 i l) + Znth i l 0).
  { rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite sum_app.
    rewrite (sublist_single 0 i l) by lia.
    simpl. lia. }
  assert (Hbound : INT_MIN <= sum (sublist 0 (i + 1) l) /\
                   sum (sublist 0 (i + 1) l) <= INT_MAX).
  { match goal with
    | H : forall k : Z, _ -> INT_MIN <= _ /\ _ <= INT_MAX |- _ => apply H; lia
    end. }
  split_pures.
  - dump_pre_spatial. rewrite <- Hstep. lia.
  - dump_pre_spatial. rewrite <- Hstep. lia.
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
  subst num.
  assert (Hstep : sum (sublist 0 (i + 1) l) = sum (sublist 0 i l) + Znth i l 0).
  { rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite sum_app.
    rewrite (sublist_single 0 i l) by lia.
    simpl. lia. }
  split_pure_spatial.
  - cancel (IntArray.full operations_pre operations_size_pre l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite Hstep. lia.
    + dump_pre_spatial. intros k Hk.
      destruct (Z.eq_dec k i) as [Hki | Hki].
      * subst k. rewrite Hstep. lia.
      * match goal with
        | H : forall k0 : Z, _ -> 0 <= sum _ |- _ => apply H
        end.
        lia.
    + dump_pre_spatial.
      match goal with
      | H : forall k : Z, _ -> INT_MIN <= _ /\ _ <= INT_MAX |- _ => exact H
      end.
Qed.

Lemma proof_of_p003_below_zero_return_wit_1 : p003_below_zero_return_wit_1.
Proof.
  pre_process.
  Left.
  split_pure_spatial.
  - cancel (IntArray.full operations_pre operations_size_pre l).
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. intros k Hk.
      match goal with
      | H : forall k0 : Z, _ -> 0 <= sum _ |- _ => apply H
      end.
      lia.
Qed.

Lemma proof_of_p003_below_zero_return_wit_2 : p003_below_zero_return_wit_2.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  subst num.
  assert (Hstep : sum (sublist 0 (i + 1) l) = sum (sublist 0 i l) + Znth i l 0).
  { rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite sum_app.
    rewrite (sublist_single 0 i l) by lia.
    simpl. lia. }
  Right.
  Exists i.
  split_pure_spatial.
  - cancel (IntArray.full operations_pre operations_size_pre l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite Hstep. lia.
Qed.
