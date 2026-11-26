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
From SimpleC.EE.CAV.verify_20260626_14165830392_p073_smallest_change Require Import p073_smallest_change_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p073_smallest_change.
Local Open Scope sac.

Lemma proof_of_p073_smallest_change_safety_wit_9 : p073_smallest_change_safety_wit_9.
Proof.
  pre_process.
  entailer!.
  assert (Hidx : 2 * i < Zlength lv) by lia.
  specialize (H5 i H6 Hidx) as [_ Hrange].
  rewrite H9.
  lia.
Qed.

Lemma proof_of_p073_smallest_change_entail_wit_1 : p073_smallest_change_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p073_smallest_change_entail_wit_2 : p073_smallest_change_entail_wit_2.
Proof.
  pre_process.
  assert (Hdiv : i = arr_size_pre / 2).
  {
    apply Z.div_unique with (r := arr_size_pre - 2 * i); lia.
  }
  assert (Hquot : i = arr_size_pre ÷ 2).
  {
    rewrite Z.quot_div_nonneg by lia.
    exact Hdiv.
  }
  entailer!.
  - unfold problem_73_spec.
    rewrite H8.
    rewrite <- H2.
    rewrite <- Hdiv.
    reflexivity.
Qed.

Lemma proof_of_p073_smallest_change_entail_wit_3_1 : p073_smallest_change_entail_wit_3_1.
Proof.
  pre_process.
  assert (Hidx : 2 * i < Zlength lv) by lia.
  pose proof (H5 i H6 Hidx) as [_ Hout_next_range].
  assert (Hstep :
    count_half_mismatches_upto (i + 1) lv =
    count_half_mismatches_upto i lv + 1).
  {
    unfold count_half_mismatches_upto.
    change (i + 1) with (Z.succ i).
    rewrite Z2Nat.inj_succ by lia.
    simpl.
    rewrite Z2Nat.id by lia.
    rewrite H3 in H.
    destruct (Z.eqb_spec (Znth i lv 0) (Znth (Zlength lv - 1 - i) lv 0)); lia.
  }
  entailer!.
Qed.

Lemma proof_of_p073_smallest_change_entail_wit_3_2 : p073_smallest_change_entail_wit_3_2.
Proof.
  pre_process.
  assert (Hstep :
    count_half_mismatches_upto (i + 1) lv =
    count_half_mismatches_upto i lv).
  {
    unfold count_half_mismatches_upto.
    change (i + 1) with (Z.succ i).
    rewrite Z2Nat.inj_succ by lia.
    simpl.
    rewrite Z2Nat.id by lia.
    rewrite H3 in H.
    destruct (Z.eqb_spec (Znth i lv 0) (Znth (Zlength lv - 1 - i) lv 0)); lia.
  }
  entailer!.
Qed.
