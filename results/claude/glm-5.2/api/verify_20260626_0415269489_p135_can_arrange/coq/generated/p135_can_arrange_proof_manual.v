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
From SimpleC.EE.CAV.verify_20260626_0415269489_p135_can_arrange Require Import p135_can_arrange_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p135_can_arrange.
Local Open Scope sac.

Lemma proof_of_p135_can_arrange_entail_wit_1 : p135_can_arrange_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold can_arrange_prefix.
      repeat (split; try lia).
Qed.

Lemma proof_of_p135_can_arrange_entail_wit_2_1 : p135_can_arrange_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      match goal with H : can_arrange_prefix i input_l max |- _ =>
        unfold can_arrange_prefix in H;
        destruct H as [Hcp_range [Hcp_max_range [Hcp_max_hit Hcp_max]]] end.
      destruct Hcp_max_range as [Hcp_max_le Hcp_max_lt].
      unfold can_arrange_prefix.
      repeat (split; try lia).
      right. unfold can_arrange_hit.
      repeat (split; try lia; try assumption).
Qed.

Lemma proof_of_p135_can_arrange_entail_wit_2_2 : p135_can_arrange_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      match goal with H : can_arrange_prefix i input_l max |- _ =>
        unfold can_arrange_prefix in H;
        destruct H as [Hcp_range [Hcp_max_range [Hcp_max_hit Hcp_max]]] end.
      destruct Hcp_max_range as [Hcp_max_le Hcp_max_lt].
      unfold can_arrange_prefix.
      repeat (split; try lia).
      * exact Hcp_max_hit.
      * intros j [Hj1 Hj2] Hhit.
        destruct (Z.eq_dec j i) as [Hji | Hji].
        -- subst j.
           unfold can_arrange_hit in Hhit.
           destruct Hhit as [[_ _] Hzi].
           lia.
        -- assert (Hj_lt_i : j < i) by lia.
           assert (Hj_range : 0 <= j /\ j < i) by (split; [exact Hj1 | exact Hj_lt_i]).
           specialize (Hcp_max j Hj_range Hhit).
           lia.
Qed.

Lemma proof_of_p135_can_arrange_return_wit_1 : p135_can_arrange_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - dump_pre_spatial.
    match goal with H : can_arrange_prefix i input_l max |- _ =>
      unfold can_arrange_prefix in H;
      destruct H as [Hcp_range [Hcp_max_range [Hcp_max_hit Hcp_max]]] end.
    destruct Hcp_max_range as [Hcp_max_le Hcp_max_lt].
    unfold problem_135_spec.
    destruct Hcp_max_hit as [Hmax_m1 | Hmax_hit].
    + left. split; [exact Hmax_m1 | ].
      intros k Hk.
      assert (Hk' : can_arrange_hit input_l k) by exact Hk.
      unfold can_arrange_hit in Hk'.
      destruct Hk' as [[Hk1 Hk2] _].
      assert (Hki : 0 <= k /\ k < i) by lia.
      specialize (Hcp_max k Hki Hk).
      lia.
    + right. exists max.
      split; [reflexivity | ].
      split; [exact Hmax_hit | ].
      intros j Hj.
      assert (Hj' : can_arrange_hit input_l j) by exact Hj.
      unfold can_arrange_hit in Hj'.
      destruct Hj' as [[Hj1 Hj2] _].
      assert (Hji : 0 <= j /\ j < i) by lia.
      specialize (Hcp_max j Hji Hj).
      lia.
Qed.

