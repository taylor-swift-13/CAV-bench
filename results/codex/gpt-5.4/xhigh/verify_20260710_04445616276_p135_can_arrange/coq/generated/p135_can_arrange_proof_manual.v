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
From SimpleC.EE.CAV.verify_20260710_04445616276_p135_can_arrange Require Import p135_can_arrange_goal.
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
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold can_arrange_prefix.
      split.
      * lia.
      * split.
        { lia. }
        split.
        { left. reflexivity. }
        intros j Hj _.
        lia.
Qed.

Lemma proof_of_p135_can_arrange_entail_wit_2_1 : p135_can_arrange_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold can_arrange_prefix, can_arrange_hit.
      split.
      * lia.
      * split.
        { lia. }
        split.
        { right. split; lia. }
        intros j Hj _.
        lia.
Qed.

Lemma proof_of_p135_can_arrange_entail_wit_2_2 : p135_can_arrange_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      match goal with
      | Hinv : can_arrange_prefix _ _ _ |- _ =>
          unfold can_arrange_prefix in Hinv |- *;
          destruct Hinv as [Hrange [Hmaxrange [Hmaxcase Hbound]]]
      end.
      split.
      * lia.
      * split.
        { lia. }
        split.
        { exact Hmaxcase. }
        intros j Hj Hhit.
        assert (j < i \/ j = i) as Hcase by lia.
        destruct Hcase as [Hlt | Heq].
        -- apply Hbound; try lia.
           exact Hhit.
        -- subst j.
           unfold can_arrange_hit in Hhit.
           lia.
Qed.

Lemma proof_of_p135_can_arrange_return_wit_1 : p135_can_arrange_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - dump_pre_spatial.
    assert (Hi_len : i = Zlength input_l) by lia.
    match goal with
    | Hinv : can_arrange_prefix _ _ _ |- _ =>
        unfold can_arrange_prefix in Hinv;
        destruct Hinv as [_ [_ [Hmaxcase Hbound]]]
    end.
    unfold problem_135_spec.
    destruct Hmaxcase as [Hmax_neg | Hmax_hit].
    + left.
      split; [exact Hmax_neg |].
      intros k Hkhit.
      assert (k <= max) as Hkmax.
      { apply Hbound.
        - unfold can_arrange_hit in Hkhit.
          lia.
        - exact Hkhit.
      }
      unfold can_arrange_hit in Hkhit.
      lia.
    + right.
      exists max.
      split.
      * reflexivity.
      * split.
        { exact Hmax_hit. }
        intros j Hjhit.
        apply Hbound.
        -- unfold can_arrange_hit in Hjhit.
           lia.
        -- exact Hjhit.
Qed.
