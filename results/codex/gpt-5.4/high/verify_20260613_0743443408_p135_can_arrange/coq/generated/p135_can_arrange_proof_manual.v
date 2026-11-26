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
From SimpleC.EE.CAV.verify_20260613_0743443408_p135_can_arrange Require Import p135_can_arrange_goal.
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
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial.
      unfold can_arrange_prefix, can_arrange_hit.
      split.
      * lia.
      * split.
        -- lia.
        -- split.
           ++ left. lia.
           ++ intros j Hj _.
              lia.
Qed.

Lemma proof_of_p135_can_arrange_entail_wit_2_1 : p135_can_arrange_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold can_arrange_prefix, can_arrange_hit in *.
      destruct H5 as ((Hilo & Hihi) & (Hmaxlo & Hmaxhi) & Hmaxcase & Hprev).
      split.
      * lia.
      * split.
        -- lia.
        -- split.
           ++ right. split; lia.
           ++ intros j Hjrange _.
              lia.
Qed.

Lemma proof_of_p135_can_arrange_entail_wit_2_2 : p135_can_arrange_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold can_arrange_prefix, can_arrange_hit in *.
      destruct H5 as ((Hilo & Hihi) & Hmaxrange & Hmaxcase & Hprev).
      split.
      * lia.
      * split.
        -- lia.
        -- split.
           ++ exact Hmaxcase.
           ++ intros j Hjrange Hjhit.
              assert (Hcase : j < i \/ j = i) by lia.
              destruct Hcase as [Hlt | Heq].
              ** apply Hprev; lia.
              ** subst j.
                 destruct Hjhit as [_ Hjhit].
                 lia.
Qed.

Lemma proof_of_p135_can_arrange_return_wit_1 : p135_can_arrange_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - dump_pre_spatial.
    unfold problem_135_spec, can_arrange_prefix, can_arrange_hit in *.
    destruct H4 as ((Hilo & Hihi) & Hmaxrange & Hmaxcase & Hprev).
    assert (Hi : i = Zlength input_l) by lia.
    destruct Hmaxcase as [Hminus | Hhit].
    + left. split; [exact Hminus |].
      intros k Hk.
      destruct Hk as [Hkrange Hkcond].
      assert (k <= max).
      { apply Hprev. rewrite Hi. exact Hkrange. split; assumption. }
      lia.
    + right.
      exists max.
      split; [reflexivity |].
      split; [exact Hhit |].
      intros j Hj.
      destruct Hj as [Hjrange Hjcond].
      apply Hprev.
      * rewrite Hi. exact Hjrange.
      * split; assumption.
Qed.
