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
From SimpleC.EE.CAV.proof_20260625_1038262206_p135_can_arrange Require Import p135_can_arrange_goal.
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
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial.
      unfold can_arrange_prefix, can_arrange_hit.
      split.
      * lia.
      * split.
        { lia. }
        split.
        { left. lia. }
        intros j Hj Hhit.
        lia.
Qed.

Lemma proof_of_p135_can_arrange_entail_wit_2_1 : p135_can_arrange_entail_wit_2_1.
Proof.
  pre_process.
  unfold can_arrange_prefix, can_arrange_hit in *.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      destruct H7 as [HiRange [HmaxRange [HmaxCase Hforall]]].
      split.
      * lia.
      * split.
        { lia. }
        split.
        { right. split; lia. }
        intros j Hj Hhit.
        assert (Hji : j < i \/ j = i) by lia.
        destruct Hji as [Hlt | Heq].
        { specialize (Hforall j (conj (proj1 Hj) Hlt) Hhit). lia. }
        { lia. }
Qed.

Lemma proof_of_p135_can_arrange_entail_wit_2_2 : p135_can_arrange_entail_wit_2_2.
Proof.
  pre_process.
  unfold can_arrange_prefix, can_arrange_hit in *.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      destruct H7 as [HiRange [HmaxRange [HmaxCase Hforall]]].
      split.
      * lia.
      * split.
        { lia. }
        split.
        { exact HmaxCase. }
        intros j Hj Hhit.
        assert (Hji : j < i \/ j = i) by lia.
        destruct Hji as [Hlt | Heq].
        { apply (Hforall j (conj (proj1 Hj) Hlt) Hhit). }
        { subst j. lia. }
Qed.

Lemma proof_of_p135_can_arrange_return_wit_1 : p135_can_arrange_return_wit_1.
Proof.
  pre_process.
  unfold can_arrange_prefix, can_arrange_hit, problem_135_spec in *.
  assert (i = Zlength input_l) by lia.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - dump_pre_spatial.
    destruct H6 as [_ [Hmaxrange [Hmaxcase Hprefix]]].
    destruct Hmaxcase as [Hmaxnone | Hmaxhit].
    + left. split; [exact Hmaxnone |].
      intros k Hhit.
      destruct Hhit as [Hk0 Hkhit].
      assert (k < i) by lia.
      specialize (Hprefix k (conj (proj1 Hk0) H6)).
      specialize (Hprefix (conj Hk0 Hkhit)).
      lia.
    + right.
      exists max.
      split; [reflexivity |].
      split; [exact Hmaxhit |].
      intros j Hj.
      destruct Hj as [Hjrange Hjhit].
      assert (Hji : 0 <= j < i).
      { rewrite H7. exact Hjrange. }
      specialize (Hprefix j Hji (conj Hjrange Hjhit)).
      lia.
Qed.
