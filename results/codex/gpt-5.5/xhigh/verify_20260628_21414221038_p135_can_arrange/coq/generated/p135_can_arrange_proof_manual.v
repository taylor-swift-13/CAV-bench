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
From SimpleC.EE.CAV.verify_20260628_21414221038_p135_can_arrange Require Import p135_can_arrange_goal.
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
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial.
      unfold can_arrange_prefix, can_arrange_hit.
      repeat split; try lia.
Qed.

Lemma proof_of_p135_can_arrange_entail_wit_3_1 : p135_can_arrange_entail_wit_3_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial.
      unfold can_arrange_prefix, can_arrange_hit in *.
      destruct H6 as [Hi_range [Hmax_range [Hmax_hit Hprefix]]].
      repeat split; try lia.
Qed.

Lemma proof_of_p135_can_arrange_entail_wit_3_2 : p135_can_arrange_entail_wit_3_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial.
      unfold can_arrange_prefix, can_arrange_hit in *.
      destruct H6 as [Hi_range [Hmax_range [Hmax_hit Hprefix]]].
      repeat split; try lia.
      intros j Hj Hhit.
      destruct (Z_lt_ge_dec j i) as [Hji | Hji].
      * apply Hprefix; try lia; exact Hhit.
      * destruct Hhit as [Hj_range Hj_val].
        assert (j = i) by lia.
        subst j.
        lia.
Qed.

Lemma proof_of_p135_can_arrange_return_wit_1 : p135_can_arrange_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - dump_pre_spatial.
    unfold problem_135_spec, can_arrange_prefix, can_arrange_hit in *.
    destruct H6 as [Hi_range [Hmax_range [Hmax_hit Hprefix]]].
    assert (Hi_end : i = Zlength input_l) by lia.
    subst i.
    destruct Hmax_hit as [Hmax_neg | Hmax_hit].
    + left.
      split; [exact Hmax_neg |].
      intros k Hhit.
      destruct Hhit as [Hk_range Hk_val].
      pose proof (Hprefix k Hk_range (conj Hk_range Hk_val)) as Hle.
      lia.
    + right.
      exists max.
      split; [reflexivity |].
      split; [exact Hmax_hit |].
      intros j Hhit.
      destruct Hhit as [Hj_range Hj_val].
      apply Hprefix; [exact Hj_range | exact (conj Hj_range Hj_val)].
Qed.
