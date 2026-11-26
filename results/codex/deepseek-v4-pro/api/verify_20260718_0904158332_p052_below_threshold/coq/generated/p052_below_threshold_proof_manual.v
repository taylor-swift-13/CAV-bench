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
From SimpleC.EE.CAV.verify_20260718_0904158332_p052_below_threshold Require Import p052_below_threshold_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p052_below_threshold.
Local Open Scope sac.

Lemma proof_of_p052_below_threshold_entail_wit_2 : p052_below_threshold_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      intros j Hj.
      destruct Hj as [Hj0 Hj1].
      destruct (Z_lt_ge_dec j i).
      * apply H3. lia.
      * assert (j = i) by lia. subst j. exact H.
Qed.

Lemma proof_of_p052_below_threshold_return_wit_1 : p052_below_threshold_return_wit_1.
Proof.
  intros t_pre l_size_pre l_pre input_l i.
  repeat (split_pure_spatial || split_pures).
  assert (Hsub : (“ i >= l_size_pre ” && “ 0 <= i ” && “ i <= l_size_pre ” &&
    “ forall j : Z, 0 <= j < i -> Znth j input_l 0 < t_pre ” &&
    IntArray.full l_pre l_size_pre input_l)
    |-- (“ 1 <> 0 ” && “ problem_52_spec input_l t_pre true ” &&
    IntArray.full l_pre l_size_pre input_l)).
  {
    repeat (split_pure_spatial || split_pures).
    - Intros_p Hge. Intros_p Hle0. Intros_p Hle1. Intros_p Hall.
      cancel.
    - Intros_p Hge. Intros_p Hle0. Intros_p Hle1. Intros_p Hall.
      dump_pre_spatial.
      prop_apply IntArray.full_Zlength.
      Intros_p Hlen.
      assert (Hi : i = l_size_pre) by lia.
      subst i.
      unfold problem_52_spec.
      split.
      + intros H. exact H.
      + intros _. intros k Hk.
        rewrite Hlen in Hk.
        apply Hall. lia.
  }
  apply (derivable1_trans _ _ _ Hsub).
  apply derivable1_orp_intros2.
Qed.

Lemma proof_of_p052_below_threshold_return_wit_2 : p052_below_threshold_return_wit_2.
Proof.
  intros t_pre l_size_pre l_pre input_l i.
  repeat (split_pure_spatial || split_pures).
  assert (Hsub : (“ i >= l_size_pre ” && “ 0 <= i ” && “ i <= l_size_pre ” &&
    “ forall j : Z, 0 <= j < i -> Znth j input_l 0 < t_pre ” &&
    IntArray.full l_pre l_size_pre input_l)
    |-- (“ 0 = 0 ” && “ problem_52_spec input_l t_pre false ” &&
    IntArray.full l_pre l_size_pre input_l)).
  {
    repeat (split_pure_spatial || split_pures).
    - Intros_p Hge. Intros_p Hlt. Intros_p Hle0. Intros_p Hle1. Intros_p Hall.
      dump_pre_spatial.
      prop_apply IntArray.full_Zlength.
      Intros_p Hlen.
      unfold problem_52_spec.
      split.
      + intros Hforall. exfalso.
        assert (Hk : 0 <= i < Zlength input_l) by (rewrite Hlen; lia).
        apply Hforall in Hk.
        lia.
      + intros Hfalse. inversion Hfalse.
    - Intros_p Hge. Intros_p Hlt. Intros_p Hle0. Intros_p Hle1. Intros_p Hall.
      cancel.
  }
  apply (derivable1_trans _ _ _ Hsub).
  apply derivable1_orp_intros1.
Qed.
