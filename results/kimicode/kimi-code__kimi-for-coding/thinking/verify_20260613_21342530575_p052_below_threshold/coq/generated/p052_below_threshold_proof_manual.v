Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260613_21342530575_p052_below_threshold Require Import p052_below_threshold_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string.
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
      destruct (Z.eq_dec j i) as [Hji | Hji].
      * subst j. apply Z.compare_lt_iff. exact H.
      * apply Z.compare_lt_iff. apply H3. lia.
Qed.

Lemma proof_of_p052_below_threshold_return_wit_1 : p052_below_threshold_return_wit_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  assert (Hi : i = l_size_pre) by lia.
  subst i.
  apply (derivable1_trans _ (“1 <> 0” && (“problem_52_spec input_l t_pre true” && IntArray.full l_pre l_size_pre input_l)) _).
  - apply (coq_prop_andp_right (1 <> 0) (“problem_52_spec input_l t_pre true” && IntArray.full l_pre l_size_pre input_l)).
    + apply (coq_prop_andp_right (problem_52_spec input_l t_pre true) (IntArray.full l_pre l_size_pre input_l)).
      * cancel (IntArray.full l_pre l_size_pre input_l).
      * unfold problem_52_spec.
        split.
        -- intros _. reflexivity.
        -- intros _ j Hj.
           rewrite Hlen in Hj.
           apply H2. lia.
    + discriminate.
  - apply derivable1_orp_intros2.
Qed.

Lemma proof_of_p052_below_threshold_return_wit_2 : p052_below_threshold_return_wit_2.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  apply (derivable1_trans _ (“0 = 0” && (“problem_52_spec input_l t_pre false” && IntArray.full l_pre l_size_pre input_l)) _).
  - apply (coq_prop_andp_right (0 = 0) (“problem_52_spec input_l t_pre false” && IntArray.full l_pre l_size_pre input_l)).
    + apply (coq_prop_andp_right (problem_52_spec input_l t_pre false) (IntArray.full l_pre l_size_pre input_l)).
      * cancel (IntArray.full l_pre l_size_pre input_l).
      * unfold problem_52_spec.
        split.
        -- intros Hall.
           assert (Hlt : Znth i input_l 0 < t_pre) by (apply Hall; lia).
           lia.
        -- intros Heq. discriminate.
    + reflexivity.
  - apply derivable1_orp_intros1.
Qed.
