Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260616_00512919074_p090_next_smallest Require Import p090_next_smallest_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p090_next_smallest.
Local Open Scope sac.

Lemma proof_of_p090_next_smallest_entail_wit_1 : p090_next_smallest_entail_wit_1.
Proof.
  pre_process.
  rewrite (IntArray.undef_seg_empty lst_pre lst_size_pre).
  split_pure_spatial.
  - sep_apply_l_atomic (IntArray.full_to_seg lst_pre lst_size_pre input_l).
    cancel.
  - split_pures.
    + dump_pre_spatial. apply H2. exact H.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
Qed.

Lemma proof_of_p090_next_smallest_entail_wit_2 : p090_next_smallest_entail_wit_2.
Proof.
  pre_process.
  Exists sorted_l_2.
  split_pure_spatial.
  - assert (Hfull : sorted_full_l = sorted_l_2).
    {
      rewrite <- H1.
      rewrite (sublist_self sorted_full_l lst_size) by lia.
      reflexivity.
    }
    subst sorted_full_l.
    cancel.
    Show.
  - split_pures.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial.
      unfold no_distinct_prefix.
      intros.
      lia.
    + dump_pre_spatial. exact H3.
Qed.

Lemma proof_of_p090_next_smallest_entail_wit_4 : p090_next_smallest_entail_wit_4.
Proof.
  pre_process.
  Exists sorted_l_2.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial.
      unfold no_distinct_prefix in *.
      intros.
      destruct (Z_lt_ge_dec k i).
      * apply H9; lia.
      * assert (k = i) by lia.
        subst k.
        rewrite H.
        reflexivity.
    + dump_pre_spatial. exact H10.
Qed.

Lemma proof_of_p090_next_smallest_return_wit_1 : p090_next_smallest_return_wit_1.
Proof.
  pre_process.
  Exists sorted_l.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    apply H10.
    exact H.
Qed.

Lemma proof_of_p090_next_smallest_return_wit_2 : p090_next_smallest_return_wit_2.
Proof.
  pre_process.
  Exists sorted_l.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    destruct H10 as [Hsome _].
    eapply Hsome; eauto.
    split; lia.
Qed.

Lemma proof_of_p090_next_smallest_return_wit_3 : p090_next_smallest_return_wit_3.
Proof.
  pre_process.
  Exists input_l.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold problem_90_spec.
    left.
    split; [reflexivity |].
    simpl.
    intros [x [y [Hx [Hy Hneq]]]].
    lia.
Qed.
