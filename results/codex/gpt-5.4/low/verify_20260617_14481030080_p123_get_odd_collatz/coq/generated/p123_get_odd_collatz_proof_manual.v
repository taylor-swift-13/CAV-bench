Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260617_14481030080_p123_get_odd_collatz Require Import p123_get_odd_collatz_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p123_get_odd_collatz.
Local Open Scope sac.

Lemma proof_of_p123_get_odd_collatz_safety_wit_14 : p123_get_odd_collatz_safety_wit_14.
Proof.
  pre_process.
  match goal with
  | Hpre : problem_123_pre _ |- _ =>
      unfold problem_123_pre in Hpre;
      destruct Hpre as [_ Hsafe];
      unfold collatz_step_safe in Hsafe;
      match goal with
      | Hodd : odd_collatz_prefix _ _ _ |- _ =>
          specialize (Hsafe _ _ Hodd)
      end
  end.
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p123_get_odd_collatz_safety_wit_15 : p123_get_odd_collatz_safety_wit_15.
Proof.
  pre_process.
  match goal with
  | Hpre : problem_123_pre _ |- _ =>
      unfold problem_123_pre in Hpre;
      destruct Hpre as [_ Hsafe];
      unfold collatz_step_safe in Hsafe;
      match goal with
      | Hodd : odd_collatz_prefix _ _ _ |- _ =>
          specialize (Hsafe _ _ Hodd)
      end
  end.
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p123_get_odd_collatz_entail_wit_1 : p123_get_odd_collatz_entail_wit_1.
Proof.
  pre_process.
  rewrite <- derivable1_orp_intros1.
  Exists (1 :: nil).
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. apply odd_collatz_init. lia.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. simpl. reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
Qed.

Lemma proof_of_p123_get_odd_collatz_entail_wit_2_1 : p123_get_odd_collatz_entail_wit_2_1.
Proof.
  pre_process.
  rewrite <- derivable1_orp_intros1.
  Exists output_l_2.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. apply odd_collatz_even; auto.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial. exact H11.
Qed.

Lemma proof_of_p123_get_odd_collatz_entail_wit_2_2 : p123_get_odd_collatz_entail_wit_2_2.
Proof.
  pre_process.
  rewrite <- derivable1_orp_intros1.
  Exists (app output_l_2 (n :: nil)).
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. apply odd_collatz_odd; auto.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite Zlength_app.
      simpl.
      lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
Qed.

Lemma proof_of_p123_get_odd_collatz_return_wit_1 : p123_get_odd_collatz_return_wit_1.
Proof.
  pre_process.
  Exists data_l_2, output_l_2, output_size_2, data_2.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial.
      pose proof H3 as Hnz.
      rewrite H4 in Hnz.
      simpl in Hnz.
      lia.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H4.
Qed.
