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
From SimpleC.EE.CAV.verify_20260619_20112517458_p043_pairs_sum_to_zero Require Import p043_pairs_sum_to_zero_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p043_pairs_sum_to_zero.
Local Open Scope sac.

Lemma proof_of_p043_pairs_sum_to_zero_safety_wit_4 : p043_pairs_sum_to_zero_safety_wit_4.
Proof.
  pre_process.
  split_pures; dump_pre_spatial;
    match goal with
    | Hrange : pair_sum_int_range _ _ |- _ =>
        pose proof (Hrange i j ltac:(lia) ltac:(lia));
        lia
    end.
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_entail_wit_1 : p043_pairs_sum_to_zero_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; auto.
    unfold scanned_i.
    intros p q Hpq Hqn Hp0.
    lia.
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_entail_wit_2 : p043_pairs_sum_to_zero_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; auto.
    unfold scanned_j.
    split.
    + assumption.
    + intros q Hiq Hqn Hqnext.
      lia.
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_entail_wit_3 : p043_pairs_sum_to_zero_entail_wit_3.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; auto.
    unfold problem_43_spec.
    split.
    + intros _.
      reflexivity.
    + intros _.
      exists i, j.
      repeat split; try lia.
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_entail_wit_4 : p043_pairs_sum_to_zero_entail_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - sep_apply_l_atomic (store_int_undef_store_int (&( "j")) j).
    cancel (&( "j") # Int |->_).
    cancel.
  - split_pures; dump_pre_spatial; try lia; auto.
    match goal with
    | Hscanned : scanned_j _ _ _ _ |- _ =>
        unfold scanned_j in Hscanned;
        destruct Hscanned as [Hscanned_i Hscanned_j]
    end.
    unfold scanned_i.
    intros p q Hpq Hqn Hpnext.
    destruct (Z_lt_ge_dec p i) as [Hpi | Hpi].
    + apply Hscanned_i; lia.
    + assert (p = i) by lia.
      subst p.
      apply Hscanned_j; lia.
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_entail_wit_5 : p043_pairs_sum_to_zero_entail_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; auto.
    match goal with
    | Hscanned : scanned_j _ _ _ _ |- _ =>
        unfold scanned_j in Hscanned;
        destruct Hscanned as [Hscanned_i Hscanned_j]
    end.
    unfold scanned_j.
    split.
    + exact Hscanned_i.
    + intros q Hiq Hqn Hqnext.
      destruct (Z_lt_ge_dec q j) as [Hqj | Hqj].
      * apply Hscanned_j; lia.
      * assert (q = j) by lia.
        subst q.
        unfold pair_sum_zero.
        assumption.
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_entail_wit_6 : p043_pairs_sum_to_zero_entail_wit_6.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; auto.
    unfold problem_43_spec.
    split.
    + intros [p [q [Hpq [[Hp0 Hpn] [[Hq0 Hqn] Hsum]]]]].
      assert (i = l_size_pre) by lia.
      subst i.
      match goal with
      | Hscanned : scanned_i _ _ _ |- _ => rename Hscanned into Hscanned_i
      end.
      unfold scanned_i in Hscanned_i.
      destruct (Z_lt_ge_dec p q) as [Hp_lt_q | Hp_ge_q].
      * specialize (Hscanned_i p q ltac:(lia) ltac:(lia) ltac:(lia)).
        unfold pair_sum_zero in Hscanned_i.
        contradiction.
      * assert (q < p) by lia.
        specialize (Hscanned_i q p ltac:(lia) ltac:(lia) ltac:(lia)).
        unfold pair_sum_zero in Hscanned_i.
        rewrite Z.add_comm in Hsum.
        contradiction.
    + discriminate.
Qed.
