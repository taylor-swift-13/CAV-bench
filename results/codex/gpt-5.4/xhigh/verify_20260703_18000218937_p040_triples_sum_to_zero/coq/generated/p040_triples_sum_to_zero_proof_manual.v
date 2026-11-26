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
From SimpleC.EE.CAV.verify_20260703_18000218937_p040_triples_sum_to_zero Require Import p040_triples_sum_to_zero_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p040_triples_sum_to_zero.
Local Open Scope sac.

Lemma proof_of_p040_triples_sum_to_zero_safety_wit_6 : p040_triples_sum_to_zero_safety_wit_6.
Proof.
  pre_process.
  split_pures.
  all: entailer!.
  all: match goal with
       | Hrange : triple_sum_int_range _ _ |- _ =>
           specialize (Hrange i j k ltac:(lia) ltac:(lia) ltac:(lia));
           lia
       end.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_safety_wit_7 : p040_triples_sum_to_zero_safety_wit_7.
Proof.
  pre_process.
  split_pures.
  all: entailer!.
  all: match goal with
       | Hrange : triple_sum_int_range _ _ |- _ =>
           specialize (Hrange i j k ltac:(lia) ltac:(lia) ltac:(lia));
           lia
       end.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_1 : p040_triples_sum_to_zero_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold scanned_i.
    intros p q r Hp Hqr Hrn Hpi.
    lia.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_3 : p040_triples_sum_to_zero_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold scanned_j.
    split.
    + assumption.
    + intros q r Hiq Hqr Hrn Hq.
      lia.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_5 : p040_triples_sum_to_zero_entail_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold scanned_k.
    split.
    + assumption.
    + intros r Hj Hrk.
      lia.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_7 : p040_triples_sum_to_zero_entail_wit_7.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - sep_apply_l_atomic (IntArray.full_Zlength l_pre l_size_pre input_l).
    split_pures; try (entailer!); try lia; try assumption.
    unfold problem_40_spec.
    split.
    + intros _.
      reflexivity.
    + intros _.
      exists i, j, k.
      repeat split; try lia; try assumption.
      all: try match goal with
      | Hlen : Zlength ?xs = ?n |- _ =>
          rewrite Hlen; lia
      end.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_8 : p040_triples_sum_to_zero_entail_wit_8.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    unfold scanned_k.
    match goal with
    | Hscan : scanned_k _ _ _ _ _ |- _ =>
        destruct Hscan as [Hsj Hkstep]
    end.
    split.
    + exact Hsj.
    + intros r Hj Hrk.
      assert (Hr_cases : r < k \/ r = k) by lia.
      destruct Hr_cases as [Hlt | Heq].
      * apply Hkstep; lia.
      * subst r.
        unfold triple_sum_zero.
        lia.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_10 : p040_triples_sum_to_zero_entail_wit_10.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    assert (Hkeq : k = l_size_pre) by lia.
    unfold scanned_j.
    match goal with
    | Hscan : scanned_k _ _ _ _ _ |- _ =>
        destruct Hscan as [[Hsi Hij] Hk]
    end.
    split.
    + exact Hsi.
    + intros q r Hiq Hqr Hrn Hq.
      assert (Hq_cases : q < j \/ q = j) by lia.
      destruct Hq_cases as [Hlt | Heq].
      * apply Hij; lia.
      * subst q.
        subst k.
        apply Hk; lia.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_12 : p040_triples_sum_to_zero_entail_wit_12.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; try assumption.
    assert (Hjeq : j = l_size_pre) by lia.
    unfold scanned_i.
    match goal with
    | Hscan : scanned_j _ _ _ _ |- _ =>
        destruct Hscan as [Hsi Hij]
    end.
    intros p q r Hp Hqr Hrn Hpi.
    assert (Hp_cases : p < i \/ p = i) by lia.
    destruct Hp_cases as [Hlt | Heq].
    + apply Hsi; lia.
    + subst p.
      subst j.
      apply Hij; lia.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_14 : p040_triples_sum_to_zero_entail_wit_14.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - sep_apply_l_atomic (IntArray.full_Zlength l_pre l_size_pre input_l).
    split_pures; try (entailer!); try lia; try assumption.
    assert (Hieq : i = l_size_pre) by lia.
    + intros _.
      subst i.
      exact H5.
    + intros Hlen.
      assert (Hieq' : i = l_size_pre) by lia.
      rewrite Hieq' in H5.
      subst i.
      unfold problem_40_spec.
      split.
      * intros (a & b & c & Hab & Hac & Hbc & Ha & Hb & Hc & Hsum).
        unfold scanned_i in H5.
        assert (Ha' : a < l_size_pre) by (rewrite <- Hlen; lia).
        assert (Hb' : b < l_size_pre) by (rewrite <- Hlen; lia).
        assert (Hc' : c < l_size_pre) by (rewrite <- Hlen; lia).
        destruct (Z_lt_ge_dec a b) as [Hab_lt | Hab_ge].
        -- destruct (Z_lt_ge_dec a c) as [Hac_lt | Hac_ge].
           ++ destruct (Z_lt_ge_dec b c) as [Hbc_lt | Hbc_ge].
              ** pose proof (H5 a b c ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
                 unfold triple_sum_zero in *.
                 lia.
              ** pose proof (H5 a c b ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
                 unfold triple_sum_zero in *.
                 lia.
           ++ pose proof (H5 c a b ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
              unfold triple_sum_zero in *.
              lia.
        -- destruct (Z_lt_ge_dec b c) as [Hbc_lt | Hbc_ge].
           ++ destruct (Z_lt_ge_dec a c) as [Hac_lt | Hac_ge].
              ** pose proof (H5 b a c ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
                 unfold triple_sum_zero in *.
                 lia.
              ** pose proof (H5 b c a ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
                 unfold triple_sum_zero in *.
                 lia.
           ++ pose proof (H5 c b a ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
              unfold triple_sum_zero in *.
              lia.
      * intros Hfalse.
        discriminate.
Qed.
