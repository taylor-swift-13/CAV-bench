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
From SimpleC.EE.CAV.verify_20260614_0341223920_p040_triples_sum_to_zero Require Import p040_triples_sum_to_zero_goal.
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
  all: dump_pre_spatial;
    unfold triple_sum_int_range in H3;
    specialize (H3 i j k);
    assert (0 <= i < j) by lia;
    assert (j < k) by lia;
    assert (k < l_size_pre) by lia;
    specialize (H3 H11 H12 H13);
    lia.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_safety_wit_7 : p040_triples_sum_to_zero_safety_wit_7.
Proof.
  pre_process.
  split_pures.
  all: dump_pre_spatial;
    unfold triple_sum_int_range in H3;
    specialize (H3 i j k);
    assert (0 <= i < j) by lia;
    assert (j < k) by lia;
    assert (k < l_size_pre) by lia;
    specialize (H3 H11 H12 H13);
    lia.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_1 : p040_triples_sum_to_zero_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold scanned_i, triple_sum_zero.
      intros p q r Hp Hqr Hr Hp0.
      lia.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_2 : p040_triples_sum_to_zero_entail_wit_2.
Proof.
  pre_process.
  split_pures.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold scanned_j, scanned_i, triple_sum_zero in *.
      split.
      * exact H6.
      * intros q r Hq Hqr Hr Hqj.
        lia.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_3 : p040_triples_sum_to_zero_entail_wit_3.
Proof.
  pre_process.
  split_pures.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold scanned_k, triple_sum_zero in *.
      split.
      * exact H8.
      * intros r Hj Hr.
        lia.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_5 : p040_triples_sum_to_zero_entail_wit_5.
Proof.
  pre_process.
  split_pures.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold scanned_k, triple_sum_zero in *.
      destruct H11 as [Hscan_j Hscan_k].
      split.
      * exact Hscan_j.
      * intros r Hj Hr.
        assert (Hrk_or_eq : r < k \/ r = k) by lia.
        destruct Hrk_or_eq as [Hrk | ->].
        -- apply Hscan_k; lia.
        -- exact H.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_6 : p040_triples_sum_to_zero_entail_wit_6.
Proof.
  pre_process.
  assert (k = l_size_pre) by lia.
  subst k.
  split_pures.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
    apply store_int_undef_store_int.
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold scanned_j, scanned_k, triple_sum_zero in *.
      destruct H10 as [Hscan_j_prev Hscan_k].
      destruct Hscan_j_prev as [Hscan_i Hscan_j_prev].
      split.
      * exact Hscan_i.
      * intros q r Hq Hqr Hr Hqj1.
        assert (Hq_split : q < j \/ q = j) by lia.
        destruct Hq_split as [Hq_lt_j | ->].
        -- apply Hscan_j_prev; lia.
        -- apply Hscan_k; lia.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_entail_wit_7 : p040_triples_sum_to_zero_entail_wit_7.
Proof.
  pre_process.
  assert (j = l_size_pre) by lia.
  subst j.
  split_pures.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
    apply store_int_undef_store_int.
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold scanned_i, scanned_j, triple_sum_zero in *.
      destruct H8 as [Hscan_i Hscan_j].
      intros p q r Hp Hqr Hr Hpnext.
      destruct (Z_lt_ge_dec p i).
      * apply Hscan_i; lia.
      * assert (p = i) by lia.
        subst p.
        apply Hscan_j; lia.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_return_wit_1 : p040_triples_sum_to_zero_return_wit_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  assert (i = l_size_pre) by lia.
  subst i.
  rewrite <- derivable1_orp_intros1.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial.
      unfold problem_40_spec, scanned_i, triple_sum_zero in *.
      split.
      * intros Hex.
        destruct Hex as [i0 [j0 [k0 [Hij [Hik [Hjk [[Hi0_lo Hi0_hi] [[Hj0_lo Hj0_hi] [[Hk0_lo Hk0_hi] Hsum]]]]]]]]].
        assert (
          (i0 < j0 /\ j0 < k0) \/
          (i0 < k0 /\ k0 < j0) \/
          (j0 < i0 /\ i0 < k0) \/
          (j0 < k0 /\ k0 < i0) \/
          (k0 < i0 /\ i0 < j0) \/
          (k0 < j0 /\ j0 < i0)
        ) as Horder by lia.
        destruct Horder as [[Hij_lt Hjk_lt] | Horder].
        -- specialize (H6 i0 j0 k0).
           assert (Hnz : ~ triple_sum_zero input_l i0 j0 k0) by (apply H6; lia).
           exfalso.
           apply Hnz.
           lia.
        -- destruct Horder as [[Hik_lt Hkj_lt] | Horder].
           ++ specialize (H6 i0 k0 j0).
              assert (Hnz : ~ triple_sum_zero input_l i0 k0 j0) by (apply H6; lia).
              exfalso.
              apply Hnz.
              lia.
           ++ destruct Horder as [[Hji_lt Hik_lt] | Horder].
              ** specialize (H6 j0 i0 k0).
                 assert (Hnz : ~ triple_sum_zero input_l j0 i0 k0) by (apply H6; lia).
                 exfalso.
                 apply Hnz.
                 lia.
              ** destruct Horder as [[Hjk_lt Hki_lt] | Horder].
                 --- specialize (H6 j0 k0 i0).
                     assert (Hnz : ~ triple_sum_zero input_l j0 k0 i0) by (apply H6; lia).
                     exfalso.
                     apply Hnz.
                     lia.
                 --- destruct Horder as [[Hki_lt Hij_lt] | [Hkj_lt Hji_lt]].
                     +++ specialize (H6 k0 i0 j0).
                         assert (Hnz : ~ triple_sum_zero input_l k0 i0 j0) by (apply H6; lia).
                         exfalso.
                         apply Hnz.
                         lia.
                     +++ specialize (H6 k0 j0 i0).
                         assert (Hnz : ~ triple_sum_zero input_l k0 j0 i0) by (apply H6; lia).
                         exfalso.
                         apply Hnz.
                         lia.
      * intros Hfalse.
        inversion Hfalse.
Qed.

Lemma proof_of_p040_triples_sum_to_zero_return_wit_2 : p040_triples_sum_to_zero_return_wit_2.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  rewrite <- derivable1_orp_intros2.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold problem_40_spec.
      split.
      * intros _. reflexivity.
      * intros _.
        exists i, j, k.
        repeat split; try lia.
        all: rewrite Hlen; lia.
Qed.
