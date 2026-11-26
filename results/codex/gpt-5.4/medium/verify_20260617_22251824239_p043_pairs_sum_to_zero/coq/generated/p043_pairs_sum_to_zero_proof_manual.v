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
From SimpleC.EE.CAV.verify_20260617_22251824239_p043_pairs_sum_to_zero Require Import p043_pairs_sum_to_zero_goal.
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
  assert (Hrange : INT_MIN <= Znth i input_l 0 + Znth j input_l 0 <= INT_MAX).
  { apply H5; lia. }
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_entail_wit_1 : p043_pairs_sum_to_zero_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - repeat split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold scanned_i, pair_sum_zero.
      intros p q Hp Hq Hp_lt.
      lia.
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_entail_wit_2 : p043_pairs_sum_to_zero_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - repeat split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold scanned_j, pair_sum_zero.
      split.
      * assumption.
      * intros q Hiq Hqn Hqj.
        lia.
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_entail_wit_3 : p043_pairs_sum_to_zero_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
    sep_apply store_int_undef_store_int.
    cancel.
  - repeat split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold scanned_j in H6.
      destruct H6 as [Hscan_i Hscan_j].
      unfold scanned_i, pair_sum_zero in *.
      intros p q Hp Hq Hp_lt.
      destruct (Z_lt_ge_dec p i) as [Hpi | Hpi].
      * eapply Hscan_i; eauto.
      * assert (p = i) by lia.
        subst p.
        assert (i < q) by lia.
        assert (q < j) by lia.
        eapply Hscan_j; eauto.
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_entail_wit_4 : p043_pairs_sum_to_zero_entail_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - repeat split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold scanned_j in H7.
      destruct H7 as [Hscan_i Hscan_j].
      split.
      * exact Hscan_i.
      * intros q Hiq Hqn Hqj1.
        destruct (Z_lt_ge_dec q j) as [Hqj | Hqj].
        -- eapply Hscan_j; eauto.
        -- assert (q = j) by lia.
           subst q.
           unfold pair_sum_zero.
           exact H.
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_return_wit_1 : p043_pairs_sum_to_zero_return_wit_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  Left.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold problem_43_spec, scanned_i, pair_sum_zero in *.
      assert (Hex_false :
        ~ (exists p q : Z,
            p <> q /\
            0 <= p < Zlength input_l /\
            0 <= q < Zlength input_l /\
            Znth p input_l 0 + Znth q input_l 0 = 0)).
      { intros [p [q [Hpneq [[Hp0 Hpn] [[Hq0 Hqn] Hsum]]]]].
        rewrite Hlen in Hpn, Hqn.
        destruct (Z_lt_ge_dec p q) as [Hpq | Hpq].
        - assert (p < i) by lia.
          specialize (H4 p q ltac:(lia) ltac:(lia) H5).
          contradiction.
        - assert (q < p) by lia.
          assert (q < i) by lia.
          specialize (H4 q p ltac:(lia) ltac:(lia) H6).
          assert (Znth q input_l 0 + Znth p input_l 0 = 0) by lia.
          contradiction. }
      split.
      * intro Hex.
        exfalso.
        apply Hex_false.
        exact Hex.
      * intro Hfalse.
        discriminate.
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_return_wit_2 : p043_pairs_sum_to_zero_return_wit_2.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  Right.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold problem_43_spec.
      assert (Hex :
        exists i0 j0 : Z,
          i0 <> j0 /\
          0 <= i0 < Zlength input_l /\
          0 <= j0 < Zlength input_l /\
          Znth i0 input_l 0 + Znth j0 input_l 0 = 0).
      { rewrite Hlen.
        exists i, j.
        repeat split; try lia. }
      tauto.
Qed.
