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
From SimpleC.EE.CAV.verify_20260625_19513924847_p043_pairs_sum_to_zero Require Import p043_pairs_sum_to_zero_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p043_pairs_sum_to_zero.
Local Open Scope sac.

Lemma proof_of_p043_pairs_sum_to_zero_entail_wit_1 : p043_pairs_sum_to_zero_entail_wit_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial; first [assumption | unfold problem_43_pre; exact I | lia].
    + dump_pre_spatial; first [assumption | unfold problem_43_pre; exact I | lia].
    + dump_pre_spatial; first [assumption | unfold problem_43_pre; exact I | lia].
    + dump_pre_spatial; first [assumption | unfold problem_43_pre; exact I | lia].
    + dump_pre_spatial; first [assumption | unfold problem_43_pre; exact I | lia].
    + dump_pre_spatial; first [assumption | unfold problem_43_pre; exact I | lia].
    + dump_pre_spatial.
      unfold scanned_i.
      intros p q Hp Hq Hp0 Hzero.
      lia.
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_entail_wit_2 : p043_pairs_sum_to_zero_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial; first [assumption | unfold problem_43_pre; exact I | lia].
    + dump_pre_spatial; first [assumption | unfold problem_43_pre; exact I | lia].
    + dump_pre_spatial; first [assumption | unfold problem_43_pre; exact I | lia].
    + dump_pre_spatial; first [assumption | unfold problem_43_pre; exact I | lia].
    + dump_pre_spatial; first [assumption | unfold problem_43_pre; exact I | lia].
    + dump_pre_spatial; first [assumption | unfold problem_43_pre; exact I | lia].
    + dump_pre_spatial; first [assumption | unfold problem_43_pre; exact I | lia].
    + dump_pre_spatial; first [assumption | unfold problem_43_pre; exact I | lia].
    + dump_pre_spatial.
      unfold scanned_j.
      split.
      * assumption.
      * intros q Hiq Hqn Hqj.
        lia.
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_entail_wit_3 : p043_pairs_sum_to_zero_entail_wit_3.
Proof.
  pre_process.
  assert (Hsum_range :
    INT_MIN <= Znth i input_l 0 + Znth j input_l 0 <= INT_MAX).
  {
    match goal with
    | Hrange : pair_sum_int_range input_l l_size_pre |- _ =>
        pose proof (Hrange i j) as Hsum;
        assert (Hij : 0 <= i < j) by lia;
        assert (Hj : j < l_size_pre) by lia;
        specialize (Hsum Hij Hj);
        exact Hsum
    end.
  }
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial; first [assumption | unfold problem_43_pre; exact I | lia].
    + dump_pre_spatial; first [assumption | unfold problem_43_pre; exact I | lia].
    + dump_pre_spatial; first [assumption | unfold problem_43_pre; exact I | lia].
    + dump_pre_spatial; first [assumption | unfold problem_43_pre; exact I | lia].
    + dump_pre_spatial; first [assumption | unfold problem_43_pre; exact I | lia].
    + dump_pre_spatial; first [assumption | unfold problem_43_pre; exact I | lia].
    + dump_pre_spatial; first [assumption | unfold problem_43_pre; exact I | lia].
    + dump_pre_spatial; first [assumption | unfold problem_43_pre; exact I | lia].
    + dump_pre_spatial; first [assumption | unfold problem_43_pre; exact I | lia].
    + dump_pre_spatial; first [assumption | unfold problem_43_pre; exact I | lia].
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_entail_wit_4 : p043_pairs_sum_to_zero_entail_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial; first [assumption | unfold problem_43_pre; exact I | lia].
    + dump_pre_spatial; first [assumption | unfold problem_43_pre; exact I | lia].
    + dump_pre_spatial; first [assumption | unfold problem_43_pre; exact I | lia].
    + dump_pre_spatial; first [assumption | unfold problem_43_pre; exact I | lia].
    + dump_pre_spatial; first [assumption | unfold problem_43_pre; exact I | lia].
    + dump_pre_spatial; first [assumption | unfold problem_43_pre; exact I | lia].
    + dump_pre_spatial; first [assumption | unfold problem_43_pre; exact I | lia].
    + dump_pre_spatial; first [assumption | unfold problem_43_pre; exact I | lia].
    + dump_pre_spatial.
      unfold problem_43_spec.
      split.
      * intros _. reflexivity.
      * intros _.
        exists i, j.
        repeat split; try lia.
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_entail_wit_5 : p043_pairs_sum_to_zero_entail_wit_5.
Proof.
  pre_process.
  assert (Hsc_next : scanned_j input_l l_size_pre i (j + 1)).
  {
    match goal with
    | Hsc : scanned_j input_l l_size_pre i j |- _ =>
        unfold scanned_j in *;
        destruct Hsc as [Hsi Hsj];
        split;
        [ exact Hsi | ]
    end.
    intros q Hiq Hqn Hqj.
    assert (q < j \/ q = j) as [Hqold | Hqeq] by lia.
    - match goal with
      | Hsj : forall q : Z, _ |- _ =>
          apply Hsj; lia
      end.
    - subst q.
      unfold pair_sum_zero.
      match goal with
      | Hneq : Znth i input_l 0 + Znth j input_l 0 <> 0 |- _ =>
          exact Hneq
      end.
  }
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial; first [assumption | unfold problem_43_pre; exact I | lia].
    + dump_pre_spatial; first [assumption | unfold problem_43_pre; exact I | lia].
    + dump_pre_spatial; first [assumption | unfold problem_43_pre; exact I | lia].
    + dump_pre_spatial; first [assumption | unfold problem_43_pre; exact I | lia].
    + dump_pre_spatial; first [assumption | unfold problem_43_pre; exact I | lia].
    + dump_pre_spatial; first [assumption | unfold problem_43_pre; exact I | lia].
    + dump_pre_spatial; first [assumption | unfold problem_43_pre; exact I | lia].
    + dump_pre_spatial; first [assumption | unfold problem_43_pre; exact I | lia].
    + dump_pre_spatial; first [assumption | unfold problem_43_pre; exact I | lia].
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_entail_wit_6 : p043_pairs_sum_to_zero_entail_wit_6.
Proof.
  pre_process.
  assert (Hj_eq : j = l_size_pre) by lia.
  assert (Hsc_j_end : scanned_j input_l l_size_pre i l_size_pre).
  {
    subst j.
    assumption.
  }
  assert (Hsc_i_next : scanned_i input_l l_size_pre (i + 1)).
  {
    unfold scanned_j in Hsc_j_end.
    destruct Hsc_j_end as [Hsi Hsj].
    unfold scanned_i.
    intros p q Hpq Hq Hpnext.
    assert (p < i \/ p = i) as [Hplt | Hpeq] by lia.
    - apply Hsi; lia.
    - subst p.
      apply Hsj; lia.
  }
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial; first [assumption | unfold problem_43_pre; exact I | lia].
    + dump_pre_spatial; first [assumption | unfold problem_43_pre; exact I | lia].
    + dump_pre_spatial; first [assumption | unfold problem_43_pre; exact I | lia].
    + dump_pre_spatial; first [assumption | unfold problem_43_pre; exact I | lia].
    + dump_pre_spatial; first [assumption | unfold problem_43_pre; exact I | lia].
    + dump_pre_spatial; first [assumption | unfold problem_43_pre; exact I | lia].
    + dump_pre_spatial; first [assumption | unfold problem_43_pre; exact I | lia].
    + dump_pre_spatial. exact Hsc_j_end.
    + dump_pre_spatial. exact Hsc_i_next.
Qed.

Lemma proof_of_p043_pairs_sum_to_zero_entail_wit_8 : p043_pairs_sum_to_zero_entail_wit_8.
Proof.
  pre_process.
  assert (Hi_eq : i = l_size_pre) by lia.
  assert (Hsc_i_end : scanned_i input_l l_size_pre l_size_pre).
  {
    subst i.
    assumption.
  }
  split_pure_spatial.
  - cancel (IntArray.full l_pre l_size_pre input_l).
  - split_pures.
    + dump_pre_spatial; first [assumption | unfold problem_43_pre; exact I | lia].
    + dump_pre_spatial; first [assumption | unfold problem_43_pre; exact I | lia].
    + dump_pre_spatial; first [assumption | unfold problem_43_pre; exact I | lia].
    + dump_pre_spatial; first [assumption | unfold problem_43_pre; exact I | lia].
    + dump_pre_spatial; first [assumption | unfold problem_43_pre; exact I | lia].
    + dump_pre_spatial. exact Hsc_i_end.
    + dump_pre_spatial.
      unfold problem_43_spec.
      split.
      * intros [p [q [Hpneq [[Hp0 Hplen] [[Hq0 Hqlen] Hzero]]]]].
        assert (p < q \/ q < p) as [Hpq | Hqp] by lia.
        -- exfalso.
           unfold scanned_i in Hsc_i_end.
           apply (Hsc_i_end p q); try lia.
           unfold pair_sum_zero.
           exact Hzero.
        -- exfalso.
           unfold scanned_i in Hsc_i_end.
           apply (Hsc_i_end q p); try lia.
           unfold pair_sum_zero.
           rewrite Z.add_comm.
           exact Hzero.
      * intros Hfalse.
        discriminate Hfalse.
Qed.
