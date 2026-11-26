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
From SimpleC.EE.CAV.verify_20260627_03324325504_p127_intersection Require Import p127_intersection_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p127_intersection.
Local Open Scope sac.

(* Helper lemmas *)

Lemma prime_prefix_succ :
  forall i l, prime_prefix i l -> Z.rem l i <> 0 -> prime_prefix (i + 1) l.
Proof.
  intros i l Hprime Hrem d [Hd1 Hd2].
  assert (2 <= d < i + 1) by lia.
  destruct (Z.eq_dec d i).
  - subst. assumption.
  - apply Hprime. split; lia.
Qed.

Lemma prime_prefix_complete :
  forall i l, 2 <= i -> 2 <= l -> prime_prefix i l -> i * i > l -> prime_len l.
Proof.
  intros i l Hi Hl Hprime Hi2.
  unfold prime_len. split; [lia |].
  intros d [Hd1 Hd2].
  destruct (Z_lt_ge_dec d i).
  - apply Hprime. split; lia.
  - assert (i * i <= d * d).
    { assert (i * i <= d * i).
      { apply Z.mul_le_mono_nonneg_r; lia. }
      assert (d * i <= d * d).
      { apply Z.mul_le_mono_nonneg_l; lia. }
      lia. }
    assert (i * i <= l) by lia.
    exfalso; lia.
Qed.

Lemma not_prime_len_div :
  forall i l, 2 <= i -> i * i <= l -> Z.rem l i = 0 -> ~ prime_len l.
Proof.
  intros i l Hi Hii Hrem Hprime.
  destruct Hprime as [Hl Hnodiv].
  specialize (Hnodiv i (conj Hi Hii)).
  contradiction.
Qed.

Lemma interval_element_range :
  forall l idx, interval_int_range l -> 0 <= idx < 2 -> -1000000000 <= Znth idx l 0 <= 1000000000.
Proof.
  intros l idx Hrange Hidx.
  destruct Hrange as [Hlen Hb].
  apply Hb. assumption.
Qed.

Lemma diff_le_2000000000 :
  forall a b, -1000000000 <= a <= 1000000000 -> -1000000000 <= b <= 1000000000 -> a - b <= 2000000000.
Proof.
  intros a b [Ha1 Ha2] [Hb1 Hb2].
  apply Z.opp_le_mono in Hb1.
  replace (--1000000000) with 1000000000 in Hb1 by ring.
  pose proof (Z.add_le_mono _ _ _ _ Ha2 Hb1) as H.
  replace (a + -b) with (a - b) in H by ring.
  replace (1000000000 + 1000000000) with 2000000000 in H by ring.
  assumption.
Qed.

(* Safety witnesses *)

Lemma proof_of_p127_intersection_safety_wit_1 : p127_intersection_safety_wit_1.
Proof. pre_process. Qed.

Lemma proof_of_p127_intersection_safety_wit_2 : p127_intersection_safety_wit_2.
Proof. pre_process. Qed.

Lemma proof_of_p127_intersection_safety_wit_3 : p127_intersection_safety_wit_3.
Proof. pre_process. Qed.

Lemma proof_of_p127_intersection_safety_wit_4 : p127_intersection_safety_wit_4.
Proof. pre_process. Qed.

Lemma proof_of_p127_intersection_safety_wit_5 : p127_intersection_safety_wit_5.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold interval_int_range in H4, H5.
    destruct H4 as [Hlen1 Hb1].
    destruct H5 as [Hlen2 Hb2].
    assert (H20: -1000000000 <= Znth 0 i2 0 <= 1000000000) by (apply Hb2; lia).
    assert (H21: -1000000000 <= Znth 1 i2 0 <= 1000000000) by (apply Hb2; lia).
    lia.
  - dump_pre_spatial.
    unfold interval_int_range in H4, H5.
    destruct H4 as [Hlen1 Hb1].
    destruct H5 as [Hlen2 Hb2].
    assert (H20: -1000000000 <= Znth 0 i2 0 <= 1000000000) by (apply Hb2; lia).
    assert (H21: -1000000000 <= Znth 1 i2 0 <= 1000000000) by (apply Hb2; lia).
    lia.
Qed.

Lemma proof_of_p127_intersection_safety_wit_6 : p127_intersection_safety_wit_6.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold interval_int_range in H4, H5.
    destruct H4 as [Hlen1 Hb1].
    destruct H5 as [Hlen2 Hb2].
    assert (H10: -1000000000 <= Znth 0 i1 0 <= 1000000000) by (apply Hb1; lia).
    assert (H11: -1000000000 <= Znth 1 i1 0 <= 1000000000) by (apply Hb1; lia).
    assert (H20: -1000000000 <= Znth 0 i2 0 <= 1000000000) by (apply Hb2; lia).
    assert (H21: -1000000000 <= Znth 1 i2 0 <= 1000000000) by (apply Hb2; lia).
    lia.
  - dump_pre_spatial.
    unfold interval_int_range in H4, H5.
    destruct H4 as [Hlen1 Hb1].
    destruct H5 as [Hlen2 Hb2].
    assert (H10: -1000000000 <= Znth 0 i1 0 <= 1000000000) by (apply Hb1; lia).
    assert (H11: -1000000000 <= Znth 1 i1 0 <= 1000000000) by (apply Hb1; lia).
    assert (H20: -1000000000 <= Znth 0 i2 0 <= 1000000000) by (apply Hb2; lia).
    assert (H21: -1000000000 <= Znth 1 i2 0 <= 1000000000) by (apply Hb2; lia).
    lia.
Qed.

Lemma proof_of_p127_intersection_safety_wit_7 : p127_intersection_safety_wit_7.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold interval_int_range in H4, H5.
    destruct H4 as [Hlen1 Hb1].
    destruct H5 as [Hlen2 Hb2].
    assert (H10: -1000000000 <= Znth 0 i1 0 <= 1000000000) by (apply Hb1; lia).
    assert (H11: -1000000000 <= Znth 1 i1 0 <= 1000000000) by (apply Hb1; lia).
    assert (H20: -1000000000 <= Znth 0 i2 0 <= 1000000000) by (apply Hb2; lia).
    assert (H21: -1000000000 <= Znth 1 i2 0 <= 1000000000) by (apply Hb2; lia).
    lia.
  - dump_pre_spatial.
    unfold interval_int_range in H4, H5.
    destruct H4 as [Hlen1 Hb1].
    destruct H5 as [Hlen2 Hb2].
    assert (H10: -1000000000 <= Znth 0 i1 0 <= 1000000000) by (apply Hb1; lia).
    assert (H11: -1000000000 <= Znth 1 i1 0 <= 1000000000) by (apply Hb1; lia).
    assert (H20: -1000000000 <= Znth 0 i2 0 <= 1000000000) by (apply Hb2; lia).
    assert (H21: -1000000000 <= Znth 1 i2 0 <= 1000000000) by (apply Hb2; lia).
    lia.
Qed.

Lemma proof_of_p127_intersection_safety_wit_8 : p127_intersection_safety_wit_8.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold interval_int_range in H4, H5.
    destruct H4 as [Hlen1 Hb1].
    destruct H5 as [Hlen2 Hb2].
    assert (H10: -1000000000 <= Znth 0 i1 0 <= 1000000000) by (apply Hb1; lia).
    assert (H11: -1000000000 <= Znth 1 i1 0 <= 1000000000) by (apply Hb1; lia).
    lia.
  - dump_pre_spatial.
    unfold interval_int_range in H4, H5.
    destruct H4 as [Hlen1 Hb1].
    destruct H5 as [Hlen2 Hb2].
    assert (H10: -1000000000 <= Znth 0 i1 0 <= 1000000000) by (apply Hb1; lia).
    assert (H11: -1000000000 <= Znth 1 i1 0 <= 1000000000) by (apply Hb1; lia).
    lia.
Qed.

Lemma proof_of_p127_intersection_safety_wit_9 : p127_intersection_safety_wit_9.
Proof. pre_process. Qed.

Lemma proof_of_p127_intersection_safety_wit_10 : p127_intersection_safety_wit_10.
Proof. pre_process. Qed.

Lemma proof_of_p127_intersection_safety_wit_11 : p127_intersection_safety_wit_11.
Proof. pre_process. Qed.

Lemma proof_of_p127_intersection_safety_wit_12 : p127_intersection_safety_wit_12.
Proof. pre_process. Qed.

Lemma proof_of_p127_intersection_safety_wit_13 : p127_intersection_safety_wit_13.
Proof. pre_process. Qed.

Lemma proof_of_p127_intersection_safety_wit_14 : p127_intersection_safety_wit_14.
Proof. pre_process. Qed.

Lemma proof_of_p127_intersection_safety_wit_15 : p127_intersection_safety_wit_15.
Proof. pre_process. Qed.

Lemma proof_of_p127_intersection_safety_wit_16 : p127_intersection_safety_wit_16.
Proof. pre_process. Qed.

Lemma proof_of_p127_intersection_safety_wit_17 : p127_intersection_safety_wit_17.
Proof. pre_process. Qed.

Lemma proof_of_p127_intersection_safety_wit_18 : p127_intersection_safety_wit_18.
Proof. pre_process. Qed.

Lemma proof_of_p127_intersection_safety_wit_19 : p127_intersection_safety_wit_19.
Proof. pre_process. Qed.

Lemma proof_of_p127_intersection_safety_wit_20 : p127_intersection_safety_wit_20.
Proof. pre_process. Qed.

Lemma proof_of_p127_intersection_safety_wit_21 : p127_intersection_safety_wit_21.
Proof. pre_process. Qed.

Lemma proof_of_p127_intersection_safety_wit_22 : p127_intersection_safety_wit_22.
Proof. pre_process. Qed.

Lemma proof_of_p127_intersection_safety_wit_23 : p127_intersection_safety_wit_23.
Proof. pre_process. Qed.

Lemma proof_of_p127_intersection_safety_wit_24 : p127_intersection_safety_wit_24.
Proof. pre_process. Qed.

Lemma proof_of_p127_intersection_safety_wit_25 : p127_intersection_safety_wit_25.
Proof. pre_process. Qed.

Lemma proof_of_p127_intersection_safety_wit_26 : p127_intersection_safety_wit_26.
Proof. pre_process. Qed.

(* Entailment witnesses *)

Lemma proof_of_p127_intersection_entail_wit_1_1 : p127_intersection_entail_wit_1_1.
Proof.
  pre_process.
  unfold inter_start, inter_end, inter_len, prime_prefix in *.
  entailer!.
  - apply diff_le_2000000000;
      [ apply interval_element_range with (idx := 1); auto; lia
      | apply interval_element_range with (idx := 0); auto; lia ].
  - unfold inter_start, inter_end in *.
    pose proof (Z.lt_le_incl _ _ H0) as H0'.
    pose proof (Z.lt_le_incl _ _ (proj1 (Z.gt_lt_iff _ _) H1)) as H1'.
    rewrite (Z.min_l (Znth 1 i1 0) (Znth 1 i2 0) H0').
    rewrite (Z.max_l (Znth 0 i1 0) (Znth 0 i2 0) H1').
    reflexivity.
Qed.

Lemma proof_of_p127_intersection_entail_wit_1_2 : p127_intersection_entail_wit_1_2.
Proof.
  pre_process.
  unfold inter_start, inter_end, inter_len, prime_prefix in *.
  entailer!.
  - apply diff_le_2000000000;
      [ apply interval_element_range with (idx := 1); auto; lia
      | apply interval_element_range with (idx := 0); auto; lia ].
  - unfold inter_start, inter_end in *.
    pose proof (Z.lt_le_incl _ _ H0) as H0'.
    rewrite (Z.min_l (Znth 1 i1 0) (Znth 1 i2 0) H0').
    rewrite (Z.max_r (Znth 0 i1 0) (Znth 0 i2 0) H1).
    reflexivity.
Qed.

Lemma proof_of_p127_intersection_entail_wit_1_3 : p127_intersection_entail_wit_1_3.
Proof.
  pre_process.
  unfold inter_start, inter_end, inter_len, prime_prefix in *.
  entailer!.
  - apply diff_le_2000000000;
      [ apply interval_element_range with (idx := 1); auto; lia
      | apply interval_element_range with (idx := 0); auto; lia ].
  - unfold inter_start, inter_end in *.
    pose proof (Z.lt_le_incl _ _ (proj1 (Z.gt_lt_iff _ _) H1)) as H1'.
    pose proof (proj1 (Z.ge_le_iff _ _) H0) as H0'.
    rewrite (Z.min_r (Znth 1 i1 0) (Znth 1 i2 0) H0').
    rewrite (Z.max_l (Znth 0 i1 0) (Znth 0 i2 0) H1').
    reflexivity.
Qed.

Lemma proof_of_p127_intersection_entail_wit_1_4 : p127_intersection_entail_wit_1_4.
Proof.
  pre_process.
  unfold inter_start, inter_end, inter_len, prime_prefix in *.
  entailer!.
  - apply diff_le_2000000000;
      [ apply interval_element_range with (idx := 1); auto; lia
      | apply interval_element_range with (idx := 0); auto; lia ].
  - unfold inter_start, inter_end in *.
    pose proof (proj1 (Z.ge_le_iff _ _) H0) as H0'.
    rewrite (Z.min_r (Znth 1 i1 0) (Znth 1 i2 0) H0').
    rewrite (Z.max_r (Znth 0 i1 0) (Znth 0 i2 0) H1).
    reflexivity.
Qed.

Lemma proof_of_p127_intersection_entail_wit_2 : p127_intersection_entail_wit_2.
Proof.
  pre_process.
  entailer!.
  apply prime_prefix_succ; auto.
Qed.

(* Return witnesses *)

Lemma proof_of_p127_intersection_return_wit_1 : p127_intersection_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold problem_127_spec, prime_len, prime_prefix, inter_len, inter_start, inter_end in *.
    left.
    split; [reflexivity |].
    split; [lia |].
    rewrite <- H6.
    apply (prime_prefix_complete i l); auto.
Qed.

Lemma proof_of_p127_intersection_return_wit_2 : p127_intersection_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold problem_127_spec, prime_len, prime_prefix in *.
    right.
    split; [reflexivity |].
    right.
    intro Hprime.
    rewrite <- H7 in Hprime.
    apply (not_prime_len_div i l); auto.
Qed.

Lemma proof_of_p127_intersection_return_wit_3 : p127_intersection_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold problem_127_spec, prime_len, prime_prefix, inter_len, inter_start, inter_end in *.
    right.
    split; [reflexivity |].
    right.
    intro Hprime.
    destruct Hprime as [Hl Hnp].
    lia.
Qed.

Lemma proof_of_p127_intersection_return_wit_4 : p127_intersection_return_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold problem_127_spec, prime_len, prime_prefix, inter_len, inter_start, inter_end in *.
    right.
    split; [reflexivity |].
    right.
    intro Hprime.
    destruct Hprime as [Hl Hnp].
    lia.
Qed.

Lemma proof_of_p127_intersection_return_wit_5 : p127_intersection_return_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold problem_127_spec, prime_len, prime_prefix, inter_len, inter_start, inter_end in *.
    right.
    split; [reflexivity |].
    right.
    intro Hprime.
    destruct Hprime as [Hl Hnp].
    lia.
Qed.

Lemma proof_of_p127_intersection_return_wit_6 : p127_intersection_return_wit_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold problem_127_spec, prime_len, prime_prefix, inter_len, inter_start, inter_end in *.
    right.
    split; [reflexivity |].
    right.
    intro Hprime.
    destruct Hprime as [Hl Hnp].
    lia.
Qed.

(* Partial solve witnesses *)

Lemma proof_of_p127_intersection_partial_solve_wit_1 : p127_intersection_partial_solve_wit_1.
Proof.
  pre_process.
  entailer!.
  sep_apply_l_atomic (IntArray.full_split_to_missing_i interval1_pre 0 interval1_size_pre i1 0).
  - dump_pre_spatial. lia.
  - cancel.
Qed.

Lemma proof_of_p127_intersection_partial_solve_wit_2 : p127_intersection_partial_solve_wit_2.
Proof.
  pre_process.
  entailer!.
  sep_apply_l_atomic (IntArray.full_split_to_missing_i interval1_pre 1 interval1_size_pre i1 0).
  - dump_pre_spatial. lia.
  - cancel.
Qed.

Lemma proof_of_p127_intersection_partial_solve_wit_3 : p127_intersection_partial_solve_wit_3.
Proof.
  pre_process.
  entailer!.
  sep_apply_l_atomic (IntArray.full_split_to_missing_i interval2_pre 0 interval2_size_pre i2 0).
  - dump_pre_spatial. lia.
  - cancel.
Qed.

Lemma proof_of_p127_intersection_partial_solve_wit_4 : p127_intersection_partial_solve_wit_4.
Proof.
  pre_process.
  entailer!.
  sep_apply_l_atomic (IntArray.full_split_to_missing_i interval2_pre 1 interval2_size_pre i2 0).
  - dump_pre_spatial. lia.
  - cancel.
Qed.
