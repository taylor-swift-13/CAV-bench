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
From SimpleC.EE.CAV.verify_20260630_14590028909_p127_intersection Require Import p127_intersection_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p127_intersection.
Local Open Scope sac.

Lemma proof_of_p127_intersection_safety_wit_5 : p127_intersection_safety_wit_5.
Proof.
  pre_process.
  destruct H5 as [_ Hrange2].
  assert (Hs2_range : -1000000000 <= s2 <= 1000000000) by (rewrite H8; apply Hrange2; lia).
  assert (He2_range : -1000000000 <= e2 <= 1000000000) by (rewrite H9; apply Hrange2; lia).
  repeat (split_pure_spatial || split_pures).
  - dump_pre_spatial; lia.
  - dump_pre_spatial; lia.
Qed.

Lemma proof_of_p127_intersection_safety_wit_6 : p127_intersection_safety_wit_6.
Proof.
  pre_process.
  destruct H4 as [_ Hrange1].
  destruct H5 as [_ Hrange2].
  assert (Hs1_range : -1000000000 <= s1 <= 1000000000) by (rewrite H6; apply Hrange1; lia).
  assert (He2_range : -1000000000 <= e2 <= 1000000000) by (rewrite H9; apply Hrange2; lia).
  repeat (split_pure_spatial || split_pures).
  - dump_pre_spatial; lia.
  - dump_pre_spatial; lia.
Qed.

Lemma proof_of_p127_intersection_safety_wit_7 : p127_intersection_safety_wit_7.
Proof.
  pre_process.
  destruct H4 as [_ Hrange1].
  destruct H5 as [_ Hrange2].
  assert (He1_range : -1000000000 <= e1 <= 1000000000) by (rewrite H7; apply Hrange1; lia).
  assert (Hs2_range : -1000000000 <= s2 <= 1000000000) by (rewrite H8; apply Hrange2; lia).
  repeat (split_pure_spatial || split_pures).
  - dump_pre_spatial; lia.
  - dump_pre_spatial; lia.
Qed.

Lemma proof_of_p127_intersection_safety_wit_8 : p127_intersection_safety_wit_8.
Proof.
  pre_process.
  destruct H4 as [_ Hrange1].
  assert (Hs1_range : -1000000000 <= s1 <= 1000000000) by (rewrite H6; apply Hrange1; lia).
  assert (He1_range : -1000000000 <= e1 <= 1000000000) by (rewrite H7; apply Hrange1; lia).
  repeat (split_pure_spatial || split_pures).
  - dump_pre_spatial; lia.
  - dump_pre_spatial; lia.
Qed.

Lemma proof_of_p127_intersection_entail_wit_2_1 : p127_intersection_entail_wit_2_1.
Proof.
  pre_process.
  pose proof H4 as Hrange1_prop.
  pose proof H5 as Hrange2_prop.
  destruct Hrange2_prop as [_ Hrange2].
  assert (Hs2_range : -1000000000 <= s2 <= 1000000000) by (rewrite H8; apply Hrange2; lia).
  assert (He2_range : -1000000000 <= e2 <= 1000000000) by (rewrite H9; apply Hrange2; lia).
  assert (Hinter_start : s2 = inter_start i1 i2).
  { unfold inter_start. rewrite <- H6, <- H8. symmetry. apply Z.max_r. lia. }
  assert (Hinter_end : e2 = inter_end i1 i2).
  { unfold inter_end. rewrite <- H7, <- H9. symmetry. apply Z.min_r. lia. }
  assert (Hinter_len : e2 - s2 = inter_len i1 i2).
  { unfold inter_len. rewrite <- Hinter_start, <- Hinter_end. reflexivity. }
  repeat (split_pure_spatial || split_pures).
  all: try solve [cancel (IntArray.full interval1_pre interval1_size_pre i1);
                  cancel (IntArray.full interval2_pre interval2_size_pre i2)].
  all: try solve [dump_pre_spatial; assumption].
  all: try solve [dump_pre_spatial; lia].
Qed.

Lemma proof_of_p127_intersection_entail_wit_2_2 : p127_intersection_entail_wit_2_2.
Proof.
  pre_process.
  pose proof H4 as Hrange1_prop.
  pose proof H5 as Hrange2_prop.
  destruct Hrange1_prop as [_ Hrange1].
  destruct Hrange2_prop as [_ Hrange2].
  assert (Hs1_range : -1000000000 <= s1 <= 1000000000) by (rewrite H6; apply Hrange1; lia).
  assert (He2_range : -1000000000 <= e2 <= 1000000000) by (rewrite H9; apply Hrange2; lia).
  assert (Hinter_start : s1 = inter_start i1 i2).
  { unfold inter_start. rewrite <- H6, <- H8. symmetry. apply Z.max_l. lia. }
  assert (Hinter_end : e2 = inter_end i1 i2).
  { unfold inter_end. rewrite <- H7, <- H9. symmetry. apply Z.min_r. lia. }
  assert (Hinter_len : e2 - s1 = inter_len i1 i2).
  { unfold inter_len. rewrite <- Hinter_start, <- Hinter_end. reflexivity. }
  repeat (split_pure_spatial || split_pures).
  all: try solve [cancel (IntArray.full interval1_pre interval1_size_pre i1);
                  cancel (IntArray.full interval2_pre interval2_size_pre i2)].
  all: try solve [dump_pre_spatial; assumption].
  all: try solve [dump_pre_spatial; lia].
Qed.

Lemma proof_of_p127_intersection_entail_wit_2_3 : p127_intersection_entail_wit_2_3.
Proof.
  pre_process.
  pose proof H4 as Hrange1_prop.
  pose proof H5 as Hrange2_prop.
  destruct Hrange1_prop as [_ Hrange1].
  destruct Hrange2_prop as [_ Hrange2].
  assert (He1_range : -1000000000 <= e1 <= 1000000000) by (rewrite H7; apply Hrange1; lia).
  assert (Hs2_range : -1000000000 <= s2 <= 1000000000) by (rewrite H8; apply Hrange2; lia).
  assert (Hinter_start : s2 = inter_start i1 i2).
  { unfold inter_start. rewrite <- H6, <- H8. symmetry. apply Z.max_r. lia. }
  assert (Hinter_end : e1 = inter_end i1 i2).
  { unfold inter_end. rewrite <- H7, <- H9. symmetry. apply Z.min_l. lia. }
  assert (Hinter_len : e1 - s2 = inter_len i1 i2).
  { unfold inter_len. rewrite <- Hinter_start, <- Hinter_end. reflexivity. }
  repeat (split_pure_spatial || split_pures).
  all: try solve [cancel (IntArray.full interval1_pre interval1_size_pre i1);
                  cancel (IntArray.full interval2_pre interval2_size_pre i2)].
  all: try solve [dump_pre_spatial; assumption].
  all: try solve [dump_pre_spatial; lia].
Qed.

Lemma proof_of_p127_intersection_entail_wit_2_4 : p127_intersection_entail_wit_2_4.
Proof.
  pre_process.
  pose proof H4 as Hrange1_prop.
  destruct Hrange1_prop as [_ Hrange1].
  assert (Hs1_range : -1000000000 <= s1 <= 1000000000) by (rewrite H6; apply Hrange1; lia).
  assert (He1_range : -1000000000 <= e1 <= 1000000000) by (rewrite H7; apply Hrange1; lia).
  assert (Hinter_start : s1 = inter_start i1 i2).
  { unfold inter_start. rewrite <- H6, <- H8. symmetry. apply Z.max_l. lia. }
  assert (Hinter_end : e1 = inter_end i1 i2).
  { unfold inter_end. rewrite <- H7, <- H9. symmetry. apply Z.min_l. lia. }
  assert (Hinter_len : e1 - s1 = inter_len i1 i2).
  { unfold inter_len. rewrite <- Hinter_start, <- Hinter_end. reflexivity. }
  repeat (split_pure_spatial || split_pures).
  all: try solve [cancel (IntArray.full interval1_pre interval1_size_pre i1);
                  cancel (IntArray.full interval2_pre interval2_size_pre i2)].
  all: try solve [dump_pre_spatial; assumption].
  all: try solve [dump_pre_spatial; lia].
Qed.

Lemma proof_of_p127_intersection_entail_wit_4 : p127_intersection_entail_wit_4.
Proof.
  pre_process.
  assert (Hprime_prefix : prime_prefix 2 l).
  { unfold prime_prefix. intros d Hd. lia. }
  repeat (split_pure_spatial || split_pures).
  all: try solve [cancel (IntArray.full interval1_pre interval1_size_pre i1);
                  cancel (IntArray.full interval2_pre interval2_size_pre i2)].
  all: try solve [dump_pre_spatial; assumption].
  all: try solve [dump_pre_spatial; lia].
Qed.

Lemma proof_of_p127_intersection_entail_wit_6 : p127_intersection_entail_wit_6.
Proof.
  pre_process.
  assert (Hi_next_bound : i + 1 <= 46340) by nia.
  assert (Hnext_sq_nonneg : 0 <= (i + 1) * (i + 1)) by nia.
  assert (Hnext_sq_int : (i + 1) * (i + 1) <= INT_MAX).
  { change INT_MAX with 2147483647. nia. }
  assert (Hprime_prefix_next : prime_prefix (i + 1) l).
  { unfold prime_prefix in *.
    intros d Hd.
    destruct (Z.eq_dec d i) as [Heq | Hneq].
    - subst. exact H.
    - apply H19. lia. }
  repeat (split_pure_spatial || split_pures).
  all: try solve [cancel (IntArray.full interval1_pre interval1_size_pre i1);
                  cancel (IntArray.full interval2_pre interval2_size_pre i2)].
  all: try solve [dump_pre_spatial; assumption].
  all: try solve [dump_pre_spatial; lia].
Qed.

Lemma proof_of_p127_intersection_return_wit_1 : p127_intersection_return_wit_1.
Proof.
  pre_process.
  repeat (split_pure_spatial || split_pures).
  - cancel (IntArray.full interval1_pre interval1_size_pre i1).
    cancel (IntArray.full interval2_pre interval2_size_pre i2).
  - dump_pre_spatial.
    left.
    split; [reflexivity | split].
    + unfold inter_len in H10.
      rewrite <- H8, <- H9 in H10.
      lia.
    + rewrite <- H10.
      unfold prime_len.
      split; [lia |].
      intros d [Hd_low Hd_sq].
      apply H15.
      split; [lia |].
      assert (d < i) by nia.
      lia.
Qed.

Lemma proof_of_p127_intersection_return_wit_2 : p127_intersection_return_wit_2.
Proof.
  pre_process.
  repeat (split_pure_spatial || split_pures).
  - cancel (IntArray.full interval1_pre interval1_size_pre i1).
    cancel (IntArray.full interval2_pre interval2_size_pre i2).
  - dump_pre_spatial.
    right.
    split; [reflexivity | right].
    intro Hprime.
    rewrite <- H10 in Hprime.
    unfold prime_len in Hprime.
    destruct Hprime as [_ Hprime].
    specialize (Hprime i).
    assert (2 <= i /\ i * i <= l) as Hi_case by lia.
    specialize (Hprime Hi_case).
    lia.
Qed.

Lemma proof_of_p127_intersection_return_wit_3 : p127_intersection_return_wit_3.
Proof.
  pre_process.
  repeat (split_pure_spatial || split_pures).
  - cancel (IntArray.full interval1_pre interval1_size_pre i1).
    cancel (IntArray.full interval2_pre interval2_size_pre i2).
  - dump_pre_spatial.
    right.
    split; [reflexivity | right].
    intro Hprime.
    rewrite <- H10 in Hprime.
    unfold prime_len in Hprime.
    lia.
Qed.
