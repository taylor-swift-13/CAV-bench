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
From SimpleC.EE.CAV.verify_20260710_02233316214_p127_intersection Require Import p127_intersection_goal.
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
  split_pures.
  all: dump_pre_spatial.
  all: repeat match goal with
       | H: interval_int_range _ |- _ =>
           unfold interval_int_range in H; destruct H
       end.
  all: repeat match goal with
       | H: forall k : Z, 0 <= k < 2 -> _ |- _ =>
           pose proof (H 0 ltac:(lia));
           pose proof (H 1 ltac:(lia));
           clear H
       end.
  all: lia.
Qed.

Lemma proof_of_p127_intersection_safety_wit_6 : p127_intersection_safety_wit_6.
Proof.
  pre_process.
  split_pures.
  all: dump_pre_spatial.
  all: repeat match goal with
       | H: interval_int_range _ |- _ =>
           unfold interval_int_range in H; destruct H
       end.
  all: repeat match goal with
       | H: forall k : Z, 0 <= k < 2 -> _ |- _ =>
           pose proof (H 0 ltac:(lia));
           pose proof (H 1 ltac:(lia));
           clear H
       end.
  all: lia.
Qed.

Lemma proof_of_p127_intersection_safety_wit_7 : p127_intersection_safety_wit_7.
Proof.
  pre_process.
  split_pures.
  all: dump_pre_spatial.
  all: repeat match goal with
       | H: interval_int_range _ |- _ =>
           unfold interval_int_range in H; destruct H
       end.
  all: repeat match goal with
       | H: forall k : Z, 0 <= k < 2 -> _ |- _ =>
           pose proof (H 0 ltac:(lia));
           pose proof (H 1 ltac:(lia));
           clear H
       end.
  all: lia.
Qed.

Lemma proof_of_p127_intersection_safety_wit_8 : p127_intersection_safety_wit_8.
Proof.
  pre_process.
  split_pures.
  all: dump_pre_spatial.
  all: repeat match goal with
       | H: interval_int_range _ |- _ =>
           unfold interval_int_range in H; destruct H
       end.
  all: repeat match goal with
       | H: forall k : Z, 0 <= k < 2 -> _ |- _ =>
           pose proof (H 0 ltac:(lia));
           pose proof (H 1 ltac:(lia));
           clear H
       end.
  all: lia.
Qed.

Lemma proof_of_p127_intersection_safety_wit_21 : p127_intersection_safety_wit_21.
Proof.
  pre_process.
Qed.

Lemma proof_of_p127_intersection_entail_wit_1_1 : p127_intersection_entail_wit_1_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full interval1_pre interval1_size_pre i1).
    cancel (IntArray.full interval2_pre interval2_size_pre i2).
  - split_pures.
    all: dump_pre_spatial.
    all: try assumption.
    all: try reflexivity.
    all: repeat match goal with
         | H: interval_int_range _ |- _ =>
             unfold interval_int_range in H; destruct H
         end.
    all: repeat match goal with
         | H: forall k : Z, 0 <= k < 2 -> _ |- _ =>
             pose proof (H 0 ltac:(lia));
             pose proof (H 1 ltac:(lia));
             clear H
         end.
    all: unfold inter_start, inter_end, inter_len, prime_prefix in *; simpl in *.
    all: repeat match goal with
         | |- context[Z.max ?a ?b] =>
             first [rewrite Z.max_l by lia | rewrite Z.max_r by lia]
         | |- context[Z.min ?a ?b] =>
             first [rewrite Z.min_l by lia | rewrite Z.min_r by lia]
         end.
    all: try lia.
    all: try (intros d Hd; lia).
    unfold inter_start, inter_end; simpl.
    rewrite Z.max_l by lia.
    rewrite Z.min_l by lia.
    lia.
Qed.

Lemma proof_of_p127_intersection_entail_wit_1_2 : p127_intersection_entail_wit_1_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full interval1_pre interval1_size_pre i1).
    cancel (IntArray.full interval2_pre interval2_size_pre i2).
  - split_pures.
    all: dump_pre_spatial.
    all: try assumption.
    all: try reflexivity.
    all: repeat match goal with
         | H: interval_int_range _ |- _ =>
             unfold interval_int_range in H; destruct H
         end.
    all: repeat match goal with
         | H: forall k : Z, 0 <= k < 2 -> _ |- _ =>
             pose proof (H 0 ltac:(lia));
             pose proof (H 1 ltac:(lia));
             clear H
         end.
    all: unfold inter_start, inter_end, inter_len, prime_prefix in *; simpl in *.
    all: repeat match goal with
         | |- context[Z.max ?a ?b] =>
             first [rewrite Z.max_l by lia | rewrite Z.max_r by lia]
         | |- context[Z.min ?a ?b] =>
             first [rewrite Z.min_l by lia | rewrite Z.min_r by lia]
         end.
    all: try lia.
    all: try (intros d Hd; lia).
    unfold inter_start, inter_end; simpl.
    rewrite Z.max_r by lia.
    rewrite Z.min_l by lia.
    lia.
Qed.

Lemma proof_of_p127_intersection_entail_wit_1_3 : p127_intersection_entail_wit_1_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full interval1_pre interval1_size_pre i1).
    cancel (IntArray.full interval2_pre interval2_size_pre i2).
  - split_pures.
    all: dump_pre_spatial.
    all: try assumption.
    all: try reflexivity.
    all: repeat match goal with
         | H: interval_int_range _ |- _ =>
             unfold interval_int_range in H; destruct H
         end.
    all: repeat match goal with
         | H: forall k : Z, 0 <= k < 2 -> _ |- _ =>
             pose proof (H 0 ltac:(lia));
             pose proof (H 1 ltac:(lia));
             clear H
         end.
    all: unfold inter_start, inter_end, inter_len, prime_prefix in *; simpl in *.
    all: repeat match goal with
         | |- context[Z.max ?a ?b] =>
             first [rewrite Z.max_l by lia | rewrite Z.max_r by lia]
         | |- context[Z.min ?a ?b] =>
             first [rewrite Z.min_l by lia | rewrite Z.min_r by lia]
         end.
    all: try lia.
    all: try (intros d Hd; lia).
    unfold inter_start, inter_end; simpl.
    rewrite Z.max_l by lia.
    rewrite Z.min_r by lia.
    lia.
Qed.

Lemma proof_of_p127_intersection_entail_wit_1_4 : p127_intersection_entail_wit_1_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full interval1_pre interval1_size_pre i1).
    cancel (IntArray.full interval2_pre interval2_size_pre i2).
  - split_pures.
    all: dump_pre_spatial.
    all: try assumption.
    all: try reflexivity.
    all: repeat match goal with
         | H: interval_int_range _ |- _ =>
             unfold interval_int_range in H; destruct H
         end.
    all: repeat match goal with
         | H: forall k : Z, 0 <= k < 2 -> _ |- _ =>
             pose proof (H 0 ltac:(lia));
             pose proof (H 1 ltac:(lia));
             clear H
         end.
    all: unfold inter_start, inter_end, inter_len, prime_prefix in *; simpl in *.
    all: repeat match goal with
         | |- context[Z.max ?a ?b] =>
             first [rewrite Z.max_l by lia | rewrite Z.max_r by lia]
         | |- context[Z.min ?a ?b] =>
             first [rewrite Z.min_l by lia | rewrite Z.min_r by lia]
         end.
    all: try lia.
    all: try (intros d Hd; lia).
    unfold inter_start, inter_end; simpl.
    rewrite Z.max_r by lia.
    rewrite Z.min_r by lia.
    lia.
Qed.

Lemma proof_of_p127_intersection_entail_wit_2 : p127_intersection_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full interval1_pre interval1_size_pre i1).
    cancel (IntArray.full interval2_pre interval2_size_pre i2).
  - split_pures.
    all: dump_pre_spatial.
    all: try assumption.
    all: try lia.
    unfold prime_prefix in *.
    intros d Hd.
    assert (d < i \/ d = i) by lia.
    destruct H19 as [Hlt | Heq].
    + match goal with
      | Hprefix : forall d0 : Z, 2 <= d0 < i -> Z.rem l d0 <> 0 |- _ =>
          apply Hprefix; lia
      end.
    + subst d.
      match goal with
      | Hneq : Z.rem l i <> 0 |- _ => exact Hneq
      end.
Qed.

Lemma proof_of_p127_intersection_return_wit_1 : p127_intersection_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full interval1_pre interval1_size_pre i1).
    cancel (IntArray.full interval2_pre interval2_size_pre i2).
  - dump_pre_spatial.
    unfold problem_127_spec, prime_len in *.
    match goal with
    | Hlen : l = inter_len i1 i2 |- _ => rewrite <- Hlen
    end.
    left.
    split; [reflexivity|].
    split.
    + match goal with
      | Hlen : l = inter_len i1 i2 |- _ =>
          pose proof Hlen as Hlen';
          unfold inter_len in Hlen';
          lia
      end.
    + split; [lia|].
      unfold prime_prefix in *.
      intros d Hd.
      assert (d < i) by nia.
      match goal with
      | Hprefix : forall d0 : Z, 2 <= d0 < i -> Z.rem l d0 <> 0 |- _ =>
          apply Hprefix; lia
      end.
Qed.

Lemma proof_of_p127_intersection_return_wit_2 : p127_intersection_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full interval1_pre interval1_size_pre i1).
    cancel (IntArray.full interval2_pre interval2_size_pre i2).
  - dump_pre_spatial.
    unfold problem_127_spec, prime_len in *.
    match goal with
    | Hlen : l = inter_len i1 i2 |- _ => rewrite <- Hlen
    end.
    right.
    split; [reflexivity|].
    right.
    intros [_ Hprime].
    specialize (Hprime i).
    assert (2 <= i /\ i * i <= l) by nia.
    specialize (Hprime H19).
    contradiction.
Qed.

Lemma proof_of_p127_intersection_return_wit_3 : p127_intersection_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full interval1_pre interval1_size_pre i1).
    cancel (IntArray.full interval2_pre interval2_size_pre i2).
  - dump_pre_spatial.
    unfold problem_127_spec, prime_len, inter_len, inter_start, inter_end in *; simpl in *.
    repeat match goal with
           | |- context[Z.max ?a ?b] =>
               first [rewrite Z.max_l by lia | rewrite Z.max_r by lia]
           | |- context[Z.min ?a ?b] =>
               first [rewrite Z.min_l by lia | rewrite Z.min_r by lia]
           end.
    right.
    split; [reflexivity|].
    right.
    intros [Htwo _].
    lia.
Qed.

Lemma proof_of_p127_intersection_return_wit_4 : p127_intersection_return_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full interval1_pre interval1_size_pre i1).
    cancel (IntArray.full interval2_pre interval2_size_pre i2).
  - dump_pre_spatial.
    unfold problem_127_spec, prime_len, inter_len, inter_start, inter_end in *; simpl in *.
    repeat match goal with
           | |- context[Z.max ?a ?b] =>
               first [rewrite Z.max_l by lia | rewrite Z.max_r by lia]
           | |- context[Z.min ?a ?b] =>
               first [rewrite Z.min_l by lia | rewrite Z.min_r by lia]
           end.
    right.
    split; [reflexivity|].
    right.
    intros [Htwo _].
    lia.
Qed.

Lemma proof_of_p127_intersection_return_wit_5 : p127_intersection_return_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full interval1_pre interval1_size_pre i1).
    cancel (IntArray.full interval2_pre interval2_size_pre i2).
  - dump_pre_spatial.
    unfold problem_127_spec, prime_len, inter_len, inter_start, inter_end in *; simpl in *.
    repeat match goal with
           | |- context[Z.max ?a ?b] =>
               first [rewrite Z.max_l by lia | rewrite Z.max_r by lia]
           | |- context[Z.min ?a ?b] =>
               first [rewrite Z.min_l by lia | rewrite Z.min_r by lia]
           end.
    right.
    split; [reflexivity|].
    right.
    intros [Htwo _].
    lia.
Qed.

Lemma proof_of_p127_intersection_return_wit_6 : p127_intersection_return_wit_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full interval1_pre interval1_size_pre i1).
    cancel (IntArray.full interval2_pre interval2_size_pre i2).
  - dump_pre_spatial.
    unfold problem_127_spec, prime_len, inter_len, inter_start, inter_end in *; simpl in *.
    repeat match goal with
           | |- context[Z.max ?a ?b] =>
               first [rewrite Z.max_l by lia | rewrite Z.max_r by lia]
           | |- context[Z.min ?a ?b] =>
               first [rewrite Z.min_l by lia | rewrite Z.min_r by lia]
           end.
    right.
    split; [reflexivity|].
    right.
    intros [Htwo _].
    lia.
Qed.
