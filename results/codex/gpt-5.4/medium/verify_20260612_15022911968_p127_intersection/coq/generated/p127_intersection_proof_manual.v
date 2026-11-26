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
From SimpleC.EE.CAV.verify_20260612_15022911968_p127_intersection Require Import p127_intersection_goal.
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
  - dump_pre_spatial.
    unfold inter_start, inter_end, interval_int_range in *.
    destruct H2 as [_ Hr1].
    destruct H3 as [_ Hr2].
    pose proof (Hr1 0) as Hs1.
    pose proof (Hr1 1) as He1.
    pose proof (Hr2 0) as Hs2.
    pose proof (Hr2 1) as He2.
    specialize (Hs1 ltac:(lia)).
    specialize (He1 ltac:(lia)).
    specialize (Hs2 ltac:(lia)).
    specialize (He2 ltac:(lia)).
    simpl in *.
    lia.
  - dump_pre_spatial.
    lia.
Qed.

Lemma proof_of_p127_intersection_safety_wit_9 : p127_intersection_safety_wit_9.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    lia.
  - dump_pre_spatial.
    lia.
Qed.

Lemma proof_of_p127_intersection_entail_wit_1 : p127_intersection_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full interval1_pre interval1_size_pre i1).
    cancel (IntArray.full interval2_pre interval2_size_pre i2).
  - repeat split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_p127_intersection_entail_wit_2_1 : p127_intersection_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full interval1_pre interval1_size_pre i1).
    cancel (IntArray.full interval2_pre interval2_size_pre i2).
  - split_pures.
    + dump_pre_spatial. unfold inter_start. simpl. lia.
    + dump_pre_spatial. unfold inter_end. simpl. lia.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
Qed.

Lemma proof_of_p127_intersection_entail_wit_2_2 : p127_intersection_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full interval1_pre interval1_size_pre i1).
    cancel (IntArray.full interval2_pre interval2_size_pre i2).
  - split_pures.
    + dump_pre_spatial. unfold inter_start. simpl. lia.
    + dump_pre_spatial. unfold inter_end. simpl. lia.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
Qed.

Lemma proof_of_p127_intersection_entail_wit_2_3 : p127_intersection_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full interval1_pre interval1_size_pre i1).
    cancel (IntArray.full interval2_pre interval2_size_pre i2).
  - split_pures.
    + dump_pre_spatial. unfold inter_start. simpl. lia.
    + dump_pre_spatial. unfold inter_end. simpl. lia.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
Qed.

Lemma proof_of_p127_intersection_entail_wit_2_4 : p127_intersection_entail_wit_2_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full interval1_pre interval1_size_pre i1).
    cancel (IntArray.full interval2_pre interval2_size_pre i2).
  - split_pures.
    + dump_pre_spatial. unfold inter_start. simpl. lia.
    + dump_pre_spatial. unfold inter_end. simpl. lia.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
Qed.

Lemma proof_of_p127_intersection_entail_wit_3 : p127_intersection_entail_wit_3.
Proof.
  pre_process.
  Exists (Znth 1 i2 0) (Znth 0 i2 0) (Znth 1 i1 0) (Znth 0 i1 0).
  split_pure_spatial.
  - cancel (IntArray.full interval1_pre interval1_size_pre i1).
    cancel (IntArray.full interval2_pre interval2_size_pre i2).
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. unfold inter_len. lia.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
Qed.

Lemma proof_of_p127_intersection_entail_wit_6 : p127_intersection_entail_wit_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full interval1_pre interval1_size_pre i1).
    cancel (IntArray.full interval2_pre interval2_size_pre i2).
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. unfold prime_prefix. intros d Hd. lia.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
Qed.

Lemma proof_of_p127_intersection_entail_wit_8 : p127_intersection_entail_wit_8.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full interval1_pre interval1_size_pre i1).
    cancel (IntArray.full interval2_pre interval2_size_pre i2).
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      match goal with
      | Hpf : prime_prefix i l, Hmod : Z.rem l i <> 0 |- prime_prefix (i + 1) l =>
          unfold prime_prefix in *;
          intros d Hd;
          destruct (Z_lt_eq_dec d i) as [Hlt | Heq];
          [apply Hpf; lia | subst; exact Hmod]
      end
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
Qed.

Lemma proof_of_p127_intersection_return_wit_1 : p127_intersection_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full interval1_pre interval1_size_pre i1).
    cancel (IntArray.full interval2_pre interval2_size_pre i2).
  - dump_pre_spatial.
    unfold problem_127_spec, prime_len, inter_len in *.
    left.
    split; [lia|].
    split; [lia|].
    intros d Hd.
    match goal with
    | Hpf : prime_prefix i l |- _ =>
        unfold prime_prefix in Hpf;
        apply Hpf;
        lia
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
    right.
    split; [lia|].
    right.
    intros [_ Hprime].
    specialize (Hprime i).
    assert (2 <= i /\ i * i <= l) by lia.
    specialize (Hprime H).
    lia.
Qed.

Lemma proof_of_p127_intersection_return_wit_3 : p127_intersection_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full interval1_pre interval1_size_pre i1).
    cancel (IntArray.full interval2_pre interval2_size_pre i2).
  - dump_pre_spatial.
    unfold problem_127_spec, prime_len in *.
    right.
    split; [lia|].
    right.
    intros [Hprime _].
    lia.
Qed.
