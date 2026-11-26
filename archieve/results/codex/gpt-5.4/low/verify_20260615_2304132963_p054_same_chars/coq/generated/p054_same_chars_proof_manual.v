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
From SimpleC.EE.CAV.verify_20260615_2304132963_p054_same_chars Require Import p054_same_chars_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Require Import p054_same_chars.
Require Import string_bridge.

Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p054_same_chars_entail_wit_1 : p054_same_chars_entail_wit_1.
Proof.
  pre_process.
  unfold no_zero in *.
  split_pure_spatial.
  - cancel (CharArray.full s0_pre (n0 + 1) (app l0 (cons 0 nil))).
    cancel (CharArray.full s1_pre (n1 + 1) (app l1 (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. intros k Hk. rewrite <- H3 in Hk. exact (H8 k Hk).
    + dump_pre_spatial. intros k Hk. rewrite <- H4 in Hk. exact (H9 k Hk).
Qed.

Lemma proof_of_p054_same_chars_entail_wit_2 : p054_same_chars_entail_wit_2.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel (((&("len0"))) # Int |-> n0).
    cancel (CharArray.full s0 (n0 + 1) (app l0 (cons 0 nil))).
    cancel (CharArray.full s1 (n1 + 1) (app l1 (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. intros k Hk. rewrite <- H4 in Hk. exact (H8 k Hk).
Qed.

Lemma proof_of_p054_same_chars_entail_wit_3 : p054_same_chars_entail_wit_3.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel (((&("len1"))) # Int |-> n1).
    cancel (CharArray.full s0 (n0 + 1) (app l0 (cons 0 nil))).
    cancel (CharArray.full s1 (n1 + 1) (app l1 (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. unfold same_chars_prefix. intros k Hk. lia.
Qed.

Lemma proof_of_p054_same_chars_entail_wit_4 : p054_same_chars_entail_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s0 (n0 + 1) (app l0 (cons 0 nil))).
    cancel (CharArray.full s1 (n1 + 1) (app l1 (cons 0 nil))).
  - repeat split; auto; try lia.
    rewrite Znth_app1; lia.
Qed.

Lemma proof_of_p054_same_chars_entail_wit_5 : p054_same_chars_entail_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s0 (n0 + 1) (app l0 (cons 0 nil))).
    cancel (CharArray.full s1 (n1 + 1) (app l1 (cons 0 nil))).
  - repeat split; auto; try lia.
    unfold same_chars_prefix in *.
    intros k Hk.
    assert (k < i \/ k = i) by lia.
    destruct H as [Hlt | Heq].
    + apply H10; lia.
    + subst k. exact H4.
Qed.

Lemma proof_of_p054_same_chars_entail_wit_6 : p054_same_chars_entail_wit_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s0 (n0 + 1) (app l0 (cons 0 nil))).
    cancel (CharArray.full s1 (n1 + 1) (app l1 (cons 0 nil))).
  - repeat split; auto; try lia.
    assert (i = n0) by lia.
    subst i.
    unfold same_chars_all, same_chars_prefix in *.
    intros k Hk.
    apply H11; lia.
Qed.

Lemma proof_of_p054_same_chars_entail_wit_7 : p054_same_chars_entail_wit_7.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s0 (n0 + 1) (app l0 (cons 0 nil))).
    cancel (CharArray.full s1 (n1 + 1) (app l1 (cons 0 nil))).
  - repeat split; auto; try lia.
    rewrite Znth_app1; lia.
Qed.

Lemma proof_of_p054_same_chars_entail_wit_8 : p054_same_chars_entail_wit_8.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s0 (n0 + 1) (app l0 (cons 0 nil))).
    cancel (CharArray.full s1 (n1 + 1) (app l1 (cons 0 nil))).
  - repeat split; auto; try lia.
    unfold same_chars_prefix in *.
    intros k Hk.
    assert (k < i \/ k = i) by lia.
    destruct H as [Hlt | Heq].
    + apply H11; lia.
    + subst k. exact H4.
Qed.

Lemma proof_of_p054_same_chars_return_wit_1 : p054_same_chars_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = n1) by lia.
  subst i.
  split_pure_spatial.
  - cancel (CharArray.full s0_pre (n0 + 1) (app l0 (cons 0 nil))).
    cancel (CharArray.full s1_pre (n1 + 1) (app l1 (cons 0 nil))).
  - split.
    + unfold problem_54_spec, bool_of.
      simpl.
      unfold same_chars_all, same_chars_prefix in *.
      split; intros c Hc.
      * change (list_ascii_of_string (string_of_list l0)) with (map ascii_of l0) in Hc.
        change (list_ascii_of_string (string_of_list l1)) with (map ascii_of l1).
        apply in_map_iff in Hc.
        destruct Hc as [z [Hz Hin]].
        apply in_map_iff.
        exists z; split; auto.
        apply H11.
        rewrite <- Hi.
        apply Znth_In.
        exists z; split; auto.
      * change (list_ascii_of_string (string_of_list l1)) with (map ascii_of l1) in Hc.
        change (list_ascii_of_string (string_of_list l0)) with (map ascii_of l0).
        apply in_map_iff in Hc.
        destruct Hc as [z [Hz Hin]].
        apply in_map_iff.
        exists z; split; auto.
        apply H12.
        lia.
    + repeat split; auto.
Qed.

Lemma proof_of_p054_same_chars_return_wit_2 : p054_same_chars_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s0_pre (n0 + 1) (app l0 (cons 0 nil))).
    cancel (CharArray.full s1_pre (n1 + 1) (app l1 (cons 0 nil))).
  - split.
    + unfold problem_54_spec, bool_of.
      simpl.
      split; intro Hfalse.
      * contradiction.
      * specialize (Hfalse (ascii_of chr)).
        change (list_ascii_of_string (string_of_list l1)) with (map ascii_of l1) in Hfalse.
        change (list_ascii_of_string (string_of_list l0)) with (map ascii_of l0) in Hfalse.
        assert (In chr l1).
        { apply Znth_In. exists chr. split; auto. lia. }
        apply in_map_iff in Hfalse.
        destruct Hfalse as [_ Hcontra].
        apply H3.
        apply Hcontra.
        apply in_map_iff.
        exists chr; split; auto.
    + repeat split; auto.
Qed.

Lemma proof_of_p054_same_chars_return_wit_3 : p054_same_chars_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s0_pre (n0 + 1) (app l0 (cons 0 nil))).
    cancel (CharArray.full s1_pre (n1 + 1) (app l1 (cons 0 nil))).
  - split.
    + unfold problem_54_spec, bool_of.
      simpl.
      split; intro Hfalse.
      * contradiction.
      * specialize (Hfalse (ascii_of chr)).
        change (list_ascii_of_string (string_of_list l1)) with (map ascii_of l1) in Hfalse.
        change (list_ascii_of_string (string_of_list l0)) with (map ascii_of l0) in Hfalse.
        assert (In chr l0).
        { apply Znth_In. exists chr. split; auto. lia. }
        destruct Hfalse as [Hleft Hright].
        apply H3.
        apply Hright.
        apply in_map_iff.
        exists chr; split; auto.
    + repeat split; auto.
Qed.
