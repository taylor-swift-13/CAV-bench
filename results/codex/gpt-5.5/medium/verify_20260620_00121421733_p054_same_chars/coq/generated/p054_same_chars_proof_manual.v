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
From SimpleC.EE.CAV.verify_20260620_00121421733_p054_same_chars Require Import p054_same_chars_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p054_same_chars.
Local Open Scope sac.

Lemma proof_of_p054_same_chars_entail_wit_1 : p054_same_chars_entail_wit_1.
Proof.
  pre_process.
  subst retval retval_2.
  entailer!.
  unfold same_chars_prefix, char_in; intros; lia.
Qed.

Lemma proof_of_p054_same_chars_entail_wit_2 : p054_same_chars_entail_wit_2.
Proof.
  pre_process.
  entailer!.
  unfold same_chars_prefix, char_in in *.
  intros k Hk.
  assert (Hcase : k < i \/ k = i) by lia.
  destruct Hcase as [Hlt | Heq].
  - match goal with
    | Hpre : forall k, 0 <= k < i -> In (Znth k ?s 0) ?t
      |- In (Znth _ ?s 0) ?t =>
        apply Hpre; lia
    end.
  - subst k.
    replace (Znth i l0 0) with (Znth i (l0 ++ 0 :: nil) 0)
      by (rewrite app_Znth1; lia).
    exact H2.
Qed.

Lemma proof_of_p054_same_chars_entail_wit_3 : p054_same_chars_entail_wit_3.
Proof.
  pre_process.
  entailer!.
  - unfold same_chars_prefix, char_in; intros k Hk; lia.
  - unfold same_chars_all, same_chars_prefix, char_in in *.
    intros k Hk.
    apply H15.
    lia.
Qed.

Lemma proof_of_p054_same_chars_entail_wit_4 : p054_same_chars_entail_wit_4.
Proof.
  pre_process.
  entailer!.
  unfold same_chars_prefix, char_in in *.
  intros k Hk.
  assert (Hcase : k < i \/ k = i) by lia.
  destruct Hcase as [Hlt | Heq].
  - match goal with
    | Hpre : forall k, 0 <= k < i -> In (Znth k ?s 0) ?t
      |- In (Znth _ ?s 0) ?t =>
        apply Hpre; lia
    end.
  - subst k.
    replace (Znth i l1 0) with (Znth i (l1 ++ 0 :: nil) 0)
      by (rewrite app_Znth1; lia).
    exact H2.
Qed.

Lemma proof_of_p054_same_chars_return_wit_1 : p054_same_chars_return_wit_1.
Proof.
  pre_process.
  entailer!.
  unfold problem_54_spec, bool_of.
  rewrite Z.eqb_refl.
  assert (Hi : i = n1) by lia; subst i.
  assert (Hmap : forall l, list_ascii_of_string (string_of_list l) = map ascii_of l).
  { induction l; simpl; auto. rewrite IHl; auto. }
  assert (Hsame01 : forall z, In z l0 -> In z l1).
  { intros z Hz.
    destruct (In_nth l0 z 0 Hz) as [n [Hn Hnth]].
    unfold same_chars_all, same_chars_prefix, char_in in H15.
    specialize (H15 (Z.of_nat n)).
    assert (0 <= Z.of_nat n < Zlength l0) as Hrange.
    { rewrite Zlength_correct; lia. }
    specialize (H15 Hrange).
    unfold Znth in H15.
    rewrite Nat2Z.id in H15.
    rewrite Hnth in H15.
    exact H15. }
  assert (Hsame10 : forall z, In z l1 -> In z l0).
  { intros z Hz.
    destruct (In_nth l1 z 0 Hz) as [n [Hn Hnth]].
    unfold same_chars_prefix, char_in in H16.
    specialize (H16 (Z.of_nat n)).
    assert (0 <= Z.of_nat n < Zlength l1) as Hrange.
    { rewrite Zlength_correct; lia. }
    specialize (H16 ltac:(lia)).
    unfold Znth in H16.
    rewrite Nat2Z.id in H16.
    rewrite Hnth in H16.
    exact H16. }
  split.
  - intros _ c; split; intros Hin.
    + rewrite Hmap in Hin.
      apply in_map_iff in Hin as [z [Hz Hinz]].
      rewrite Hmap.
      apply in_map_iff.
      exists z.
      split; [exact Hz | apply Hsame01; exact Hinz].
    + rewrite Hmap in Hin.
      apply in_map_iff in Hin as [z [Hz Hinz]].
      rewrite Hmap.
      apply in_map_iff.
      exists z.
      split; [exact Hz | apply Hsame10; exact Hinz].
  - intros _; reflexivity.
Qed.

Lemma proof_of_p054_same_chars_return_wit_2 : p054_same_chars_return_wit_2.
Proof.
  pre_process.
  subst retval.
  entailer!.
  unfold problem_54_spec, bool_of.
  simpl.
  split; intros Hbad.
  - discriminate.
  - exfalso.
    assert (Hmap : forall l, list_ascii_of_string (string_of_list l) = map ascii_of l).
    { induction l; simpl; auto. rewrite IHl; auto. }
    assert (Hmap_back : forall l c,
              ascii_range l ->
              In c (list_ascii_of_string (string_of_list l)) ->
              In (Z.of_nat (nat_of_ascii c)) l).
    { intros l c Hr Hin.
      rewrite Hmap in Hin.
      apply in_map_iff in Hin as [z [Hz Hinz]].
      destruct (In_nth l z 0 Hinz) as [n [Hn Hnth]].
      assert (Hzrange : 0 <= z < 256).
      { specialize (Hr (Z.of_nat n)).
        assert (0 <= Z.of_nat n < Zlength l) as Hrange.
        { rewrite Zlength_correct; lia. }
        specialize (Hr Hrange).
        unfold Znth in Hr.
        rewrite Nat2Z.id in Hr.
        rewrite Hnth in Hr.
        exact Hr. }
      assert (Z.of_nat (nat_of_ascii c) = z).
      { subst c.
        unfold ascii_of.
        rewrite nat_ascii_embedding.
        - rewrite Z2Nat.id by lia; reflexivity.
        - apply Nat2Z.inj_lt.
          rewrite Z2Nat.id by lia.
          lia. }
      rewrite H.
      exact Hinz. }
    pose (z := Znth i l1 0).
    assert (Hzrange : 0 <= z < 256).
    { subst z. apply H15. lia. }
    assert (HzIn1 : In (ascii_of z) (list_ascii_of_string (string_of_list l1))).
    { rewrite Hmap.
      apply in_map_iff.
      exists z; split; [reflexivity |].
      subst z.
      unfold Znth.
      apply nth_In.
      apply Nat2Z.inj_lt.
      rewrite Z2Nat.id by lia.
      rewrite <- Zlength_correct.
      lia. }
    specialize (Hbad (ascii_of z)) as [_ Hbad].
    specialize (Hbad HzIn1).
    specialize (Hmap_back l0 (ascii_of z) H14 Hbad) as HzIn0.
    assert (Z.of_nat (nat_of_ascii (ascii_of z)) = z).
    { unfold ascii_of.
      rewrite nat_ascii_embedding.
      - rewrite Z2Nat.id by lia; reflexivity.
      - apply Nat2Z.inj_lt.
        rewrite Z2Nat.id by lia.
        lia. }
    rewrite H in HzIn0.
    apply H1.
    replace (Znth i (l1 ++ 0 :: nil) 0) with z by (subst z; rewrite app_Znth1; lia).
    exact HzIn0.
Qed.

Lemma proof_of_p054_same_chars_return_wit_3 : p054_same_chars_return_wit_3.
Proof.
  pre_process.
  subst retval.
  entailer!.
  unfold problem_54_spec, bool_of.
  simpl.
  split; intros Hbad.
  - discriminate.
  - exfalso.
    assert (Hmap : forall l, list_ascii_of_string (string_of_list l) = map ascii_of l).
    { induction l; simpl; auto. rewrite IHl; auto. }
    assert (Hmap_back : forall l c,
              ascii_range l ->
              In c (list_ascii_of_string (string_of_list l)) ->
              In (Z.of_nat (nat_of_ascii c)) l).
    { intros l c Hr Hin.
      rewrite Hmap in Hin.
      apply in_map_iff in Hin as [z [Hz Hinz]].
      destruct (In_nth l z 0 Hinz) as [n [Hn Hnth]].
      assert (Hzrange : 0 <= z < 256).
      { specialize (Hr (Z.of_nat n)).
        assert (0 <= Z.of_nat n < Zlength l) as Hrange.
        { rewrite Zlength_correct; lia. }
        specialize (Hr Hrange).
        unfold Znth in Hr.
        rewrite Nat2Z.id in Hr.
        rewrite Hnth in Hr.
        exact Hr. }
      assert (Z.of_nat (nat_of_ascii c) = z).
      { subst c.
        unfold ascii_of.
        rewrite nat_ascii_embedding.
        - rewrite Z2Nat.id by lia; reflexivity.
        - apply Nat2Z.inj_lt.
          rewrite Z2Nat.id by lia.
          lia. }
      rewrite H.
      exact Hinz. }
    pose (z := Znth i l0 0).
    assert (Hzrange : 0 <= z < 256).
    { subst z. apply H14. lia. }
    assert (HzIn0 : In (ascii_of z) (list_ascii_of_string (string_of_list l0))).
    { rewrite Hmap.
      apply in_map_iff.
      exists z; split; [reflexivity |].
      subst z.
      unfold Znth.
      apply nth_In.
      apply Nat2Z.inj_lt.
      rewrite Z2Nat.id by lia.
      rewrite <- Zlength_correct.
      lia. }
    specialize (Hbad (ascii_of z)) as [Hbad _].
    specialize (Hbad HzIn0).
    specialize (Hmap_back l1 (ascii_of z) H15 Hbad) as HzIn1.
    assert (Z.of_nat (nat_of_ascii (ascii_of z)) = z).
    { unfold ascii_of.
      rewrite nat_ascii_embedding.
      - rewrite Z2Nat.id by lia; reflexivity.
      - apply Nat2Z.inj_lt.
        rewrite Z2Nat.id by lia.
        lia. }
    rewrite H in HzIn1.
    apply H1.
    replace (Znth i (l0 ++ 0 :: nil) 0) with z by (subst z; rewrite app_Znth1; lia).
    exact HzIn1.
Qed.

Lemma proof_of_p054_same_chars_partial_solve_wit_1_pure : p054_same_chars_partial_solve_wit_1_pure.
Proof.
  pre_process.
  entailer!.
  - destruct H8 as [Hpos Hnz]; apply Hnz; lia.
  - destruct H8 as [Hpos Hnz]; apply Hnz; lia.
  - destruct H8 as [Hpos Hnz]; intros k Hk; apply Hnz; lia.
Qed.

Lemma proof_of_p054_same_chars_partial_solve_wit_2_pure : p054_same_chars_partial_solve_wit_2_pure.
Proof.
  pre_process.
  entailer!.
  - destruct H12 as [Hpos Hnz]; apply Hnz; lia.
  - destruct H12 as [Hpos Hnz]; apply Hnz; lia.
  - destruct H12 as [Hpos Hnz]; intros k Hk; apply Hnz; lia.
Qed.
