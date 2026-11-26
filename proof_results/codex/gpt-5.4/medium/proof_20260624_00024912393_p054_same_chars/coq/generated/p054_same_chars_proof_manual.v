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
From SimpleC.EE.CAV.proof_20260624_00024912393_p054_same_chars Require Import p054_same_chars_goal.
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
  entailer!.
  - subst. cancel.
  - unfold same_chars_prefix, char_in.
    intros k Hk.
    lia.
Qed.

Lemma proof_of_p054_same_chars_entail_wit_2 : p054_same_chars_entail_wit_2.
Proof.
  pre_process.
  entailer!.
  unfold same_chars_prefix, char_in in *.
  intros k Hk.
  destruct (Z_lt_ge_dec k i).
  - apply H19. lia.
  - assert (k = i) by lia.
    subst k.
    rewrite app_Znth1 in H2 by (rewrite H10; lia).
    exact H2.
Qed.

Lemma proof_of_p054_same_chars_entail_wit_3 : p054_same_chars_entail_wit_3.
Proof.
  pre_process.
  entailer!.
  - unfold same_chars_prefix, char_in.
    intros k Hk.
    lia.
  - unfold same_chars_all, same_chars_prefix, char_in in *.
    intros k Hk.
    assert (i = n0) by lia.
    subst i.
    rewrite H4 in Hk.
    apply H13.
    lia.
Qed.

Lemma proof_of_p054_same_chars_entail_wit_4 : p054_same_chars_entail_wit_4.
Proof.
  pre_process.
  entailer!.
  unfold same_chars_prefix, char_in in *.
  intros k Hk.
  destruct (Z_lt_ge_dec k i).
  - apply H20. lia.
  - assert (k = i) by lia.
    subst k.
    rewrite app_Znth1 in H2 by (rewrite H11; lia).
    exact H2.
Qed.

Lemma proof_of_p054_same_chars_return_wit_1 : p054_same_chars_return_wit_1.
Proof.
  pre_process.
  unfold same_chars_all, same_chars_prefix, char_in in *.
  destruct H9 as [_ H9nz].
  destruct H10 as [_ H10nz].
  assert (Hsame10 : forall k : Z, 0 <= k < Zlength l1 -> In (Znth k l1 0) l0).
  {
    intros k Hk.
    assert (i = n1) by lia.
    subst i.
    rewrite H5 in Hk.
    apply H14.
    lia.
  }
  assert (Hall01 : forall z : Z, In z l0 -> In z l1).
  {
    intros z Hz.
    destruct (In_nth l0 z 0 Hz) as [n [Hn Hnth]].
    specialize (H11 (Z.of_nat n)).
    assert (Hrange : 0 <= Z.of_nat n < Zlength l0) by (rewrite Zlength_correct; lia).
    specialize (H11 Hrange).
    replace (Znth (Z.of_nat n) l0 0) with z in H11.
    - exact H11.
    - symmetry. unfold Znth. rewrite Nat2Z.id. exact Hnth.
  }
  assert (Hall10 : forall z : Z, In z l1 -> In z l0).
  {
    intros z Hz.
    destruct (In_nth l1 z 0 Hz) as [n [Hn Hnth]].
    specialize (Hsame10 (Z.of_nat n)).
    assert (Hrange : 0 <= Z.of_nat n < Zlength l1) by (rewrite Zlength_correct; lia).
    specialize (Hsame10 Hrange).
    replace (Znth (Z.of_nat n) l1 0) with z in Hsame10.
    - exact Hsame10.
    - symmetry. unfold Znth. rewrite Nat2Z.id. exact Hnth.
  }
  assert (Hmap0 : list_ascii_of_string (string_of_list l0) = map ascii_of l0).
  {
    clear - l0.
    induction l0 as [|a l0 IH]; simpl; [reflexivity | rewrite IH; reflexivity].
  }
  assert (Hmap1 : list_ascii_of_string (string_of_list l1) = map ascii_of l1).
  {
    clear - l1.
    induction l1 as [|a l1 IH]; simpl; [reflexivity | rewrite IH; reflexivity].
  }
  assert (Hspec :
    (1 =? 1)%Z = true <->
    (forall c : ascii,
      In c (list_ascii_of_string (string_of_list l0)) <->
      In c (list_ascii_of_string (string_of_list l1)))).
  {
    split.
    - intro _; rewrite Hmap0, Hmap1; intros c; split; intro Hin.
      + apply in_map_iff in Hin.
        destruct Hin as [z [<- Hz]].
        apply in_map.
        apply Hall01.
        exact Hz.
      + apply in_map_iff in Hin.
        destruct Hin as [z [<- Hz]].
        apply in_map.
        apply Hall10.
        exact Hz.
    - intro _. reflexivity.
  }
  assert (Hnz0 : forall k : Z, 0 <= k < n0 -> Znth k l0 0 <> 0).
  {
    intros k Hk.
    apply H9nz.
    rewrite H4.
    lia.
  }
  assert (Hnz1 : forall k : Z, 0 <= k < n1 -> Znth k l1 0 <> 0).
  {
    intros k Hk.
    apply H10nz.
    rewrite H5.
    lia.
  }
  entailer!.
Qed.

Lemma proof_of_p054_same_chars_return_wit_2 : p054_same_chars_return_wit_2.
Proof.
  pre_process.
  unfold same_chars_prefix, char_in in *.
  assert (Hmap0 : list_ascii_of_string (string_of_list l0) = map ascii_of l0).
  {
    clear - l0.
    induction l0 as [|a l0 IH]; simpl; [reflexivity | rewrite IH; reflexivity].
  }
  assert (Hmap1 : list_ascii_of_string (string_of_list l1) = map ascii_of l1).
  {
    clear - l1.
    induction l1 as [|a l1 IH]; simpl; [reflexivity | rewrite IH; reflexivity].
  }
  assert (Hrange0 : forall z : Z, In z l0 -> 0 <= z < 256).
  {
    intros z Hz.
    unfold ascii_range in H7.
    destruct (In_nth l0 z 0 Hz) as [n [Hn Hnth]].
    specialize (H7 (Z.of_nat n)).
    assert (Hrange : 0 <= Z.of_nat n < Zlength l0) by (rewrite Zlength_correct; lia).
    specialize (H7 Hrange).
    replace (Znth (Z.of_nat n) l0 0) with z in H7.
    - exact H7.
    - symmetry. unfold Znth. rewrite Nat2Z.id. exact Hnth.
  }
  assert (Hrange1 : 0 <= Znth i l1 0 < 256).
  {
    unfold ascii_range in H8.
    apply H8.
    rewrite H6.
    lia.
  }
  assert (Hinj : forall x y : Z, 0 <= x < 256 -> 0 <= y < 256 -> ascii_of x = ascii_of y -> x = y).
  {
    intros x y Hx Hy Heq.
    apply (f_equal nat_of_ascii) in Heq.
    rewrite !nat_ascii_embedding in Heq by lia.
    lia.
  }
  assert (Hin_cur1 : In (Znth i l1 0) l1).
  {
    unfold Znth.
    apply nth_In.
    rewrite H6.
    lia.
  }
  assert (Hspec :
    (0 =? 1)%Z = true <->
    (forall c : ascii,
      In c (list_ascii_of_string (string_of_list l0)) <->
      In c (list_ascii_of_string (string_of_list l1)))).
  {
    split.
    - discriminate.
    - intro Hall.
      exfalso.
      pose proof (proj2 (Hall (ascii_of (Znth i l1 0)))) as Hin0.
      rewrite Hmap1 in Hin0.
      assert (Hin_ascii1 : In (ascii_of (Znth i l1 0)) (map ascii_of l1)).
      { apply in_map. exact Hin_cur1. }
      specialize (Hin0 Hin_ascii1).
      rewrite Hmap0 in Hin0.
      apply in_map_iff in Hin0.
      destruct Hin0 as [z [Hz_eq Hz_in]].
      apply H2.
      apply Hinj with (x := z).
      + apply Hrange0. exact Hz_in.
      + exact Hrange1.
      + symmetry. exact Hz_eq.
  }
  entailer!.
Qed.

Lemma proof_of_p054_same_chars_return_wit_3 : p054_same_chars_return_wit_3.
Proof.
  pre_process.
  unfold same_chars_prefix, char_in in *.
  assert (Hmap0 : list_ascii_of_string (string_of_list l0) = map ascii_of l0).
  {
    clear - l0.
    induction l0 as [|a l0 IH]; simpl; [reflexivity | rewrite IH; reflexivity].
  }
  assert (Hmap1 : list_ascii_of_string (string_of_list l1) = map ascii_of l1).
  {
    clear - l1.
    induction l1 as [|a l1 IH]; simpl; [reflexivity | rewrite IH; reflexivity].
  }
  assert (Hrange1 : forall z : Z, In z l1 -> 0 <= z < 256).
  {
    intros z Hz.
    unfold ascii_range in H8.
    destruct (In_nth l1 z 0 Hz) as [n [Hn Hnth]].
    specialize (H8 (Z.of_nat n)).
    assert (Hrange : 0 <= Z.of_nat n < Zlength l1) by (rewrite Zlength_correct; lia).
    specialize (H8 Hrange).
    replace (Znth (Z.of_nat n) l1 0) with z in H8.
    - exact H8.
    - symmetry. unfold Znth. rewrite Nat2Z.id. exact Hnth.
  }
  assert (Hrange0 : 0 <= Znth i l0 0 < 256).
  {
    unfold ascii_range in H7.
    apply H7.
    rewrite H5.
    lia.
  }
  assert (Hinj : forall x y : Z, 0 <= x < 256 -> 0 <= y < 256 -> ascii_of x = ascii_of y -> x = y).
  {
    intros x y Hx Hy Heq.
    apply (f_equal nat_of_ascii) in Heq.
    rewrite !nat_ascii_embedding in Heq by lia.
    lia.
  }
  assert (Hin_cur0 : In (Znth i l0 0) l0).
  {
    unfold Znth.
    apply nth_In.
    rewrite H5.
    lia.
  }
  assert (Hspec :
    (0 =? 1)%Z = true <->
    (forall c : ascii,
      In c (list_ascii_of_string (string_of_list l0)) <->
      In c (list_ascii_of_string (string_of_list l1)))).
  {
    split.
    - discriminate.
    - intro Hall.
      exfalso.
      pose proof (proj1 (Hall (ascii_of (Znth i l0 0)))) as Hin1.
      rewrite Hmap0 in Hin1.
      assert (Hin_ascii0 : In (ascii_of (Znth i l0 0)) (map ascii_of l0)).
      { apply in_map. exact Hin_cur0. }
      specialize (Hin1 Hin_ascii0).
      rewrite Hmap1 in Hin1.
      apply in_map_iff in Hin1.
      destruct Hin1 as [z [Hz_eq Hz_in]].
      apply H2.
      apply Hinj with (x := z).
      + apply Hrange1. exact Hz_in.
      + exact Hrange0.
      + symmetry. exact Hz_eq.
  }
  entailer!.
Qed.

Lemma proof_of_p054_same_chars_partial_solve_wit_1_pure : p054_same_chars_partial_solve_wit_1_pure.
Proof.
  pre_process.
  repeat match goal with
         | H: no_zero _ |- _ => unfold no_zero in H
         end.
  repeat split; auto; try lia.
  - intros k Hk.
    eauto.
  - split.
    + eapply H9.
      rewrite H4.
      lia.
    + eapply H9.
      rewrite H4.
      lia.
Qed.

Lemma proof_of_p054_same_chars_partial_solve_wit_2_pure : p054_same_chars_partial_solve_wit_2_pure.
Proof.
  pre_process.
  repeat match goal with
         | H: no_zero _ |- _ => unfold no_zero in H
         end.
  repeat split; auto; try lia.
  - intros k Hk.
    eauto.
  - split.
    + eapply H10.
      rewrite H5.
      lia.
    + eapply H10.
      rewrite H5.
      lia.
Qed.

Lemma proof_of_p054_same_chars_partial_solve_wit_4_pure : p054_same_chars_partial_solve_wit_4_pure.
Proof.
  pre_process.
  repeat match goal with
         | H: no_zero _ |- _ => unfold no_zero in H
         end.
  repeat split; auto; try lia.
  - intros k Hk.
    eauto.
  - split.
    + eapply H10.
      rewrite H5.
      lia.
    + eapply H10.
      rewrite H5.
      lia.
Qed.

Lemma proof_of_p054_same_chars_partial_solve_wit_6_pure : p054_same_chars_partial_solve_wit_6_pure.
Proof.
  pre_process.
  repeat match goal with
         | H: no_zero _ |- _ => unfold no_zero in H
         end.
  repeat split; auto; try lia.
  - intros k Hk.
    eauto.
  - split.
    + eapply H9.
      rewrite H4.
      lia.
    + eapply H9.
      rewrite H4.
      lia.
Qed.
