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
From SimpleC.EE.CAV.verify_20260628_00192527494_p163_generate_integers Require Import p163_generate_integers_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import ListNotations.
Import naive_C_Rules.
Require Import p163_generate_integers.
Local Open Scope sac.
Close Scope string_scope.

Ltac solve_candidates a :=
  try (destruct (Z.leb_spec a 2); try lia);
  try (destruct (Z.leb_spec a 4); try lia);
  try (destruct (Z.leb_spec a 6); try lia);
  try (destruct (Z.leb_spec a 8); try lia);
  unfold generate_prefix_list, digit_candidates;
  simpl;
  repeat match goal with
  | [ |- context [(a <=? 2)] ] =>
      let H := fresh in
      try (assert (H: (a <=? 2) = true) by (apply Z.leb_le; lia); rewrite H);
      try (assert (H: (a <=? 2) = false) by (apply Z.leb_gt; lia); rewrite H)
  | [ |- context [(a <=? 4)] ] =>
      let H := fresh in
      try (assert (H: (a <=? 4) = true) by (apply Z.leb_le; lia); rewrite H);
      try (assert (H: (a <=? 4) = false) by (apply Z.leb_gt; lia); rewrite H)
  | [ |- context [(a <=? 6)] ] =>
      let H := fresh in
      try (assert (H: (a <=? 6) = true) by (apply Z.leb_le; lia); rewrite H);
      try (assert (H: (a <=? 6) = false) by (apply Z.leb_gt; lia); rewrite H)
  | [ |- context [(a <=? 8)] ] =>
      let H := fresh in
      try (assert (H: (a <=? 8) = true) by (apply Z.leb_le; lia); rewrite H);
      try (assert (H: (a <=? 8) = false) by (apply Z.leb_gt; lia); rewrite H)
  end;
  simpl; try reflexivity;
  repeat (try rewrite Zlength_nil; try rewrite Zlength_cons);
  try lia.

Goal p163_generate_integers_entail_wit_2_1.
unfold p163_generate_integers_entail_wit_2_1.
pre_process.
Exists (app output_l_2 (i :: nil)).
entailer!.
- unfold generate_prefix. split; [lia |].
  assert (Hi_val: i = 2 \/ i = 4 \/ i = 6 \/ i = 8).
  { assert (0 < i < 10) by lia.
    assert (Henum: i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8 \/ i = 9) by lia.
    destruct Henum as [Hi | [Hi | [Hi | [Hi | [Hi | [Hi | [Hi | [Hi | Hi]]]]]]]].
    all: subst i; compute in H; try discriminate; auto. }
  assert (Hstep: generate_prefix_list a (i + 1) = generate_prefix_list a i ++ [i]).
  { destruct Hi_val as [Hi1 | Hival2].
    - subst i. solve_candidates a.
    - destruct Hival2 as [Hi2 | Hival3].
      + subst i. solve_candidates a.
      + destruct Hival3 as [Hi3 | Hi4].
        * subst i. solve_candidates a.
        * subst i. solve_candidates a. }
  rewrite Hstep. destruct H16 as [_ H16]. rewrite H16. reflexivity.
- rewrite Zlength_app. rewrite Zlength_cons. rewrite Zlength_nil. lia.
- assert (Hi_val: i = 2 \/ i = 4 \/ i = 6 \/ i = 8).
  { assert (0 < i < 10) by lia.
    assert (Henum: i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8 \/ i = 9) by lia.
    destruct Henum as [Hi | [Hi | [Hi | [Hi | [Hi | [Hi | [Hi | [Hi | Hi]]]]]]]].
    all: subst i; compute in H; try discriminate; auto. }
  assert (Hlen: Zlength (generate_prefix_list a i) <= 3).
  { destruct Hi_val as [Hi1 | Hival2].
    - subst i. solve_candidates a.
    - destruct Hival2 as [Hi2 | Hival3].
      + subst i. solve_candidates a.
      + destruct Hival3 as [Hi3 | Hi4].
        * subst i. solve_candidates a.
        * subst i. solve_candidates a. }
  destruct H16 as [_ H16eq].
  rewrite H16eq in H15.
  rewrite H15.
  lia.
Qed.
