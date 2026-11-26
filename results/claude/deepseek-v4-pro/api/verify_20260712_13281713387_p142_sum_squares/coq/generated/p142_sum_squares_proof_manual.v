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
From SimpleC.EE.CAV.verify_20260712_13281713387_p142_sum_squares Require Import p142_sum_squares_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p142_sum_squares.
Local Open Scope sac.

(* Helper lemma: transformed_sum_from distributes over snoc *)
Lemma transformed_sum_from_snoc: forall (l : list Z) (z start : Z),
  transformed_sum_from (l ++ (z :: nil)) start =
  transformed_sum_from l start + transformed_value (start + Zlength l) z.
Proof.
  induction l; intros; simpl.
  - unfold Zlength. simpl. rewrite (Z.add_0_r (transformed_value start z)). replace (start + 0) with start by lia. reflexivity.
  - rewrite IHl. rewrite Zlength_cons. replace (Z.succ (Zlength l)) with (Zlength l + 1) by lia. replace (start + (Zlength l + 1)) with (start + 1 + Zlength l) by lia. rewrite Z.add_assoc. reflexivity.
Qed.

(* Helper lemma: transformed_prefix_sum step property *)
Lemma transformed_prefix_sum_succ: forall (l : list Z) (i : Z),
  0 <= i < Zlength l ->
  transformed_prefix_sum (i+1) l =
  transformed_value i (Znth i l 0) + transformed_prefix_sum i l.
Proof.
  intros l i H.
  unfold transformed_prefix_sum.
  rewrite (sublist_split 0 (i+1) i l) by lia.
  rewrite (sublist_single 0 i l) by lia.
  simpl.
  rewrite transformed_sum_from_snoc.
  rewrite Zlength_sublist0 by lia.
  rewrite Z.add_0_l.
  rewrite Z.add_comm. reflexivity.
Qed.

(* Helper: unfold transformed_value based on modulo conditions *)
Lemma transformed_value_rem3_0: forall i x,
  Z.rem i 3 = 0 -> transformed_value i x = x * x.
Proof.
  intros. unfold transformed_value.
  rewrite H. reflexivity.
Qed.

Lemma transformed_value_rem4_0_rem3_ne_0: forall i x,
  Z.rem i 4 = 0 -> Z.rem i 3 <> 0 -> transformed_value i x = x * x * x.
Proof.
  intros. unfold transformed_value.
  rewrite H.
  destruct (Z.eqb (Z.rem i 3) 0) eqn:Hrem3.
  - apply Z.eqb_eq in Hrem3. exfalso. apply H0. exact Hrem3.
  - reflexivity.
Qed.

Lemma transformed_value_rem4_ne_0_rem3_ne_0: forall i x,
  Z.rem i 4 <> 0 -> Z.rem i 3 <> 0 -> transformed_value i x = x.
Proof.
  intros. unfold transformed_value.
  destruct (Z.eqb (Z.rem i 3) 0) eqn:Hrem3.
  - apply Z.eqb_eq in Hrem3. exfalso. apply H0. exact Hrem3.
  - destruct (Z.eqb (Z.rem i 4) 0) eqn:Hrem4.
    + apply Z.eqb_eq in Hrem4. exfalso. apply H. exact Hrem4.
    + reflexivity.
Qed.

(* Tactic to get a hypothesis by matching its type *)
Ltac get_hyp pattern :=
  lazymatch goal with
  | H: pattern |- _ => H
  end.

Lemma proof_of_p142_sum_squares_safety_wit_6 : p142_sum_squares_safety_wit_6.
Proof.
  pre_process.
  apply _derivable1_andp_intros.
  - apply dump_spatial_left.
    let Hrange := get_hyp (sum_squares_int_range input_l) in
    destruct Hrange as [Hrange1 Hrange2];
    let Hilt := get_hyp (i < lst_size_pre) in
    let Hlen := get_hyp (lst_size_pre = Zlength input_l) in
    let Hi0 := get_hyp (0 <= i) in
    assert (Hi_range : 0 <= i < Zlength input_l) by lia;
    specialize (Hrange1 i Hi_range);
    destruct Hrange1 as [Hsq [Hcube Hsum]];
    let Hmod := get_hyp (Z.rem i 3 = 0) in
    rewrite (transformed_value_rem3_0 i (Znth i input_l 0) Hmod) in Hsum;
    let Hsum_eq := get_hyp (sum = transformed_prefix_sum i input_l) in
    rewrite <- Hsum_eq in Hsum;
    lia.
  - apply dump_spatial_left.
    let Hrange := get_hyp (sum_squares_int_range input_l) in
    destruct Hrange as [Hrange1 Hrange2];
    let Hilt := get_hyp (i < lst_size_pre) in
    let Hlen := get_hyp (lst_size_pre = Zlength input_l) in
    let Hi0 := get_hyp (0 <= i) in
    assert (Hi_range : 0 <= i < Zlength input_l) by lia;
    specialize (Hrange1 i Hi_range);
    destruct Hrange1 as [Hsq [Hcube Hsum]];
    let Hmod := get_hyp (Z.rem i 3 = 0) in
    rewrite (transformed_value_rem3_0 i (Znth i input_l 0) Hmod) in Hsum;
    let Hsum_eq := get_hyp (sum = transformed_prefix_sum i input_l) in
    rewrite <- Hsum_eq in Hsum;
    lia.
Qed.

Lemma proof_of_p142_sum_squares_safety_wit_7 : p142_sum_squares_safety_wit_7.
Proof.
  pre_process.
  apply _derivable1_andp_intros.
  - apply dump_spatial_left.
    let Hrange := get_hyp (sum_squares_int_range input_l) in
    destruct Hrange as [Hrange1 Hrange2];
    let Hilt := get_hyp (i < lst_size_pre) in
    let Hlen := get_hyp (lst_size_pre = Zlength input_l) in
    let Hi0 := get_hyp (0 <= i) in
    assert (Hi_range : 0 <= i < Zlength input_l) by lia;
    specialize (Hrange1 i Hi_range);
    destruct Hrange1 as [Hsq [Hcube Hsum]];
    lia.
  - apply dump_spatial_left.
    let Hrange := get_hyp (sum_squares_int_range input_l) in
    destruct Hrange as [Hrange1 Hrange2];
    let Hilt := get_hyp (i < lst_size_pre) in
    let Hlen := get_hyp (lst_size_pre = Zlength input_l) in
    let Hi0 := get_hyp (0 <= i) in
    assert (Hi_range : 0 <= i < Zlength input_l) by lia;
    specialize (Hrange1 i Hi_range);
    destruct Hrange1 as [Hsq [Hcube Hsum]];
    lia.
Qed.

Lemma proof_of_p142_sum_squares_safety_wit_11 : p142_sum_squares_safety_wit_11.
Proof.
  pre_process.
  apply _derivable1_andp_intros.
  - apply dump_spatial_left.
    let Hrange := get_hyp (sum_squares_int_range input_l) in
    destruct Hrange as [Hrange1 Hrange2];
    let Hilt := get_hyp (i < lst_size_pre) in
    let Hlen := get_hyp (lst_size_pre = Zlength input_l) in
    let Hi0 := get_hyp (0 <= i) in
    assert (Hi_range : 0 <= i < Zlength input_l) by lia;
    specialize (Hrange1 i Hi_range);
    destruct Hrange1 as [Hsq [Hcube Hsum]];
    let Hmod4 := get_hyp (Z.rem i 4 = 0) in
    let Hmod3_ne := get_hyp (Z.rem i 3 <> 0) in
    rewrite (transformed_value_rem4_0_rem3_ne_0 i (Znth i input_l 0) Hmod4 Hmod3_ne) in Hsum;
    let Hsum_eq := get_hyp (sum = transformed_prefix_sum i input_l) in
    rewrite <- Hsum_eq in Hsum;
    lia.
  - apply dump_spatial_left.
    let Hrange := get_hyp (sum_squares_int_range input_l) in
    destruct Hrange as [Hrange1 Hrange2];
    let Hilt := get_hyp (i < lst_size_pre) in
    let Hlen := get_hyp (lst_size_pre = Zlength input_l) in
    let Hi0 := get_hyp (0 <= i) in
    assert (Hi_range : 0 <= i < Zlength input_l) by lia;
    specialize (Hrange1 i Hi_range);
    destruct Hrange1 as [Hsq [Hcube Hsum]];
    let Hmod4 := get_hyp (Z.rem i 4 = 0) in
    let Hmod3_ne := get_hyp (Z.rem i 3 <> 0) in
    rewrite (transformed_value_rem4_0_rem3_ne_0 i (Znth i input_l 0) Hmod4 Hmod3_ne) in Hsum;
    let Hsum_eq := get_hyp (sum = transformed_prefix_sum i input_l) in
    rewrite <- Hsum_eq in Hsum;
    lia.
Qed.

Lemma proof_of_p142_sum_squares_safety_wit_12 : p142_sum_squares_safety_wit_12.
Proof.
  pre_process.
  apply _derivable1_andp_intros.
  - apply dump_spatial_left.
    let Hrange := get_hyp (sum_squares_int_range input_l) in
    destruct Hrange as [Hrange1 Hrange2];
    let Hilt := get_hyp (i < lst_size_pre) in
    let Hlen := get_hyp (lst_size_pre = Zlength input_l) in
    let Hi0 := get_hyp (0 <= i) in
    assert (Hi_range : 0 <= i < Zlength input_l) by lia;
    specialize (Hrange1 i Hi_range);
    destruct Hrange1 as [Hsq [Hcube Hsum]];
    lia.
  - apply dump_spatial_left.
    let Hrange := get_hyp (sum_squares_int_range input_l) in
    destruct Hrange as [Hrange1 Hrange2];
    let Hilt := get_hyp (i < lst_size_pre) in
    let Hlen := get_hyp (lst_size_pre = Zlength input_l) in
    let Hi0 := get_hyp (0 <= i) in
    assert (Hi_range : 0 <= i < Zlength input_l) by lia;
    specialize (Hrange1 i Hi_range);
    destruct Hrange1 as [Hsq [Hcube Hsum]];
    lia.
Qed.

Lemma proof_of_p142_sum_squares_safety_wit_13 : p142_sum_squares_safety_wit_13.
Proof.
  pre_process.
  apply _derivable1_andp_intros.
  - apply dump_spatial_left.
    let Hrange := get_hyp (sum_squares_int_range input_l) in
    destruct Hrange as [Hrange1 Hrange2];
    let Hilt := get_hyp (i < lst_size_pre) in
    let Hlen := get_hyp (lst_size_pre = Zlength input_l) in
    let Hi0 := get_hyp (0 <= i) in
    assert (Hi_range : 0 <= i < Zlength input_l) by lia;
    specialize (Hrange1 i Hi_range);
    destruct Hrange1 as [Hsq [Hcube Hsum]];
    lia.
  - apply dump_spatial_left.
    let Hrange := get_hyp (sum_squares_int_range input_l) in
    destruct Hrange as [Hrange1 Hrange2];
    let Hilt := get_hyp (i < lst_size_pre) in
    let Hlen := get_hyp (lst_size_pre = Zlength input_l) in
    let Hi0 := get_hyp (0 <= i) in
    assert (Hi_range : 0 <= i < Zlength input_l) by lia;
    specialize (Hrange1 i Hi_range);
    destruct Hrange1 as [Hsq [Hcube Hsum]];
    lia.
Qed.

Lemma proof_of_p142_sum_squares_safety_wit_17 : p142_sum_squares_safety_wit_17.
Proof.
  pre_process.
  apply _derivable1_andp_intros.
  - apply dump_spatial_left.
    let Hrange := get_hyp (sum_squares_int_range input_l) in
    destruct Hrange as [Hrange1 Hrange2];
    let Hilt := get_hyp (i < lst_size_pre) in
    let Hlen := get_hyp (lst_size_pre = Zlength input_l) in
    let Hi0 := get_hyp (0 <= i) in
    assert (Hi_range : 0 <= i < Zlength input_l) by lia;
    specialize (Hrange1 i Hi_range);
    destruct Hrange1 as [Hsq [Hcube Hsum]];
    let Hmod4_ne := get_hyp (Z.rem i 4 <> 0) in
    let Hmod3_ne := get_hyp (Z.rem i 3 <> 0) in
    rewrite (transformed_value_rem4_ne_0_rem3_ne_0 i (Znth i input_l 0) Hmod4_ne Hmod3_ne) in Hsum;
    let Hsum_eq := get_hyp (sum = transformed_prefix_sum i input_l) in
    rewrite <- Hsum_eq in Hsum;
    lia.
  - apply dump_spatial_left.
    let Hrange := get_hyp (sum_squares_int_range input_l) in
    destruct Hrange as [Hrange1 Hrange2];
    let Hilt := get_hyp (i < lst_size_pre) in
    let Hlen := get_hyp (lst_size_pre = Zlength input_l) in
    let Hi0 := get_hyp (0 <= i) in
    assert (Hi_range : 0 <= i < Zlength input_l) by lia;
    specialize (Hrange1 i Hi_range);
    destruct Hrange1 as [Hsq [Hcube Hsum]];
    let Hmod4_ne := get_hyp (Z.rem i 4 <> 0) in
    let Hmod3_ne := get_hyp (Z.rem i 3 <> 0) in
    rewrite (transformed_value_rem4_ne_0_rem3_ne_0 i (Znth i input_l 0) Hmod4_ne Hmod3_ne) in Hsum;
    let Hsum_eq := get_hyp (sum = transformed_prefix_sum i input_l) in
    rewrite <- Hsum_eq in Hsum;
    lia.
Qed.

Lemma proof_of_p142_sum_squares_entail_wit_1 : p142_sum_squares_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p142_sum_squares_entail_wit_2_1 : p142_sum_squares_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. let H := get_hyp (0 <= lst_size_pre) in exact H.
    + dump_pre_spatial. let H := get_hyp (lst_size_pre < INT_MAX) in exact H.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. let H := get_hyp (lst_size_pre = Zlength input_l) in exact H.
    + dump_pre_spatial.
      let Hsum := get_hyp (sum = transformed_prefix_sum i input_l) in rewrite Hsum;
      rewrite (transformed_prefix_sum_succ input_l i) by
        (let Hilt := get_hyp (i < lst_size_pre) in
         let Hi0 := get_hyp (0 <= i) in
         let Hlen2 := get_hyp (lst_size_pre = Zlength input_l) in
         lia);
      let Hmod := get_hyp (Z.rem i 3 = 0) in
      rewrite (transformed_value_rem3_0 i (Znth i input_l 0) Hmod);
      ring.
    + dump_pre_spatial. let H := get_hyp (sum_squares_int_range input_l) in exact H.
Qed.

Lemma proof_of_p142_sum_squares_entail_wit_2_2 : p142_sum_squares_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. let H := get_hyp (0 <= lst_size_pre) in exact H.
    + dump_pre_spatial. let H := get_hyp (lst_size_pre < INT_MAX) in exact H.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. let H := get_hyp (lst_size_pre = Zlength input_l) in exact H.
    + dump_pre_spatial.
      let Hsum := get_hyp (sum = transformed_prefix_sum i input_l) in rewrite Hsum;
      rewrite (transformed_prefix_sum_succ input_l i) by
        (let Hilt := get_hyp (i < lst_size_pre) in
         let Hi0 := get_hyp (0 <= i) in
         let Hlen2 := get_hyp (lst_size_pre = Zlength input_l) in
         lia);
      let Hmod4 := get_hyp (Z.rem i 4 = 0) in
      let Hmod3_ne := get_hyp (Z.rem i 3 <> 0) in
      rewrite (transformed_value_rem4_0_rem3_ne_0 i (Znth i input_l 0) Hmod4 Hmod3_ne);
      ring.
    + dump_pre_spatial. let H := get_hyp (sum_squares_int_range input_l) in exact H.
Qed.

Lemma proof_of_p142_sum_squares_entail_wit_2_3 : p142_sum_squares_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. let H := get_hyp (0 <= lst_size_pre) in exact H.
    + dump_pre_spatial. let H := get_hyp (lst_size_pre < INT_MAX) in exact H.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. let H := get_hyp (lst_size_pre = Zlength input_l) in exact H.
    + dump_pre_spatial.
      let Hsum := get_hyp (sum = transformed_prefix_sum i input_l) in rewrite Hsum;
      rewrite (transformed_prefix_sum_succ input_l i) by
        (let Hilt := get_hyp (i < lst_size_pre) in
         let Hi0 := get_hyp (0 <= i) in
         let Hlen2 := get_hyp (lst_size_pre = Zlength input_l) in
         lia);
      let Hmod4_ne := get_hyp (Z.rem i 4 <> 0) in
      let Hmod3_ne := get_hyp (Z.rem i 3 <> 0) in
      rewrite (transformed_value_rem4_ne_0_rem3_ne_0 i (Znth i input_l 0) Hmod4_ne Hmod3_ne);
      ring.
    + dump_pre_spatial. let H := get_hyp (sum_squares_int_range input_l) in exact H.
Qed.

Lemma proof_of_p142_sum_squares_return_wit_1 : p142_sum_squares_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - dump_pre_spatial.
    let Hi_ge := get_hyp (i >= lst_size_pre) in
    let Hi_le := get_hyp (i <= lst_size_pre) in
    assert (Hi : i = lst_size_pre) by lia;
    subst i;
    let Hsum := get_hyp (sum = transformed_prefix_sum lst_size_pre input_l) in rewrite Hsum;
    unfold problem_142_spec, transformed_prefix_sum;
    let Hlen := get_hyp (lst_size_pre = Zlength input_l) in
    rewrite (sublist_self input_l lst_size_pre Hlen);
    reflexivity.
Qed.