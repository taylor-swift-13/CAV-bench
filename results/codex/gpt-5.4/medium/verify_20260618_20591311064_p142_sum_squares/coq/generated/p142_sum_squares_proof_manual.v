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
From SimpleC.EE.CAV.verify_20260618_20591311064_p142_sum_squares Require Import p142_sum_squares_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p142_sum_squares.
Local Open Scope sac.

Lemma proof_of_p142_sum_squares_safety_wit_6 : p142_sum_squares_safety_wit_6.
Proof.
  pre_process.
  destruct H5 as [Hrange _].
  specialize (Hrange i).
  assert (Hidx : 0 <= i < Zlength input_l) by (rewrite <- H3; lia).
  specialize (Hrange Hidx).
  destruct Hrange as [_ [_ Hstep]].
  unfold transformed_value in Hstep.
  rewrite H in Hstep.
  rewrite Z.eqb_refl in Hstep.
  rewrite <- H8 in Hstep.
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p142_sum_squares_safety_wit_7 : p142_sum_squares_safety_wit_7.
Proof.
  pre_process.
  destruct H5 as [Hrange _].
  specialize (Hrange i).
  assert (Hidx : 0 <= i < Zlength input_l) by (rewrite <- H3; lia).
  specialize (Hrange Hidx).
  destruct Hrange as [Hsqr _].
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p142_sum_squares_safety_wit_11 : p142_sum_squares_safety_wit_11.
Proof.
  pre_process.
  destruct H6 as [Hrange _].
  specialize (Hrange i).
  assert (Hidx : 0 <= i < Zlength input_l) by (rewrite <- H4; lia).
  specialize (Hrange Hidx).
  destruct Hrange as [_ [_ Hstep]].
  unfold transformed_value in Hstep.
  assert (Hneq3 : ((Z.rem i 3) =? 0)%Z = false) by (apply Z.eqb_neq; exact H0).
  rewrite Hneq3 in Hstep.
  rewrite H in Hstep.
  rewrite Z.eqb_refl in Hstep.
  rewrite <- H9 in Hstep.
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p142_sum_squares_safety_wit_12 : p142_sum_squares_safety_wit_12.
Proof.
  pre_process.
  destruct H6 as [Hrange _].
  specialize (Hrange i).
  assert (Hidx : 0 <= i < Zlength input_l) by (rewrite <- H4; lia).
  specialize (Hrange Hidx).
  destruct Hrange as [_ [Hcube _]].
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p142_sum_squares_safety_wit_13 : p142_sum_squares_safety_wit_13.
Proof.
  pre_process.
  destruct H6 as [Hrange _].
  specialize (Hrange i).
  assert (Hidx : 0 <= i < Zlength input_l) by (rewrite <- H4; lia).
  specialize (Hrange Hidx).
  destruct Hrange as [Hsqr _].
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p142_sum_squares_safety_wit_17 : p142_sum_squares_safety_wit_17.
Proof.
  pre_process.
  destruct H6 as [Hrange _].
  specialize (Hrange i).
  assert (Hidx : 0 <= i < Zlength input_l) by (rewrite <- H4; lia).
  specialize (Hrange Hidx).
  destruct Hrange as [_ [_ Hstep]].
  unfold transformed_value in Hstep.
  assert (Hneq3 : ((Z.rem i 3) =? 0)%Z = false) by (apply Z.eqb_neq; exact H0).
  assert (Hneq4 : ((Z.rem i 4) =? 0)%Z = false) by (apply Z.eqb_neq; exact H).
  rewrite Hneq3 in Hstep.
  rewrite Hneq4 in Hstep.
  rewrite <- H9 in Hstep.
  split_pures; dump_pre_spatial; lia.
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
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite H8.
      unfold transformed_prefix_sum.
      rewrite (sublist_split 0 (i + 1) i input_l) by lia.
      rewrite (sublist_single 0 i input_l) by lia.
      assert (Happend :
        forall pref start x,
          transformed_sum_from (pref ++ x :: nil) start =
          transformed_sum_from pref start + transformed_value (start + Zlength pref) x).
      {
        intros pref.
        induction pref as [|a pref IH]; intros start x; simpl.
        - rewrite Zlength_nil. rewrite Z.add_0_r. replace (start + 0) with start by lia. reflexivity.
        - rewrite IH.
          replace (start + Zlength (a :: pref)) with ((start + 1) + Zlength pref) by
            (rewrite Zlength_cons; lia).
          lia.
      }
      rewrite Happend.
      replace (0 + Zlength (sublist 0 i input_l)) with i by
        (rewrite Zlength_correct, sublist_length; lia).
      unfold transformed_value.
      replace ((i % 3 =? 0)%Z) with true by
        (symmetry; apply Z.eqb_eq; exact H).
      reflexivity.
Qed.

Lemma proof_of_p142_sum_squares_entail_wit_2_2 : p142_sum_squares_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite H9.
      unfold transformed_prefix_sum.
      rewrite (sublist_split 0 (i + 1) i input_l) by lia.
      rewrite (sublist_single 0 i input_l) by lia.
      assert (Happend :
        forall pref start x,
          transformed_sum_from (pref ++ x :: nil) start =
          transformed_sum_from pref start + transformed_value (start + Zlength pref) x).
      {
        intros pref.
        induction pref as [|a pref IH]; intros start x; simpl.
        - rewrite Zlength_nil. rewrite Z.add_0_r. replace (start + 0) with start by lia. reflexivity.
        - rewrite IH.
          replace (start + Zlength (a :: pref)) with ((start + 1) + Zlength pref) by
            (rewrite Zlength_cons; lia).
          lia.
      }
      rewrite Happend.
      replace (0 + Zlength (sublist 0 i input_l)) with i by
        (rewrite Zlength_correct, sublist_length; lia).
      unfold transformed_value.
      replace ((i % 3 =? 0)%Z) with false by
        (symmetry; apply Z.eqb_neq; exact H0).
      replace ((i % 4 =? 0)%Z) with true by
        (symmetry; apply Z.eqb_eq; exact H).
      reflexivity.
Qed.

Lemma proof_of_p142_sum_squares_entail_wit_2_3 : p142_sum_squares_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite H9.
      unfold transformed_prefix_sum.
      rewrite (sublist_split 0 (i + 1) i input_l) by lia.
      rewrite (sublist_single 0 i input_l) by lia.
      assert (Happend :
        forall pref start x,
          transformed_sum_from (pref ++ x :: nil) start =
          transformed_sum_from pref start + transformed_value (start + Zlength pref) x).
      {
        intros pref.
        induction pref as [|a pref IH]; intros start x; simpl.
        - rewrite Zlength_nil. rewrite Z.add_0_r. replace (start + 0) with start by lia. reflexivity.
        - rewrite IH.
          replace (start + Zlength (a :: pref)) with ((start + 1) + Zlength pref) by
            (rewrite Zlength_cons; lia).
          lia.
      }
      rewrite Happend.
      replace (0 + Zlength (sublist 0 i input_l)) with i by
        (rewrite Zlength_correct, sublist_length; lia).
      unfold transformed_value.
      replace ((i % 3 =? 0)%Z) with false by
        (symmetry; apply Z.eqb_neq; exact H0).
      replace ((i % 4 =? 0)%Z) with false by
        (symmetry; apply Z.eqb_neq; exact H).
      reflexivity.
Qed.

Lemma proof_of_p142_sum_squares_return_wit_1 : p142_sum_squares_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - dump_pre_spatial.
    unfold problem_142_spec.
    rewrite H7.
    assert (Hi : i = lst_size_pre) by lia.
    subst i.
    unfold transformed_prefix_sum.
    rewrite H2.
    rewrite (sublist_self input_l (Zlength input_l)) by reflexivity.
    reflexivity.
Qed.
