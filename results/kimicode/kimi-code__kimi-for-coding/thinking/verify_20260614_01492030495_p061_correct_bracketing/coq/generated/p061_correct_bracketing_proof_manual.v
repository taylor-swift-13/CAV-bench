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
From SimpleC.EE.CAV.verify_20260614_01492030495_p061_correct_bracketing Require Import p061_correct_bracketing_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p061_correct_bracketing.
Local Open Scope sac.

Lemma paren_level_upto_0 : forall l, paren_level_upto 0 l = 0.
Proof.
  intros l. unfold paren_level_upto. simpl. reflexivity.
Qed.

Lemma paren_level_upto_S :
  forall i l,
    0 <= i < Zlength l ->
    paren_level_upto (i + 1) l = paren_level_upto i l + paren_delta (Znth i l 0).
Proof.
  intros i l Hi.
  unfold paren_level_upto.
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
  simpl.
  replace (Z.of_nat (Z.to_nat i)) with i by lia.
  reflexivity.
Qed.

Lemma paren_nonnegative_prefix_extend :
  forall i l,
    0 <= i < Zlength l ->
    paren_nonnegative_prefix i l ->
    0 <= paren_level_upto (i + 1) l ->
    paren_nonnegative_prefix (i + 1) l.
Proof.
  intros i l Hi Hnn Hlevel.
  unfold paren_nonnegative_prefix in *.
  intros k Hk.
  destruct (Z.eq_dec k i).
  - subst. assumption.
  - apply Hnn. lia.
Qed.

Lemma problem_61_pre_Znth :
  forall l i,
    problem_61_pre l ->
    0 <= i < Zlength l ->
    Znth i l 0 = 40 \/ Znth i l 0 = 41.
Proof.
  intros l i Hpre Hi.
  assert (Hin : In (Znth i l 0) l).
  { unfold Znth. apply nth_In. rewrite Zlength_correct in Hi. lia. }
  unfold problem_61_pre in Hpre.
  rewrite Forall_forall in Hpre.
  apply Hpre. apply Hin.
Qed.

Lemma paren_balanced_spec_pos :
  forall l,
    paren_level_upto (Zlength l) l = 0 ->
    paren_nonnegative_prefix (Zlength l) l ->
    problem_61_spec l 1.
Proof.
  intros l H1 H2.
  unfold problem_61_spec, bool_of.
  split.
  - intros _. unfold paren_balanced. tauto.
  - intros _. reflexivity.
Qed.

Lemma paren_balanced_spec_neg_level :
  forall l i level,
    0 <= i < Zlength l ->
    level = paren_level_upto i l ->
    level - 1 < 0 ->
    Znth i l 0 = 41 ->
    problem_61_spec l 0.
Proof.
  intros l i level Hi Hlevel Hneg Hchar.
  unfold problem_61_spec, bool_of.
  split.
  - intros H. discriminate H.
  - intros Hcontra.
    unfold paren_balanced in Hcontra.
    destruct Hcontra as [Htotal Hnn].
    unfold paren_nonnegative_prefix in Hnn.
    assert (Hneg' : paren_level_upto (i + 1) l < 0).
    {
      rewrite paren_level_upto_S by lia.
      rewrite Hchar.
      rewrite <- Hlevel.
      unfold paren_delta.
      simpl.
      lia.
    }
    assert (Hcontra' : 0 <= paren_level_upto (i + 1) l).
    { apply Hnn. lia. }
    lia.
Qed.

Lemma paren_balanced_spec_neg_total :
  forall l level,
    level = paren_level_upto (Zlength l) l ->
    level <> 0 ->
    problem_61_spec l 0.
Proof.
  intros l level Hlevel Hneq.
  unfold problem_61_spec, bool_of.
  split.
  - intros H. discriminate H.
  - intros Hcontra.
    unfold paren_balanced in Hcontra.
    destruct Hcontra as [Htotal Hnn].
    lia.
Qed.

Lemma proof_of_p061_correct_bracketing_entail_wit_1 : p061_correct_bracketing_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. rewrite paren_level_upto_0. reflexivity.
    + dump_pre_spatial. unfold paren_nonnegative_prefix. intros k Hk. lia.
Qed.

Lemma proof_of_p061_correct_bracketing_entail_wit_2_1 : p061_correct_bracketing_entail_wit_2_1.
Proof.
  pre_process.
  assert (Hlen : Zlength l = len) by lia.
  assert (Hlevel : level = paren_level_upto i l) by (assumption).
  assert (Hnn : paren_nonnegative_prefix i l) by (assumption).
  assert (Hchar : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
  { rewrite app_Znth1. all: try reflexivity; try lia. }
  assert (Hstep : paren_level_upto (i + 1) l = paren_level_upto i l + paren_delta (Znth i l 0)).
  { apply paren_level_upto_S; lia. }
  assert (Hdelta : paren_delta (Znth i l 0) = 0).
  {
    rewrite <- Hchar.
    destruct (Z.eqb_spec (Znth i (app l (cons 0 nil)) 0) 40).
    - exfalso. apply H1. assumption.
    - destruct (Z.eqb_spec (Znth i (app l (cons 0 nil)) 0) 41).
      + exfalso. apply H0. assumption.
      + assert (Hb40 : (Znth i (app l (cons 0 nil)) 0 =? 40)%Z = false) by (apply Z.eqb_neq; assumption).
        assert (Hb41 : (Znth i (app l (cons 0 nil)) 0 =? 41)%Z = false) by (apply Z.eqb_neq; assumption).
        unfold paren_delta. rewrite Hb40, Hb41. reflexivity.
  }
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. rewrite Hstep, Hdelta, Hlevel. lia.
    + dump_pre_spatial. apply paren_nonnegative_prefix_extend.
      all: try lia.
      all: try assumption.
      all: rewrite Hstep, Hdelta, Hlevel; lia.
Qed.

Lemma proof_of_p061_correct_bracketing_entail_wit_2_2 : p061_correct_bracketing_entail_wit_2_2.
Proof.
  pre_process.
  assert (Hlen : Zlength l = len) by lia.
  assert (Hlevel : level = paren_level_upto i l) by (assumption).
  assert (Hnn : paren_nonnegative_prefix i l) by (assumption).
  assert (Hchar : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
  { rewrite app_Znth1. all: try reflexivity; try lia. }
  assert (Hstep : paren_level_upto (i + 1) l = paren_level_upto i l + paren_delta (Znth i l 0)).
  { apply paren_level_upto_S; lia. }
  assert (Hdelta : paren_delta (Znth i l 0) = -1).
  {
    rewrite Hchar in H0.
    unfold paren_delta.
    rewrite H0.
    rewrite Z.eqb_refl.
    reflexivity.
  }
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. rewrite Hstep, Hdelta, Hlevel. lia.
    + dump_pre_spatial. apply paren_nonnegative_prefix_extend.
      all: try lia.
      all: try assumption.
      all: rewrite Hstep, Hdelta, Hlevel; lia.
Qed.

Lemma proof_of_p061_correct_bracketing_entail_wit_2_3 : p061_correct_bracketing_entail_wit_2_3.
Proof.
  pre_process.
  assert (Hlen : Zlength l = len) by lia.
  assert (Hlevel : level = paren_level_upto i l) by (assumption).
  assert (Hnn : paren_nonnegative_prefix i l) by (assumption).
  assert (Hchar : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
  { rewrite app_Znth1. all: try reflexivity; try lia. }
  assert (Hstep : paren_level_upto (i + 1) l = paren_level_upto i l + paren_delta (Znth i l 0)).
  { apply paren_level_upto_S; lia. }
  assert (Hdelta : paren_delta (Znth i l 0) = 1).
  {
    rewrite Hchar in H0.
    unfold paren_delta.
    rewrite H0.
    rewrite Z.eqb_refl.
    reflexivity.
  }
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. rewrite Hstep, Hdelta, Hlevel. lia.
    + dump_pre_spatial. apply paren_nonnegative_prefix_extend.
      all: try lia.
      all: try assumption.
      all: rewrite Hstep, Hdelta, Hlevel; lia.
Qed.

Lemma proof_of_p061_correct_bracketing_return_wit_1 : p061_correct_bracketing_return_wit_1.
Proof.
  pre_process.
  assert (Hlen : Zlength l = len) by lia.
  assert (Hi : i = len) by lia.
  assert (Hlevel : level = paren_level_upto i l) by (assumption).
  assert (Hnn : paren_nonnegative_prefix i l) by (assumption).
  assert (Htotal : paren_level_upto (Zlength l) l = 0).
  { rewrite Hlen. rewrite <- Hi. rewrite <- Hlevel. apply H. }
  assert (Hnn_total : paren_nonnegative_prefix (Zlength l) l).
  { rewrite Hlen. rewrite <- Hi. apply Hnn. }
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. apply paren_balanced_spec_pos; auto.
Qed.

Lemma proof_of_p061_correct_bracketing_return_wit_2 : p061_correct_bracketing_return_wit_2.
Proof.
  pre_process.
  assert (Hlen : Zlength l = len) by lia.
  assert (Hi : i = len) by lia.
  assert (Hlevel : level = paren_level_upto i l) by (assumption).
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. apply paren_balanced_spec_neg_total with (level := level).
      * rewrite Hlen. rewrite <- Hi. apply Hlevel.
      * apply H.
Qed.

Lemma proof_of_p061_correct_bracketing_return_wit_3 : p061_correct_bracketing_return_wit_3.
Proof.
  pre_process.
  assert (Hlen : Zlength l = len) by lia.
  assert (Hchar : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
  { rewrite app_Znth1. all: try reflexivity; try lia. }
  rewrite Hchar in H0.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. apply paren_balanced_spec_neg_level with (i := i) (level := level); auto; lia.
Qed.
