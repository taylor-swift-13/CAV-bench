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
Require Import Logic.LogicGenerator.demo932.Interface.
Require Import string_bridge.
Require Import p056_correct_bracketing.
From SimpleC.EE.CAV.verify_20260615_1917126631_p056_correct_bracketing Require Import p056_correct_bracketing_goal.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.

Local Open Scope sac.

Lemma proof_of_p056_correct_bracketing_safety_wit_4 :
  p056_correct_bracketing_safety_wit_4.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p056_correct_bracketing_safety_wit_7 :
  p056_correct_bracketing_safety_wit_7.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p056_correct_bracketing_entail_wit_1 :
  p056_correct_bracketing_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z). Exists l.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. simpl. reflexivity.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. unfold angle_nonnegative_prefix. lia.
Qed.

Lemma proof_of_p056_correct_bracketing_entail_wit_2_1 :
  p056_correct_bracketing_entail_wit_2_1.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen.
  assert (HlenZ : Zlength l = len).
  {
    rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen.
    lia.
  }
  destruct l2_2 as [| a rest].
  {
    rewrite H in HlenZ.
    rewrite Zlength_app, Zlength_nil in HlenZ.
    lia.
  }
  Exists (app l1_2 (a :: nil)). Exists rest.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. subst l. simpl. rewrite app_assoc. reflexivity.
    + dump_pre_spatial. simpl. rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Hz : Znth i l 0 = a).
      {
        subst l.
        rewrite app_Znth2 by (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
        simpl. rewrite Z.sub_diag. reflexivity.
      }
      unfold angle_level_upto.
      rewrite Z2Nat.inj_add by lia.
      simpl.
      rewrite Z2Nat.id by lia.
      rewrite H5.
      rewrite Hz.
      unfold angle_delta.
      destruct (Z.eqb_spec a 60) as [Ha60|Ha60]; [lia|].
      destruct (Z.eqb_spec a 62) as [Ha62|Ha62]; [lia|].
      exfalso; apply Ha62.
      rewrite <- Hz.
      exact H1.
    + dump_pre_spatial.
      assert (Hz : Znth i l 0 = a).
      {
        subst l.
        rewrite app_Znth2 by (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
        simpl. rewrite Z.sub_diag. reflexivity.
      }
      unfold angle_nonnegative_prefix in *.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * apply H6. lia.
      * assert (k = i) by lia. subst k.
        unfold angle_level_upto.
        rewrite Z2Nat.inj_add by lia.
        simpl.
        rewrite Z2Nat.id by lia.
        rewrite H5.
        rewrite Hz.
        unfold angle_delta.
        destruct (Z.eqb_spec a 60) as [Ha60|Ha60]; [lia|].
        destruct (Z.eqb_spec a 62) as [Ha62|Ha62]; [lia|].
        exfalso; apply Ha62.
        rewrite <- Hz.
        exact H1.
Qed.

Lemma proof_of_p056_correct_bracketing_entail_wit_2_2 :
  p056_correct_bracketing_entail_wit_2_2.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen.
  assert (HlenZ : Zlength l = len).
  {
    rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen.
    lia.
  }
  destruct l2_2 as [| a rest].
  {
    rewrite H in HlenZ.
    rewrite Zlength_app, Zlength_nil in HlenZ.
    lia.
  }
  Exists (app l1_2 (a :: nil)). Exists rest.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. subst l. simpl. rewrite app_assoc. reflexivity.
    + dump_pre_spatial. simpl. rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Hz : Znth i l 0 = a).
      {
        subst l.
        rewrite app_Znth2 by (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
        simpl. rewrite Z.sub_diag. reflexivity.
      }
      unfold angle_level_upto.
      rewrite Z2Nat.inj_add by lia.
      simpl.
      rewrite Z2Nat.id by lia.
      rewrite H6.
      rewrite Hz.
      unfold angle_delta.
      destruct (Z.eqb_spec a 60) as [Ha60|Ha60]; [lia|].
      destruct (Z.eqb_spec a 62) as [Ha62|Ha62]; [|contradiction].
      lia.
    + dump_pre_spatial.
      assert (Hz : Znth i l 0 = a).
      {
        subst l.
        rewrite app_Znth2 by (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
        simpl. rewrite Z.sub_diag. reflexivity.
      }
      unfold angle_nonnegative_prefix in *.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * apply H7. lia.
      * assert (k = i) by lia. subst k.
        unfold angle_level_upto.
        rewrite Z2Nat.inj_add by lia.
        simpl.
        rewrite Z2Nat.id by lia.
        rewrite H6.
        rewrite Hz.
        unfold angle_delta.
        destruct (Z.eqb_spec a 60) as [Ha60|Ha60]; [lia|].
        destruct (Z.eqb_spec a 62) as [Ha62|Ha62]; [lia|contradiction].
Qed.

Lemma proof_of_p056_correct_bracketing_entail_wit_2_3 :
  p056_correct_bracketing_entail_wit_2_3.
Proof.
  pre_process.
  prop_apply CharArray.full_Zlength.
  Intros_p Hlen.
  assert (HlenZ : Zlength l = len).
  {
    rewrite Zlength_app, Zlength_cons, Zlength_nil in Hlen.
    lia.
  }
  destruct l2_2 as [| a rest].
  {
    rewrite H in HlenZ.
    rewrite Zlength_app, Zlength_nil in HlenZ.
    lia.
  }
  Exists (app l1_2 (a :: nil)). Exists rest.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. subst l. simpl. rewrite app_assoc. reflexivity.
    + dump_pre_spatial. simpl. rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Hz : Znth i l 0 = a).
      {
        subst l.
        rewrite app_Znth2 by (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
        simpl. rewrite Z.sub_diag. reflexivity.
      }
      unfold angle_level_upto.
      rewrite Z2Nat.inj_add by lia.
      simpl.
      rewrite Z2Nat.id by lia.
      rewrite H5.
      rewrite Hz.
      unfold angle_delta.
      destruct (Z.eqb_spec a 60) as [Ha60|Ha60]; [lia|].
      contradiction.
    + dump_pre_spatial.
      assert (Hz : Znth i l 0 = a).
      {
        subst l.
        rewrite app_Znth2 by (rewrite Zlength_app, Zlength_cons, Zlength_nil; lia).
        simpl. rewrite Z.sub_diag. reflexivity.
      }
      unfold angle_nonnegative_prefix in *.
      intros k Hk.
      destruct (Z_lt_ge_dec k i).
      * apply H6. lia.
      * assert (k = i) by lia. subst k.
        unfold angle_level_upto.
        rewrite Z2Nat.inj_add by lia.
        simpl.
        rewrite Z2Nat.id by lia.
        rewrite H5.
        rewrite Hz.
        unfold angle_delta.
        destruct (Z.eqb_spec a 60) as [Ha60|Ha60]; [lia|contradiction].
Qed.

Lemma proof_of_p056_correct_bracketing_return_wit_1 :
  p056_correct_bracketing_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial.
      unfold problem_56_spec, bool_of, angle_balanced.
      split; intro _.
      * split.
        { rewrite <- H8. lia. }
        { assert (i = len) by lia. subst i. exact H9. }
      * reflexivity.
Qed.

Lemma proof_of_p056_correct_bracketing_return_wit_2 :
  p056_correct_bracketing_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial.
      unfold problem_56_spec, bool_of, angle_balanced.
      split; intro Hbad.
      * discriminate.
      * destruct Hbad as [Hbal _].
        rewrite <- H8 in Hbal.
        contradiction.
Qed.

Lemma proof_of_p056_correct_bracketing_return_wit_3 :
  p056_correct_bracketing_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial.
      exfalso.
      destruct (Z.eq_dec i 0) as [->|Hi].
      * rewrite H8 in H6. simpl in H6. lia.
      * assert (0 <= i - 1 < i) by lia.
        specialize (H7 (i - 1) H).
        replace (i - 1 + 1) with i in H7 by lia.
        rewrite <- H8 in H7.
        lia.
Qed.

Lemma proof_of_p056_correct_bracketing_return_wit_4 :
  p056_correct_bracketing_return_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial.
      unfold problem_56_spec, bool_of, angle_balanced.
      split; intro Hbad.
      * discriminate.
      * destruct Hbad as [_ Hpref].
        specialize (Hpref i).
        assert (0 <= i < len) by lia.
        specialize (Hpref H).
        unfold angle_level_upto in Hpref.
        rewrite Z2Nat.inj_add in Hpref by lia.
        simpl in Hpref.
        rewrite Z2Nat.id in Hpref by lia.
        rewrite H8 in Hpref.
        unfold angle_delta in Hpref.
        rewrite Z.eqb_refl in Hpref.
        lia.
Qed.

Lemma proof_of_p056_correct_bracketing_return_wit_5 :
  p056_correct_bracketing_return_wit_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial.
      exfalso.
      lia.
Qed.
