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
From SimpleC.EE.CAV.verify_20260620_02254127197_p061_correct_bracketing Require Import p061_correct_bracketing_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p061_correct_bracketing.
Local Open Scope sac.

Lemma proof_of_p061_correct_bracketing_safety_wit_4 : p061_correct_bracketing_safety_wit_4.
Proof.
  pre_process.
  assert (Hlevel_le_i : level <= i).
  {
    subst level. unfold paren_level_upto.
    assert (Hnat : paren_level_upto_nat (Z.to_nat i) l <= Z.of_nat (Z.to_nat i)).
    {
      induction (Z.to_nat i) as [| n IH]; simpl; [lia |].
      assert (Hdelta : paren_delta (Znth (Z.of_nat n) l 0) <= 1).
      {
        unfold paren_delta.
        destruct (Z.eqb (Znth (Z.of_nat n) l 0) 40);
          destruct (Z.eqb (Znth (Z.of_nat n) l 0) 41); lia.
      }
      lia.
    }
    rewrite Z2Nat.id in Hnat by lia.
    exact Hnat.
  }
  assert (Hlevel_nonneg : 0 <= level).
  {
    subst level. destruct (Z.eq_dec i 0) as [Hi0 | Hi0].
    - subst i. unfold paren_level_upto. simpl. lia.
    - unfold paren_nonnegative_prefix in H10.
      specialize (H10 (i - 1)).
      replace (i - 1 + 1) with i in H10 by lia.
      apply H10. lia.
  }
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p061_correct_bracketing_safety_wit_7 : p061_correct_bracketing_safety_wit_7.
Proof.
  pre_process.
  assert (Hlevel_le_i : level <= i).
  {
    subst level. unfold paren_level_upto.
    assert (Hnat : paren_level_upto_nat (Z.to_nat i) l <= Z.of_nat (Z.to_nat i)).
    {
      induction (Z.to_nat i) as [| n IH]; simpl; [lia |].
      assert (Hdelta : paren_delta (Znth (Z.of_nat n) l 0) <= 1).
      {
        unfold paren_delta.
        destruct (Z.eqb (Znth (Z.of_nat n) l 0) 40);
          destruct (Z.eqb (Znth (Z.of_nat n) l 0) 41); lia.
      }
      lia.
    }
    rewrite Z2Nat.id in Hnat by lia.
    exact Hnat.
  }
  assert (Hlevel_nonneg : 0 <= level).
  {
    subst level. destruct (Z.eq_dec i 0) as [Hi0 | Hi0].
    - subst i. unfold paren_level_upto. simpl. lia.
    - unfold paren_nonnegative_prefix in H11.
      specialize (H11 (i - 1)).
      replace (i - 1 + 1) with i in H11 by lia.
      apply H11. lia.
  }
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p061_correct_bracketing_entail_wit_1 : p061_correct_bracketing_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel (((&("n"))) # Int |-> len).
    cancel (CharArray.full brackets_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try solve [assumption | lia].
    + unfold paren_level_upto. simpl. reflexivity.
    + unfold paren_nonnegative_prefix. intros k Hk. lia.
Qed.

Lemma proof_of_p061_correct_bracketing_entail_wit_2_1 : p061_correct_bracketing_entail_wit_2_1.
Proof.
  pre_process.
  assert (Hcase : Znth i l 0 = 40 \/ Znth i l 0 = 41).
  {
    pose proof H9 as Hpre_forall.
    unfold problem_61_pre in Hpre_forall.
    apply (Forall_forall (fun c : Z => c = 40 \/ c = 41)) with (x := Znth i l 0) in Hpre_forall.
    - exact Hpre_forall.
    - unfold Znth. apply nth_In.
      replace (length l) with (Z.to_nat (Zlength l)) by (rewrite Zlength_correct; lia).
      apply Z2Nat.inj_lt; lia.
  }
  rewrite app_Znth1 in H0 by lia.
  rewrite app_Znth1 in H1 by lia.
  destruct Hcase; lia.
Qed.

Lemma proof_of_p061_correct_bracketing_entail_wit_2_2 : p061_correct_bracketing_entail_wit_2_2.
Proof.
  pre_process.
  assert (Hchar41 : Znth i l 0 = 41).
  {
    match goal with
    | Hc : Znth i (l ++ 0 :: nil) 0 = 41 |- _ =>
        rewrite app_Znth1 in Hc by lia; exact Hc
    end.
  }
  assert (Hstep : paren_level_upto (i + 1) l =
                  paren_level_upto i l + paren_delta (Znth i l 0)).
  {
    unfold paren_level_upto.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    reflexivity.
  }
  assert (Hnew : level - 1 = paren_level_upto (i + 1) l).
  {
    match goal with
    | Hlev : level = paren_level_upto i l |- _ =>
        rewrite Hstep, <- Hlev, Hchar41
    end.
    unfold paren_delta. simpl. lia.
  }
  assert (Hspec : problem_61_spec l 0).
  {
    unfold problem_61_spec, bool_of, paren_balanced.
    simpl. split.
    - intro Hfalse. discriminate Hfalse.
    - intros [_ Hpref].
      unfold paren_nonnegative_prefix in Hpref.
      specialize (Hpref i ltac:(lia)).
      rewrite <- Hnew in Hpref. lia.
  }
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try solve [assumption | lia].
Qed.

Lemma proof_of_p061_correct_bracketing_entail_wit_2_3 : p061_correct_bracketing_entail_wit_2_3.
Proof.
  pre_process.
  assert (Hchar40 : Znth i l 0 = 40).
  {
    match goal with
    | Hc : Znth i (l ++ 0 :: nil) 0 = 40 |- _ =>
        rewrite app_Znth1 in Hc by lia; exact Hc
    end.
  }
  assert (Hstep : paren_level_upto (i + 1) l =
                  paren_level_upto i l + paren_delta (Znth i l 0)).
  {
    unfold paren_level_upto.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    reflexivity.
  }
  assert (Hnew : level + 1 = paren_level_upto (i + 1) l).
  {
    match goal with
    | Hlev : level = paren_level_upto i l |- _ =>
        rewrite Hstep, <- Hlev, Hchar40
    end.
    unfold paren_delta. simpl. lia.
  }
  assert (Hspec : problem_61_spec l 0).
  {
    unfold problem_61_spec, bool_of, paren_balanced.
    simpl. split.
    - intro Hfalse. discriminate Hfalse.
    - intros [_ Hpref].
      unfold paren_nonnegative_prefix in Hpref.
      specialize (Hpref i ltac:(lia)).
      rewrite <- Hnew in Hpref. lia.
  }
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try solve [assumption | lia].
Qed.

Lemma proof_of_p061_correct_bracketing_entail_wit_3_1 : p061_correct_bracketing_entail_wit_3_1.
Proof.
  pre_process.
  assert (Hcase : Znth i l 0 = 40 \/ Znth i l 0 = 41).
  {
    pose proof H9 as Hpre_forall.
    unfold problem_61_pre in Hpre_forall.
    apply (Forall_forall (fun c : Z => c = 40 \/ c = 41)) with (x := Znth i l 0) in Hpre_forall.
    - exact Hpre_forall.
    - unfold Znth. apply nth_In.
      replace (length l) with (Z.to_nat (Zlength l)) by (rewrite Zlength_correct; lia).
      apply Z2Nat.inj_lt; lia.
  }
  rewrite app_Znth1 in H0 by lia.
  rewrite app_Znth1 in H1 by lia.
  destruct Hcase; lia.
Qed.

Lemma proof_of_p061_correct_bracketing_entail_wit_3_2 : p061_correct_bracketing_entail_wit_3_2.
Proof.
  pre_process.
  assert (Hchar41 : Znth i l 0 = 41).
  {
    match goal with
    | Hc : Znth i (l ++ 0 :: nil) 0 = 41 |- _ =>
        rewrite app_Znth1 in Hc by lia; exact Hc
    end.
  }
  assert (Hstep : paren_level_upto (i + 1) l =
                  paren_level_upto i l + paren_delta (Znth i l 0)).
  {
    unfold paren_level_upto.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    reflexivity.
  }
  assert (Hnew : level - 1 = paren_level_upto (i + 1) l).
  {
    match goal with
    | Hlev : level = paren_level_upto i l |- _ =>
        rewrite Hstep, <- Hlev, Hchar41
    end.
    unfold paren_delta. simpl. lia.
  }
  assert (Hprefix_new : paren_nonnegative_prefix (i + 1) l).
  {
    unfold paren_nonnegative_prefix in *.
    intros k Hk.
    destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
    - match goal with
      | Hpref : forall k : Z, 0 <= k < i -> 0 <= paren_level_upto (k + 1) l |- _ =>
          apply Hpref; lia
      end.
    - assert (k = i) by lia. subst k.
      rewrite <- Hnew. lia.
  }
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try solve [assumption | lia].
Qed.

Lemma proof_of_p061_correct_bracketing_entail_wit_3_3 : p061_correct_bracketing_entail_wit_3_3.
Proof.
  pre_process.
  assert (Hchar40 : Znth i l 0 = 40).
  {
    match goal with
    | Hc : Znth i (l ++ 0 :: nil) 0 = 40 |- _ =>
        rewrite app_Znth1 in Hc by lia; exact Hc
    end.
  }
  assert (Hstep : paren_level_upto (i + 1) l =
                  paren_level_upto i l + paren_delta (Znth i l 0)).
  {
    unfold paren_level_upto.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    reflexivity.
  }
  assert (Hnew : level + 1 = paren_level_upto (i + 1) l).
  {
    match goal with
    | Hlev : level = paren_level_upto i l |- _ =>
        rewrite Hstep, <- Hlev, Hchar40
    end.
    unfold paren_delta. simpl. lia.
  }
  assert (Hprefix_new : paren_nonnegative_prefix (i + 1) l).
  {
    unfold paren_nonnegative_prefix in *.
    intros k Hk.
    destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
    - match goal with
      | Hpref : forall k : Z, 0 <= k < i -> 0 <= paren_level_upto (k + 1) l |- _ =>
          apply Hpref; lia
      end.
    - assert (k = i) by lia. subst k.
      rewrite <- Hnew. lia.
  }
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try solve [assumption | lia].
Qed.

Lemma proof_of_p061_correct_bracketing_entail_wit_4 : p061_correct_bracketing_entail_wit_4.
Proof.
  pre_process.
  assert (Hi_len : i = len) by lia.
  subst i.
  assert (Hspec : problem_61_spec l 0).
  {
    unfold problem_61_spec, bool_of, paren_balanced.
    simpl. split.
    - intro Hfalse. discriminate Hfalse.
    - intros [Hbal _].
      match goal with
      | Hlen : Zlength l = len,
        Hlev : level = paren_level_upto len l |- _ =>
          rewrite Hlen in Hbal;
          rewrite <- Hlev in Hbal
      end.
      lia.
  }
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try solve [assumption | lia].
Qed.

Lemma proof_of_p061_correct_bracketing_entail_wit_5 : p061_correct_bracketing_entail_wit_5.
Proof.
  pre_process.
  assert (Hi_len : i = len) by lia.
  subst i.
  assert (Hspec : problem_61_spec l 1).
  {
    unfold problem_61_spec, bool_of, paren_balanced.
    simpl. split.
    - intro Htrue. split.
      + match goal with
        | Hlen : Zlength l = len,
          Hlev : level = paren_level_upto len l |- _ =>
            rewrite Hlen;
            rewrite <- Hlev
        end.
        lia.
      + match goal with
        | Hlen : Zlength l = len,
          Hpref : paren_nonnegative_prefix len l |- _ =>
            rewrite Hlen;
            exact Hpref
        end.
    - intro Hbalanced. reflexivity.
  }
  split_pure_spatial.
  - cancel (CharArray.full brackets_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures; dump_pre_spatial; try solve [assumption | lia].
Qed.
