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
From SimpleC.EE.CAV.verify_20260620_09190724443_p072_will_it_fly Require Import p072_will_it_fly_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p072_will_it_fly.
Local Open Scope sac.

Lemma proof_of_p072_will_it_fly_safety_wit_7 : p072_will_it_fly_safety_wit_7.
Proof.
  pre_process.
  match goal with
  | Hrange : will_it_fly_int_range lv |- _ =>
      unfold will_it_fly_int_range in Hrange;
      specialize (Hrange (i + 1))
  end.
  assert (Hsum_step : s + Znth i lv 0 = sum (sublist 0 (i + 1) lv)).
  {
    subst s.
    rewrite (sublist_split 0 (i + 1) i lv) by lia.
    rewrite sum_app.
    rewrite (sublist_single 0 i lv) by lia.
    simpl.
    lia.
  }
  assert (Hrange : INT_MIN <= s + Znth i lv 0 <= INT_MAX).
  {
    rewrite Hsum_step.
    match goal with
    | Hrange0 : 0 <= i + 1 <= Zlength lv -> INT_MIN <= sum (sublist 0 (i + 1) lv) <= INT_MAX |- _ =>
        apply Hrange0;
        match goal with
        | Hlen : q_size_pre = Zlength lv |- _ => rewrite <- Hlen; lia
        end
    end.
  }
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p072_will_it_fly_entail_wit_1 : p072_will_it_fly_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p072_will_it_fly_entail_wit_2 : p072_will_it_fly_entail_wit_2.
Proof.
  pre_process.
  split_pures.
  split_pure_spatial.
  - cancel (IntArray.full q_pre q_size_pre lv).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + subst s.
      rewrite (sublist_split 0 (i + 1) i lv) by lia.
      rewrite sum_app.
      rewrite (sublist_single 0 i lv) by lia.
      simpl.
      lia.
    + intros k Hk.
      destruct (Z.eq_dec k i) as [Hki | Hki].
      * subst k. assumption.
      * match goal with
        | Hprev : forall k : Z, 0 <= k < i -> Znth k lv 0 = Znth (q_size_pre - 1 - k) lv 0 |- _ =>
            apply Hprev; lia
        end.
Qed.

Lemma proof_of_p072_will_it_fly_return_wit_1 : p072_will_it_fly_return_wit_1.
Proof.
  pre_process.
  assert (Hi_eq : i = q_size_pre) by lia.
  assert (Hpal : lv = rev lv).
  {
    apply (proj2 (list_eq_ext lv (rev lv) 0)).
    split.
    - rewrite !Zlength_correct, length_rev. reflexivity.
    - intros j Hj.
      match goal with
      | Hlen : q_size_pre = Zlength lv |- _ => rewrite <- Hlen in Hj
      end.
      specialize (H9 j ltac:(lia)).
      unfold Znth at 2.
      rewrite rev_nth.
      + replace (length lv - S (Z.to_nat j))%nat
          with (Z.to_nat (Zlength lv - 1 - j)).
        2: {
          assert (Hnatle : (S (Z.to_nat j) <= length lv)%nat).
          {
            apply Nat2Z.inj_le.
            rewrite Nat2Z.inj_succ, Z2Nat.id by lia.
            rewrite <- Zlength_correct.
            lia.
          }
          rewrite Zlength_correct.
          apply Nat2Z.inj.
          rewrite Nat2Z.inj_sub by exact Hnatle.
          rewrite Nat2Z.inj_succ, Z2Nat.id by lia.
          lia.
        }
        change (nth (Z.to_nat (Zlength lv - 1 - j)) lv 0)
          with (Znth (Zlength lv - 1 - j) lv 0).
        rewrite <- H3.
        exact H9.
      + apply Nat2Z.inj_lt.
        rewrite Z2Nat.id by lia.
        rewrite <- Zlength_correct.
        lia.
  }
  assert (Hsum_all : s = fold_left (fun acc x => acc + x) lv 0).
  {
    assert (Hfold : forall l acc, fold_left (fun acc x => acc + x) l acc = acc + sum l).
    {
      induction l; intros acc; simpl.
      - lia.
      - rewrite IHl. lia.
    }
    subst s.
    rewrite Hi_eq.
    rewrite H3.
    rewrite sublist_self by reflexivity.
    rewrite Hfold.
    lia.
  }
  split_pure_spatial.
  - cancel (IntArray.full q_pre q_size_pre lv).
  - dump_pre_spatial.
    unfold problem_72_spec.
    split.
    + right. reflexivity.
    + rewrite Z.eqb_refl.
      split; intros _.
      * split; [exact Hpal | lia].
      * reflexivity.
Qed.

Lemma proof_of_p072_will_it_fly_return_wit_2 : p072_will_it_fly_return_wit_2.
Proof.
  pre_process.
  assert (Hi_eq : i = q_size_pre) by lia.
  assert (Hsum_all : s = fold_left (fun acc x => acc + x) lv 0).
  {
    assert (Hfold : forall l acc, fold_left (fun acc x => acc + x) l acc = acc + sum l).
    {
      induction l; intros acc; simpl.
      - lia.
      - rewrite IHl. lia.
    }
    subst s.
    rewrite Hi_eq.
    rewrite H3.
    rewrite sublist_self by reflexivity.
    rewrite Hfold.
    lia.
  }
  split_pure_spatial.
  - cancel (IntArray.full q_pre q_size_pre lv).
  - dump_pre_spatial.
    unfold problem_72_spec.
    split.
    + left. reflexivity.
    + simpl.
      split.
      * intros Hfalse. discriminate Hfalse.
      * intros [_ Hle].
        rewrite <- Hsum_all in Hle.
        lia.
Qed.

Lemma proof_of_p072_will_it_fly_return_wit_3 : p072_will_it_fly_return_wit_3.
Proof.
  pre_process.
  assert (Hnot_pal : lv <> rev lv).
  {
    intro Hpal.
    assert (Hz : Znth i lv 0 = Znth (q_size_pre - 1 - i) lv 0).
    {
      rewrite Hpal at 1.
      unfold Znth at 1.
      rewrite rev_nth.
      + replace (length lv - S (Z.to_nat i))%nat
          with (Z.to_nat (Zlength lv - 1 - i)).
        2: {
          assert (Hnatle : (S (Z.to_nat i) <= length lv)%nat).
          {
            apply Nat2Z.inj_le.
            rewrite Nat2Z.inj_succ, Z2Nat.id by lia.
            rewrite <- Zlength_correct.
            lia.
          }
          rewrite Zlength_correct.
          apply Nat2Z.inj.
          rewrite Nat2Z.inj_sub by exact Hnatle.
          rewrite Nat2Z.inj_succ, Z2Nat.id by lia.
          lia.
        }
        change (nth (Z.to_nat (Zlength lv - 1 - i)) lv 0)
          with (Znth (Zlength lv - 1 - i) lv 0).
        rewrite <- H3.
        reflexivity.
      + apply Nat2Z.inj_lt.
        rewrite Z2Nat.id by lia.
        rewrite <- Zlength_correct.
        lia.
    }
    contradiction.
  }
  split_pure_spatial.
  - cancel (IntArray.full q_pre q_size_pre lv).
  - dump_pre_spatial.
    unfold problem_72_spec.
    split.
    + left. reflexivity.
    + simpl.
      split.
      * intros Hfalse. discriminate Hfalse.
      * intros [Hpal _]. contradiction.
Qed.
