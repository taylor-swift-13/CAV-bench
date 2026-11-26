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
From SimpleC.EE.CAV.verify_20260626_13452726257_p072_will_it_fly Require Import p072_will_it_fly_goal.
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
  assert (Hsum_step : s + Znth i lv 0 = sum (sublist 0 (i + 1) lv)).
  {
    rewrite H9.
    rewrite (sublist_split 0 (i + 1) i lv) by lia.
    rewrite sum_app.
    rewrite (sublist_single 0 i lv) by lia.
    simpl.
    lia.
  }
  specialize (H7 (i + 1) ltac:(lia)).
  split_pures; dump_pre_spatial; rewrite Hsum_step; lia.
Qed. 

Lemma proof_of_p072_will_it_fly_entail_wit_1 : p072_will_it_fly_entail_wit_1.
Proof.
  pre_process.
Qed. 

Lemma proof_of_p072_will_it_fly_entail_wit_2 : p072_will_it_fly_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full q_pre q_size_pre lv).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    + intros k [Hk0 Hklt].
      destruct (Z.eq_dec k i) as [Hki | Hki].
      * subst k.
        exact H.
      * apply H8.
        lia.
    + rewrite H9.
      rewrite (sublist_split 0 (i + 1) i lv) by lia.
      rewrite sum_app.
      rewrite (sublist_single 0 i lv) by lia.
      simpl.
      lia.
Qed. 

Lemma proof_of_p072_will_it_fly_return_wit_1 : p072_will_it_fly_return_wit_1.
Proof.
  pre_process.
  assert (Hfold_sum : forall l acc,
             fold_left (fun acc x => acc + x) l acc = acc + sum l).
  {
    induction l as [| x xs IH]; intros acc; simpl.
    - lia.
    - rewrite IH.
      unfold sum; simpl.
      lia.
  }
  assert (HZnth_rev : forall (l : list Z) j d,
             0 <= j < Zlength l ->
             Znth j (rev l) d = Znth (Zlength l - 1 - j) l d).
  {
    intros l0 j d Hj.
    unfold Znth.
    rewrite rev_nth by (rewrite Zlength_correct in Hj; lia).
    replace (Z.to_nat (Zlength l0 - 1 - j))
      with (length l0 - S (Z.to_nat j))%nat
      by (rewrite Zlength_correct; lia).
    reflexivity.
  }
  assert (Hi : i = q_size_pre) by lia.
  assert (Hsum_all : s = sum lv).
  {
    rewrite H9.
    replace i with (Zlength lv) by lia.
    rewrite sublist_self by reflexivity.
    reflexivity.
  }
  split_pure_spatial.
  - cancel (IntArray.full q_pre q_size_pre lv).
  - dump_pre_spatial.
    unfold problem_72_spec.
    simpl.
    split.
    + right.
      reflexivity.
    + split.
      * intros _.
        split.
        -- apply (proj2 (list_eq_ext lv (rev lv) 0)).
           split.
           ++ rewrite !Zlength_correct.
              rewrite length_rev.
              reflexivity.
           ++ intros k Hk.
              rewrite HZnth_rev by lia.
              replace (Zlength lv - 1 - k) with (q_size_pre - 1 - k) by lia.
              apply H8.
              lia.
        -- rewrite Hfold_sum.
           lia.
      * intros _.
        reflexivity.
Qed. 

Lemma proof_of_p072_will_it_fly_return_wit_2 : p072_will_it_fly_return_wit_2.
Proof.
  pre_process.
  assert (Hfold_sum : forall l acc,
             fold_left (fun acc x => acc + x) l acc = acc + sum l).
  {
    induction l as [| x xs IH]; intros acc; simpl.
    - lia.
    - rewrite IH.
      unfold sum; simpl.
      lia.
  }
  assert (Hi : i = q_size_pre) by lia.
  assert (Hsum_all : s = sum lv).
  {
    rewrite H9.
    replace i with (Zlength lv) by lia.
    rewrite sublist_self by reflexivity.
    reflexivity.
  }
  split_pure_spatial.
  - cancel (IntArray.full q_pre q_size_pre lv).
  - dump_pre_spatial.
    unfold problem_72_spec.
    simpl.
    split.
    + left.
      reflexivity.
    + split.
      * intro Hfalse.
        discriminate Hfalse.
      * intros [_ Hbound].
        rewrite Hfold_sum in Hbound.
        lia.
Qed. 

Lemma proof_of_p072_will_it_fly_return_wit_3 : p072_will_it_fly_return_wit_3.
Proof.
  pre_process.
  assert (HZnth_rev : forall (l : list Z) j d,
             0 <= j < Zlength l ->
             Znth j (rev l) d = Znth (Zlength l - 1 - j) l d).
  {
    intros l0 j d Hj.
    unfold Znth.
    rewrite rev_nth by (rewrite Zlength_correct in Hj; lia).
    replace (Z.to_nat (Zlength l0 - 1 - j))
      with (length l0 - S (Z.to_nat j))%nat
      by (rewrite Zlength_correct; lia).
    reflexivity.
  }
  split_pure_spatial.
  - cancel (IntArray.full q_pre q_size_pre lv).
  - dump_pre_spatial.
    unfold problem_72_spec.
    simpl.
    split.
    + left.
      reflexivity.
    + split.
      * intro Hfalse.
        discriminate Hfalse.
      * intros [Hpal _].
        assert (Heq : Znth i lv 0 = Znth (q_size_pre - 1 - i) lv 0).
        {
          replace (Znth i lv 0) with (Znth i (rev lv) 0)
            by (rewrite <- Hpal; reflexivity).
          rewrite HZnth_rev by lia.
          replace (Zlength lv - 1 - i) with (q_size_pre - 1 - i) by lia.
          reflexivity.
        }
        contradiction.
Qed. 
