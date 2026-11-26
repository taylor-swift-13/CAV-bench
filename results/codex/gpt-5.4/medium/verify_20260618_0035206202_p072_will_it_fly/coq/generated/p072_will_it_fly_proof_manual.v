Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260618_0035206202_p072_will_it_fly Require Import p072_will_it_fly_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string.
Local Open Scope list.
Import naive_C_Rules.
Require Import p072_will_it_fly.
Local Open Scope sac.

Lemma proof_of_p072_will_it_fly_entail_wit_1 : p072_will_it_fly_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p072_will_it_fly_safety_wit_7 : p072_will_it_fly_safety_wit_7.
Proof.
  pre_process.
  assert (Hlen : q_size_pre = Zlength lv) by exact H2.
  assert (Hrange :
    INT_MIN <= sum (sublist 0 (i + 1) lv) <= INT_MAX).
  { apply H4. rewrite <- Hlen. lia. }
  rewrite (sublist_split 0 (i + 1) i lv) in Hrange by lia.
  rewrite sum_app in Hrange.
  rewrite (sublist_single 0 i lv) in Hrange by (rewrite <- Hlen; lia).
  simpl in Hrange.
  rewrite <- H7 in Hrange.
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p072_will_it_fly_entail_wit_3 : p072_will_it_fly_entail_wit_3.
Proof.
  pre_process.
  entailer!.
  - intros k Hk.
    assert (Hcase : k < i \/ k = i) by lia.
    destruct Hcase as [Hlt | Heq].
    + apply H8. lia.
    + subst k. exact H.
  - rewrite H7.
    rewrite (sublist_split 0 (i + 1) i lv) by lia.
    rewrite sum_app.
    rewrite (sublist_single 0 i lv) by (rewrite <- H2; lia).
    simpl.
    lia.
Qed.

Lemma proof_of_p072_will_it_fly_entail_wit_4 : p072_will_it_fly_entail_wit_4.
Proof.
  pre_process.
  assert (Hi : i = q_size_pre) by lia.
  entailer!.
  - subst i.
    intros k Hk.
    apply H8.
    lia.
  - subst i.
    rewrite H7.
    unfold sublist.
    simpl.
    rewrite firstn_all2.
    2: { rewrite Zlength_correct in H2. lia. }
    reflexivity.
Qed.

Lemma proof_of_p072_will_it_fly_return_wit_1 : p072_will_it_fly_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full q_pre q_size_pre lv).
  - unfold problem_72_spec; simpl.
    split.
    + right; reflexivity.
    + split.
      * intros _.
        split.
        -- apply (proj2 (list_eq_ext lv (rev lv) 0)).
           split.
           ++ repeat rewrite Zlength_correct.
              rewrite length_rev.
              reflexivity.
           ++ intros k Hk.
              unfold Znth.
              rewrite rev_nth by (rewrite Zlength_correct in Hk; lia).
              replace (length lv - S (Z.to_nat k))%nat with (Z.to_nat (q_size_pre - 1 - k)).
              ** apply H7. lia.
              ** rewrite Zlength_correct in H2.
                 apply Nat2Z.inj.
                 assert (Hidx_nonneg : 0 <= q_size_pre - 1 - k).
                 { rewrite Zlength_correct in Hk. rewrite <- H2 in Hk. lia. }
                 rewrite Z2Nat.id by exact Hidx_nonneg.
                 rewrite Nat2Z.inj_sub.
                 2: {
                   apply Nat2Z.inj_le.
                   rewrite <- H2.
                   lia.
                 }
                 rewrite Nat2Z.inj_succ.
                 rewrite Z2Nat.id by lia.
                 rewrite <- H2.
                 lia.
        -- change (fold_left Z.add lv 0 <= w_pre).
           rewrite fold_symmetric.
           ++ unfold sum in H6.
              unfold sum.
              rewrite <- H6.
              exact H.
           ++ intros x y z. lia.
           ++ intros y. lia.
      * intros _. reflexivity.
Qed.

Lemma proof_of_p072_will_it_fly_return_wit_2 : p072_will_it_fly_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full q_pre q_size_pre lv).
  - unfold problem_72_spec; simpl.
    split.
    + left; reflexivity.
    + split.
      * discriminate.
      * intros [_ Hsum].
        change (fold_left Z.add lv 0 <= w_pre) in Hsum.
        rewrite fold_symmetric in Hsum.
        2: { intros x y z. lia. }
        2: { intros y. lia. }
        unfold sum in H6.
        lia.
Qed.

Lemma proof_of_p072_will_it_fly_return_wit_3 : p072_will_it_fly_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full q_pre q_size_pre lv).
  - unfold problem_72_spec; simpl.
    split.
    + left; reflexivity.
    + split.
      * discriminate.
      * intros [Hpal _].
        exfalso.
        apply H.
        apply (proj1 (list_eq_ext lv (rev lv) 0)) in Hpal.
        destruct Hpal as [_ Hpoint].
        specialize (Hpoint i).
        assert (Hk : 0 <= i < Zlength lv) by (rewrite <- H2; lia).
        specialize (Hpoint Hk).
        unfold Znth in Hpoint.
        rewrite rev_nth in Hpoint by (rewrite Zlength_correct in Hk; lia).
        replace (length lv - S (Z.to_nat i))%nat with (Z.to_nat (q_size_pre - 1 - i)) in Hpoint.
        -- unfold Znth in H.
           exact Hpoint.
        -- rewrite Zlength_correct in H2.
           apply Nat2Z.inj.
           assert (Hidx_nonneg : 0 <= q_size_pre - 1 - i).
           { rewrite Zlength_correct in Hk. rewrite <- H2 in Hk. lia. }
           rewrite Z2Nat.id by exact Hidx_nonneg.
           rewrite Nat2Z.inj_sub.
           2: {
             apply Nat2Z.inj_le.
             rewrite <- H2.
             lia.
           }
           rewrite Nat2Z.inj_succ.
           rewrite Z2Nat.id by lia.
           rewrite <- H2.
           lia.
Qed.
