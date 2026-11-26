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
From SimpleC.EE.CAV.verify_20260615_1753585595_p072_will_it_fly Require Import p072_will_it_fly_goal.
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
  assert (Hsnext : s + Znth i lv 0 = sum (sublist 0 (i + 1) lv)).
  {
    rewrite H8.
    rewrite (sublist_split 0 (i + 1) i lv) by lia.
    rewrite sum_app.
    rewrite (sublist_single 0 i lv) by lia.
    simpl.
    lia.
  }
  specialize (H5 (i + 1)).
  assert (Hbound : INT_MIN <= sum (sublist 0 (i + 1) lv) <= INT_MAX).
  {
    apply H5.
    lia.
  }
  rewrite <- Hsnext in Hbound.
  split_pures; dump_pre_spatial; lia.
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
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      replace (s + Znth i lv 0) with (sum (sublist 0 i lv) + Znth i lv 0).
      2: { rewrite H8. reflexivity. }
      replace (sum (sublist 0 (i + 1) lv))
        with (sum (sublist 0 i lv ++ Znth i lv 0 :: nil)).
      2: {
        rewrite (sublist_split 0 (i + 1) i lv) by lia.
        rewrite (sublist_single 0 i lv) by lia.
        reflexivity.
      }
      rewrite sum_app.
      simpl.
      lia.
    + dump_pre_spatial.
      intros k Hk.
      destruct Hk as [Hk0 Hk1].
      destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
      * apply H9. lia.
      * assert (k = i) by lia.
        subst k. exact H.
Qed.

Lemma proof_of_p072_will_it_fly_return_wit_1 : p072_will_it_fly_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full q_pre q_size_pre lv).
  - dump_pre_spatial.
    unfold problem_72_spec.
    split.
    + right. reflexivity.
    + simpl. split.
      * intro Htrue.
        split.
        -- apply (proj2 (list_eq_ext lv (rev lv) 0)).
           split.
           ++ rewrite !Zlength_correct.
              rewrite length_rev.
              reflexivity.
           ++ intros k Hk.
              unfold Znth.
              rewrite rev_nth.
              2: {
                pose proof (Zlength_correct lv) as Hlen.
                lia.
              }
              assert (Hidx : (length lv - S (Z.to_nat k))%nat = Z.to_nat (q_size_pre - 1 - k)).
              {
                rewrite H3.
                rewrite Zlength_correct.
                rewrite Z2Nat.inj_sub by lia.
                rewrite Z2Nat.inj_sub by lia.
                simpl.
                lia.
              }
              rewrite Hidx.
              change (nth (Z.to_nat (q_size_pre - 1 - k)) lv 0)
                with (Znth (q_size_pre - 1 - k) lv 0).
              change (nth (Z.to_nat k) lv 0) with (Znth k lv 0).
              rewrite (H9 k) by lia.
              reflexivity.
        -- assert (Hi : i = q_size_pre) by lia.
           assert (Hsum_full : s = sum lv).
           {
             rewrite H8.
             subst i.
             rewrite H3.
             rewrite sublist_self by lia.
             reflexivity.
           }
           assert (Hfold : fold_left (fun acc x : Z => acc + x) lv 0 = sum lv).
           {
             unfold sum.
             apply fold_symmetric.
             - intros. lia.
             - intros. lia.
           }
           rewrite Hfold.
           rewrite <- Hsum_full.
           lia.
      * intros Hspec. reflexivity.
Qed.

Lemma proof_of_p072_will_it_fly_return_wit_2 : p072_will_it_fly_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full q_pre q_size_pre lv).
  - dump_pre_spatial.
    unfold problem_72_spec.
    split.
    + left. reflexivity.
    + simpl. split.
      * intro Hfalse. discriminate.
      * intros Hspec.
        destruct Hspec as [_ Hle].
        assert (Hi : i = q_size_pre) by lia.
        assert (Hsum_full : s = sum lv).
        {
          rewrite H8.
          subst i.
          rewrite H3.
          rewrite sublist_self by lia.
          reflexivity.
        }
        assert (Hfold : fold_left (fun acc x : Z => acc + x) lv 0 = sum lv).
        {
          unfold sum.
          apply fold_symmetric.
          - intros. lia.
          - intros. lia.
        }
        rewrite Hfold in Hle.
        rewrite <- Hsum_full in Hle.
        lia.
Qed.

Lemma proof_of_p072_will_it_fly_return_wit_3 : p072_will_it_fly_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full q_pre q_size_pre lv).
  - dump_pre_spatial.
    unfold problem_72_spec.
    split.
    + left. reflexivity.
    + simpl. split.
      * intro Hfalse. discriminate.
      * intros Hspec.
        destruct Hspec as [Hrev _].
        pose proof H as Hneq.
        assert (Heq_at_i : Znth i lv 0 = Znth (q_size_pre - 1 - i) lv 0).
        {
          rewrite Hrev at 1.
          unfold Znth.
          rewrite rev_nth.
          2: {
            pose proof (Zlength_correct lv) as Hlen.
            lia.
          }
          assert (Hidx : (length lv - S (Z.to_nat i))%nat = Z.to_nat (q_size_pre - 1 - i)).
          {
            rewrite H3.
            rewrite Zlength_correct.
            rewrite Z2Nat.inj_sub by lia.
            rewrite Z2Nat.inj_sub by lia.
            simpl.
            lia.
          }
          rewrite Hidx.
          reflexivity.
        }
        congruence.
Qed.
