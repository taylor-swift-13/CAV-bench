Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260613_13082610398_p072_will_it_fly Require Import p072_will_it_fly_goal.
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
  split_pures;
    dump_pre_spatial;
    pose proof (H7 (i + 1)) as Hrange;
    assert (0 <= i + 1 <= Zlength lv) as Hidx by (rewrite <- H5; lia);
    specialize (Hrange Hidx);
    rewrite (sublist_split 0 (i + 1) i lv) in Hrange by lia;
    rewrite sum_app in Hrange;
    rewrite (sublist_single 0 i lv) in Hrange by lia;
    simpl in Hrange;
    rewrite <- H8 in Hrange;
    lia.
Qed.

Lemma proof_of_p072_will_it_fly_entail_wit_1 : p072_will_it_fly_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p072_will_it_fly_entail_wit_3 : p072_will_it_fly_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full q_pre q_size_pre lv).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial.
      rewrite (sublist_split 0 (i + 1) i lv) by lia.
      rewrite sum_app.
      rewrite (sublist_single 0 i lv) by lia.
      simpl.
      rewrite <- H8.
      lia.
    + dump_pre_spatial.
      intros k Hk.
      assert (k < i \/ k = i) as Hcase by lia.
      destruct Hcase as [Hlt | Heq].
      * apply H9. lia.
      * subst k. exact H.
Qed.

Lemma proof_of_p072_will_it_fly_entail_wit_4 : p072_will_it_fly_entail_wit_4.
Proof.
  pre_process.
  assert (Hi : i = q_size_pre) by lia.
  split_pure_spatial.
  - cancel (IntArray.full q_pre q_size_pre lv).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact Hi.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial.
      rewrite H8.
      rewrite Hi.
      rewrite (sublist_self lv q_size_pre) by exact H5.
      reflexivity.
    + dump_pre_spatial. intros k Hk. apply H9. lia.
    + dump_pre_spatial. exact H.
Qed.

Lemma proof_of_p072_will_it_fly_entail_wit_5 : p072_will_it_fly_entail_wit_5.
Proof.
  pre_process.
  assert (Hi : i = q_size_pre) by lia.
  split_pure_spatial.
  - cancel (IntArray.full q_pre q_size_pre lv).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact Hi.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial.
      rewrite H8.
      rewrite Hi.
      rewrite (sublist_self lv q_size_pre) by exact H5.
      reflexivity.
    + dump_pre_spatial. intros k Hk. apply H9. lia.
    + dump_pre_spatial. exact H.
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
    + split.
      * intros _.
        split.
        -- apply (@list_eq_nth Z lv (rev lv) 0).
           ++ rewrite length_rev. reflexivity.
           ++ intros n Hn.
              rewrite rev_nth by exact Hn.
              specialize (H6 (Z.of_nat n)).
              assert (0 <= Z.of_nat n /\ Z.of_nat n < q_size_pre) as HnZ.
              { rewrite H2, Zlength_correct. lia. }
              specialize (H6 HnZ).
              rewrite H2 in H6.
              rewrite Zlength_correct in H6.
              unfold Znth in H6.
              replace (Z.to_nat (Z.of_nat n)) with n in H6 by lia.
              replace (Z.to_nat (Z.of_nat (length lv) - 1 - Z.of_nat n))
                with (length lv - S n)%nat in H6 by lia.
              exact H6.
        -- assert (Hfold_acc : forall acc xs,
               fold_left (fun acc x => acc + x) xs acc = acc + sum xs).
           {
             intros acc xs.
             revert acc.
             induction xs as [|a xs IH]; intros acc; simpl.
             - lia.
             - rewrite IH. lia.
           }
           pose proof (Hfold_acc 0 lv) as Hfold.
           simpl in Hfold.
           rewrite Hfold.
           rewrite <- H5.
           exact H7.
      * intros _. reflexivity.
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
    + split.
      * intros Hfalse. discriminate Hfalse.
      * intros [_ Hsum].
        assert (Hfold_acc : forall acc xs,
               fold_left (fun acc x => acc + x) xs acc = acc + sum xs).
        {
          intros acc xs.
          revert acc.
          induction xs as [|a xs IH]; intros acc; simpl.
          - lia.
          - rewrite IH. lia.
        }
        pose proof (Hfold_acc 0 lv) as Hfold.
        simpl in Hfold.
        rewrite Hfold in Hsum.
        rewrite <- H5 in Hsum.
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
    + split.
      * intros Hfalse. discriminate Hfalse.
      * intros [Hpal _].
        assert (Hlen : length lv = Z.to_nat q_size_pre).
        {
          rewrite H3, Zlength_correct, Nat2Z.id.
          reflexivity.
        }
        exfalso.
        apply H7.
        rewrite Hpal at 1.
        unfold Znth.
        rewrite rev_nth.
        2: { rewrite Hlen. apply Z2Nat.inj_lt; lia. }
        rewrite Hlen.
        replace (Z.to_nat q_size_pre - S (Z.to_nat i))%nat
          with (Z.to_nat (q_size_pre - 1 - i))%nat by lia.
        reflexivity.
Qed.
