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
From SimpleC.EE.CAV.verify_20260704_23312614505_p072_will_it_fly Require Import p072_will_it_fly_goal.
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
  split_pures.
  - dump_pre_spatial.
    specialize (H5 (i + 1)).
    assert (0 <= i + 1 <= Zlength lv) by (rewrite <- H3; lia).
    specialize (H5 H10).
    destruct H5 as [_ H5].
    rewrite (sublist_split 0 (i + 1) i lv) in H5 by lia.
    rewrite sum_app in H5.
    rewrite (sublist_single 0 i lv) in H5 by lia.
    simpl in H5.
    rewrite <- H8 in H5.
    lia.
  - dump_pre_spatial.
    specialize (H5 (i + 1)).
    assert (0 <= i + 1 <= Zlength lv) by (rewrite <- H3; lia).
    specialize (H5 H10).
    destruct H5 as [H5 _].
    rewrite (sublist_split 0 (i + 1) i lv) in H5 by lia.
    rewrite sum_app in H5.
    rewrite (sublist_single 0 i lv) in H5 by lia.
    simpl in H5.
    rewrite <- H8 in H5.
    lia.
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
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite H8.
      rewrite (sublist_split 0 (i + 1) i lv) by lia.
      rewrite sum_app.
      rewrite (sublist_single 0 i lv) by lia.
      simpl.
      lia.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z.eq_dec k i) as [-> | Hneq].
      * exact H.
      * apply H9. lia.
Qed.

Lemma proof_of_p072_will_it_fly_return_wit_1 : p072_will_it_fly_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full q_pre q_size_pre lv).
  - dump_pre_spatial.
    unfold problem_72_spec.
    split.
    + right; reflexivity.
    + split; [intros Htrue | intros Hproof; reflexivity].
      split.
      * assert (Hi : i = q_size_pre) by lia.
        subst i.
        apply list_eq_nth with (d := 0).
        -- rewrite length_rev. reflexivity.
        -- intros n Hn.
           rewrite rev_nth with (d := 0) by exact Hn.
           specialize (H9 (Z.of_nat n)).
           assert (0 <= Z.of_nat n < q_size_pre) by (rewrite H3, Zlength_correct; lia).
           specialize (H9 H10).
           unfold Znth in H9.
           rewrite Nat2Z.id in H9.
           assert (Hidx : q_size_pre - 1 - Z.of_nat n = Z.of_nat (length lv - S n))
             by (rewrite H3, Zlength_correct; lia).
           rewrite Hidx in H9.
           rewrite Nat2Z.id in H9.
           exact H9.
      * assert (Hi : i = q_size_pre) by lia.
        subst i.
        assert (Hsum_total : s = sum lv).
        {
          rewrite H8, H3.
          unfold sublist.
          simpl.
          rewrite firstn_all2 by (rewrite Zlength_correct; lia).
          reflexivity.
        }
        assert (Hfold_sum : forall l acc, fold_left (fun acc x => acc + x) l acc = acc + sum l).
        {
          induction l as [|x xs IH]; intros acc; simpl.
          - lia.
          - rewrite IH. lia.
        }
        pose proof (Hfold_sum lv 0) as Hfold_eq.
        simpl in Hfold_eq.
        rewrite Hfold_eq.
        rewrite <- Hsum_total.
        exact H.
Qed.

Lemma proof_of_p072_will_it_fly_return_wit_2 : p072_will_it_fly_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full q_pre q_size_pre lv).
  - dump_pre_spatial.
    unfold problem_72_spec.
    split.
    + left; reflexivity.
    + split; [intro Hbad; discriminate Hbad | intro HP].
      destruct HP as [_ Hsum_le].
      assert (Hi : i = q_size_pre) by lia.
      subst i.
      assert (Hsum_total : s = sum lv).
      {
        rewrite H8, H3.
        unfold sublist.
        simpl.
        rewrite firstn_all2 by (rewrite Zlength_correct; lia).
        reflexivity.
      }
      assert (Hfold_sum : forall l acc, fold_left (fun acc x => acc + x) l acc = acc + sum l).
      {
        induction l as [|x xs IH]; intros acc; simpl.
        - lia.
        - rewrite IH. lia.
      }
      pose proof (Hfold_sum lv 0) as Hfold_eq.
      simpl in Hfold_eq.
      rewrite Hfold_eq in Hsum_le.
      rewrite <- Hsum_total in Hsum_le.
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
    + left; reflexivity.
    + split; [intro Hbad; discriminate Hbad | intro HP].
      exfalso.
      destruct HP as [Hpal _].
      assert (Hrev : Znth i (rev lv) 0 = Znth (q_size_pre - 1 - i) lv 0).
      {
        unfold Znth.
        assert (Hlt_nat : (Z.to_nat i < length lv)%nat).
        {
          assert (Hlen_nat : length lv = Z.to_nat q_size_pre).
          {
            rewrite H3, Zlength_correct.
            rewrite Nat2Z.id.
            reflexivity.
          }
          rewrite Hlen_nat.
          apply Z2Nat.inj_lt; lia.
        }
        rewrite rev_nth with (d := 0) by exact Hlt_nat.
        replace (length lv - S (Z.to_nat i))%nat with (Z.to_nat (q_size_pre - 1 - i)).
        - reflexivity.
        - assert (Hidx : q_size_pre - 1 - i = Z.of_nat (length lv - S (Z.to_nat i)))
            by (rewrite H3, Zlength_correct; lia).
          rewrite Hidx.
          apply Nat2Z.id.
      }
      rewrite <- Hpal in Hrev.
      apply H.
      exact Hrev.
Qed.
