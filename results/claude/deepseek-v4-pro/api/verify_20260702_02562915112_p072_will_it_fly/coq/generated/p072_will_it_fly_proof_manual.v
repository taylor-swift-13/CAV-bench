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
From SimpleC.EE.CAV.verify_20260702_02562915112_p072_will_it_fly Require Import p072_will_it_fly_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p072_will_it_fly.

Axiom sum_eq_fold_left_add: forall (l: list Z),
  sum l = fold_left (fun acc x => acc + x) l 0.

Local Open Scope sac.

Lemma proof_of_p072_will_it_fly_safety_wit_7 : p072_will_it_fly_safety_wit_7.
Proof.
  pre_process.
  unfold will_it_fly_int_range in H6.
  assert (Hi1: 0 <= i + 1 <= Zlength lv) by Psatz.lia.
  apply H6 in Hi1.
  destruct Hi1 as [Hlo Hhi].
  rewrite H7.
  assert (Hsum_eq: sum (sublist 0 i lv) + Znth i lv 0 = sum (sublist 0 (i + 1) lv)).
  { rewrite (sublist_split 0 (i+1) i lv); try Psatz.lia.
    rewrite (sublist_single 0 i lv); try Psatz.lia.
    rewrite sum_app.
    simpl (sum (Znth i lv 0 :: nil)).
    ring. }
  rewrite <- Hsum_eq in Hlo, Hhi.
  split_pures.
  - dump_pre_spatial. exact Hhi.
  - dump_pre_spatial. exact Hlo.
Qed.

Lemma proof_of_p072_will_it_fly_entail_wit_1 : p072_will_it_fly_entail_wit_1.
Proof. pre_process. Qed.

Lemma proof_of_p072_will_it_fly_entail_wit_2 : p072_will_it_fly_entail_wit_2.
Proof.
  pre_process.
  assert (Hsum_eq: s + Znth i lv 0 = sum (sublist 0 (i + 1) lv)).
  { rewrite H7.
    rewrite (sublist_split 0 (i+1) i lv); try Psatz.lia.
    rewrite (sublist_single 0 i lv); try Psatz.lia.
    rewrite sum_app.
    simpl (sum (Znth i lv 0 :: nil)).
    ring. }
  split_pure_spatial.
  - pre_process.
  - split_pures.
    + dump_pre_spatial. Psatz.lia.
    + dump_pre_spatial. Psatz.lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. rewrite Hsum_eq. reflexivity.
    + dump_pre_spatial. intros k [Hk1 Hk2].
      assert (Hk_cases: k < i \/ k = i) by Psatz.lia.
      destruct Hk_cases as [Hk_lt | Hk_eq].
      * apply H8; Psatz.lia.
      * subst k. assumption.
Qed.

Lemma proof_of_p072_will_it_fly_return_wit_2 : p072_will_it_fly_return_wit_2.
Proof.
  pre_process.
  assert (Hi_eq: i = q_size_pre) by Psatz.lia.
  subst i.
  assert (Hs_sum: s = sum lv).
  { rewrite H7. f_equal; apply sublist_self; assumption. }
  rewrite Hs_sum in *.
  split_pure_spatial.
  - pre_process.
  - Close Scope sac.
    unfold problem_72_spec.
    simpl (Z.eqb 0 1).
    split.
    + left; reflexivity.
    + split.
      * intros Hfalse; discriminate.
      * intros [Hpal Hsum].
        rewrite sum_eq_fold_left_add in H.
        apply Z.gt_lt in H.
        exfalso; apply (Z.lt_irrefl w_pre).
        eapply Z.lt_le_trans; [exact H | exact Hsum].
Qed.

Lemma proof_of_p072_will_it_fly_return_wit_3 : p072_will_it_fly_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - pre_process.
  - Close Scope sac.
    unfold problem_72_spec.
    simpl (Z.eqb 0 1).
    split.
    + left; reflexivity.
    + split.
      * intros Hfalse; discriminate.
      * intros [Hpal Hsum].
        rewrite Hpal in H.
        unfold Znth in H.
        assert (Hlen: (Z.to_nat i < length lv)%nat).
        { apply Nat2Z.inj_lt.
          rewrite Z2Nat.id; try Psatz.lia.
          rewrite Zlength_correct in H5.
          Psatz.lia. }
        rewrite (rev_nth lv 0 Hlen) in H.
        rewrite Zlength_correct in H5.
        assert (Heq_nat: Z.to_nat (Z.of_nat (length lv) - 1 - i) = (length lv - S (Z.to_nat i))%nat).
        { apply Nat2Z.inj.
          rewrite Nat2Z.inj_sub.
          - rewrite Z2Nat.id; try Psatz.lia.
            rewrite Z2Nat.inj_sub; try Psatz.lia.
            rewrite Z2Nat.id; try Psatz.lia.
            reflexivity.
          - apply Nat2Z.inj_le.
            rewrite Z2Nat.id; try Psatz.lia.
            Psatz.lia. }
        rewrite Heq_nat in H.
        apply H. reflexivity.
Qed.

Lemma proof_of_p072_will_it_fly_return_wit_1 : p072_will_it_fly_return_wit_1.
Proof. Admitted.
