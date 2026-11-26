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
From SimpleC.EE.CAV.verify_20260626_05531312196_p064_vowels_count Require Import p064_vowels_count_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p064_vowels_count.
Local Open Scope sac.

Lemma proof_of_p064_vowels_count_entail_wit_1 : p064_vowels_count_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel (&( "n") # Int |-> len).
    cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - repeat split_pures; dump_pre_spatial; try assumption; try lia.
    unfold count_regular_vowels_upto.
    simpl.
    reflexivity.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_1 : p064_vowels_count_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - repeat split_pures; dump_pre_spatial; try assumption; try lia.
    assert (Hstep: count_regular_vowels_upto (i + 1) l =
                   count_regular_vowels_upto i l + 1).
    {
      assert (Hvowel_step:
                forall (j n c : Z) (xs : list Z),
                  0 <= j < n ->
                  Zlength xs = n ->
                  Znth j (xs ++ 0 :: nil) 0 = c ->
                  is_regular_vowel c = true ->
                  count_regular_vowels_upto (j + 1) xs =
                    count_regular_vowels_upto j xs + 1).
      {
        intros j n c xs Hj Hn Hc Hv.
        assert (Hsucc:
                  forall (m : nat) (ys : list Z),
                    (m < length ys)%nat ->
                    count_regular_vowels_list (firstn (S m) ys) =
                      count_regular_vowels_list (firstn m ys) +
                      (if is_regular_vowel (nth m ys 0) then 1 else 0)).
        {
          induction m; intros ys Hlen.
          - destruct ys as [| y ys]; simpl in *; lia.
          - destruct ys as [| y ys]; simpl in *; try lia.
            rewrite IHm by lia.
            lia.
        }
        assert (Hstep_gen:
                  forall (k : Z) (ys : list Z),
                    0 <= k < Zlength ys ->
                    count_regular_vowels_upto (k + 1) ys =
                      count_regular_vowels_upto k ys +
                      (if is_regular_vowel (Znth k ys 0) then 1 else 0)).
        {
          intros k ys Hk.
          unfold count_regular_vowels_upto, Znth.
          replace (Z.to_nat (k + 1)) with (S (Z.to_nat k)) by lia.
          rewrite Hsucc.
          - reflexivity.
          - apply Nat2Z.inj_lt.
            rewrite Z2Nat.id by lia.
            rewrite <- Zlength_correct.
            lia.
        }
        rewrite Hstep_gen by lia.
        rewrite app_Znth1 in Hc by lia.
        rewrite Hc.
        rewrite Hv.
        lia.
      }
      eapply Hvowel_step; eauto; try lia; vm_compute; reflexivity.
    }
    rewrite Hstep.
    lia.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_2 : p064_vowels_count_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - repeat split_pures; dump_pre_spatial; try assumption; try lia.
    assert (Hstep: count_regular_vowels_upto (i + 1) l =
                   count_regular_vowels_upto i l + 1).
    {
      assert (Hvowel_step:
                forall (j n c : Z) (xs : list Z),
                  0 <= j < n ->
                  Zlength xs = n ->
                  Znth j (xs ++ 0 :: nil) 0 = c ->
                  is_regular_vowel c = true ->
                  count_regular_vowels_upto (j + 1) xs =
                    count_regular_vowels_upto j xs + 1).
      {
        intros j n c xs Hj Hn Hc Hv.
        assert (Hsucc:
                  forall (m : nat) (ys : list Z),
                    (m < length ys)%nat ->
                    count_regular_vowels_list (firstn (S m) ys) =
                      count_regular_vowels_list (firstn m ys) +
                      (if is_regular_vowel (nth m ys 0) then 1 else 0)).
        {
          induction m; intros ys Hlen.
          - destruct ys as [| y ys]; simpl in *; lia.
          - destruct ys as [| y ys]; simpl in *; try lia.
            rewrite IHm by lia.
            lia.
        }
        assert (Hstep_gen:
                  forall (k : Z) (ys : list Z),
                    0 <= k < Zlength ys ->
                    count_regular_vowels_upto (k + 1) ys =
                      count_regular_vowels_upto k ys +
                      (if is_regular_vowel (Znth k ys 0) then 1 else 0)).
        {
          intros k ys Hk.
          unfold count_regular_vowels_upto, Znth.
          replace (Z.to_nat (k + 1)) with (S (Z.to_nat k)) by lia.
          rewrite Hsucc.
          - reflexivity.
          - apply Nat2Z.inj_lt.
            rewrite Z2Nat.id by lia.
            rewrite <- Zlength_correct.
            lia.
        }
        rewrite Hstep_gen by lia.
        rewrite app_Znth1 in Hc by lia.
        rewrite Hc.
        rewrite Hv.
        lia.
      }
      eapply Hvowel_step; eauto; try lia; vm_compute; reflexivity.
    }
    rewrite Hstep.
    lia.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_3 : p064_vowels_count_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - repeat split_pures; dump_pre_spatial; try assumption; try lia.
    assert (Hstep: count_regular_vowels_upto (i + 1) l =
                   count_regular_vowels_upto i l + 1).
    {
      assert (Hvowel_step:
                forall (j n c : Z) (xs : list Z),
                  0 <= j < n ->
                  Zlength xs = n ->
                  Znth j (xs ++ 0 :: nil) 0 = c ->
                  is_regular_vowel c = true ->
                  count_regular_vowels_upto (j + 1) xs =
                    count_regular_vowels_upto j xs + 1).
      {
        intros j n c xs Hj Hn Hc Hv.
        assert (Hsucc:
                  forall (m : nat) (ys : list Z),
                    (m < length ys)%nat ->
                    count_regular_vowels_list (firstn (S m) ys) =
                      count_regular_vowels_list (firstn m ys) +
                      (if is_regular_vowel (nth m ys 0) then 1 else 0)).
        {
          induction m; intros ys Hlen.
          - destruct ys as [| y ys]; simpl in *; lia.
          - destruct ys as [| y ys]; simpl in *; try lia.
            rewrite IHm by lia.
            lia.
        }
        assert (Hstep_gen:
                  forall (k : Z) (ys : list Z),
                    0 <= k < Zlength ys ->
                    count_regular_vowels_upto (k + 1) ys =
                      count_regular_vowels_upto k ys +
                      (if is_regular_vowel (Znth k ys 0) then 1 else 0)).
        {
          intros k ys Hk.
          unfold count_regular_vowels_upto, Znth.
          replace (Z.to_nat (k + 1)) with (S (Z.to_nat k)) by lia.
          rewrite Hsucc.
          - reflexivity.
          - apply Nat2Z.inj_lt.
            rewrite Z2Nat.id by lia.
            rewrite <- Zlength_correct.
            lia.
        }
        rewrite Hstep_gen by lia.
        rewrite app_Znth1 in Hc by lia.
        rewrite Hc.
        rewrite Hv.
        lia.
      }
      eapply Hvowel_step; eauto; try lia; vm_compute; reflexivity.
    }
    rewrite Hstep.
    lia.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_4 : p064_vowels_count_entail_wit_2_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - repeat split_pures; dump_pre_spatial; try assumption; try lia.
    assert (Hstep: count_regular_vowels_upto (i + 1) l =
                   count_regular_vowels_upto i l + 1).
    {
      assert (Hvowel_step:
                forall (j n c : Z) (xs : list Z),
                  0 <= j < n ->
                  Zlength xs = n ->
                  Znth j (xs ++ 0 :: nil) 0 = c ->
                  is_regular_vowel c = true ->
                  count_regular_vowels_upto (j + 1) xs =
                    count_regular_vowels_upto j xs + 1).
      {
        intros j n c xs Hj Hn Hc Hv.
        assert (Hsucc:
                  forall (m : nat) (ys : list Z),
                    (m < length ys)%nat ->
                    count_regular_vowels_list (firstn (S m) ys) =
                      count_regular_vowels_list (firstn m ys) +
                      (if is_regular_vowel (nth m ys 0) then 1 else 0)).
        {
          induction m; intros ys Hlen.
          - destruct ys as [| y ys]; simpl in *; lia.
          - destruct ys as [| y ys]; simpl in *; try lia.
            rewrite IHm by lia.
            lia.
        }
        assert (Hstep_gen:
                  forall (k : Z) (ys : list Z),
                    0 <= k < Zlength ys ->
                    count_regular_vowels_upto (k + 1) ys =
                      count_regular_vowels_upto k ys +
                      (if is_regular_vowel (Znth k ys 0) then 1 else 0)).
        {
          intros k ys Hk.
          unfold count_regular_vowels_upto, Znth.
          replace (Z.to_nat (k + 1)) with (S (Z.to_nat k)) by lia.
          rewrite Hsucc.
          - reflexivity.
          - apply Nat2Z.inj_lt.
            rewrite Z2Nat.id by lia.
            rewrite <- Zlength_correct.
            lia.
        }
        rewrite Hstep_gen by lia.
        rewrite app_Znth1 in Hc by lia.
        rewrite Hc.
        rewrite Hv.
        lia.
      }
      eapply Hvowel_step; eauto; try lia; vm_compute; reflexivity.
    }
    rewrite Hstep.
    lia.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_5 : p064_vowels_count_entail_wit_2_5.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - repeat split_pures; dump_pre_spatial; try assumption; try lia.
    assert (Hstep: count_regular_vowels_upto (i + 1) l =
                   count_regular_vowels_upto i l + 1).
    {
      assert (Hvowel_step:
                forall (j n c : Z) (xs : list Z),
                  0 <= j < n ->
                  Zlength xs = n ->
                  Znth j (xs ++ 0 :: nil) 0 = c ->
                  is_regular_vowel c = true ->
                  count_regular_vowels_upto (j + 1) xs =
                    count_regular_vowels_upto j xs + 1).
      {
        intros j n c xs Hj Hn Hc Hv.
        assert (Hsucc:
                  forall (m : nat) (ys : list Z),
                    (m < length ys)%nat ->
                    count_regular_vowels_list (firstn (S m) ys) =
                      count_regular_vowels_list (firstn m ys) +
                      (if is_regular_vowel (nth m ys 0) then 1 else 0)).
        {
          induction m; intros ys Hlen.
          - destruct ys as [| y ys]; simpl in *; lia.
          - destruct ys as [| y ys]; simpl in *; try lia.
            rewrite IHm by lia.
            lia.
        }
        assert (Hstep_gen:
                  forall (k : Z) (ys : list Z),
                    0 <= k < Zlength ys ->
                    count_regular_vowels_upto (k + 1) ys =
                      count_regular_vowels_upto k ys +
                      (if is_regular_vowel (Znth k ys 0) then 1 else 0)).
        {
          intros k ys Hk.
          unfold count_regular_vowels_upto, Znth.
          replace (Z.to_nat (k + 1)) with (S (Z.to_nat k)) by lia.
          rewrite Hsucc.
          - reflexivity.
          - apply Nat2Z.inj_lt.
            rewrite Z2Nat.id by lia.
            rewrite <- Zlength_correct.
            lia.
        }
        rewrite Hstep_gen by lia.
        rewrite app_Znth1 in Hc by lia.
        rewrite Hc.
        rewrite Hv.
        lia.
      }
      eapply Hvowel_step; eauto; try lia; vm_compute; reflexivity.
    }
    rewrite Hstep.
    lia.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_6 : p064_vowels_count_entail_wit_2_6.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - repeat split_pures; dump_pre_spatial; try assumption; try lia.
    assert (Hstep: count_regular_vowels_upto (i + 1) l =
                   count_regular_vowels_upto i l + 1).
    {
      assert (Hvowel_step:
                forall (j n c : Z) (xs : list Z),
                  0 <= j < n ->
                  Zlength xs = n ->
                  Znth j (xs ++ 0 :: nil) 0 = c ->
                  is_regular_vowel c = true ->
                  count_regular_vowels_upto (j + 1) xs =
                    count_regular_vowels_upto j xs + 1).
      {
        intros j n c xs Hj Hn Hc Hv.
        assert (Hsucc:
                  forall (m : nat) (ys : list Z),
                    (m < length ys)%nat ->
                    count_regular_vowels_list (firstn (S m) ys) =
                      count_regular_vowels_list (firstn m ys) +
                      (if is_regular_vowel (nth m ys 0) then 1 else 0)).
        {
          induction m; intros ys Hlen.
          - destruct ys as [| y ys]; simpl in *; lia.
          - destruct ys as [| y ys]; simpl in *; try lia.
            rewrite IHm by lia.
            lia.
        }
        assert (Hstep_gen:
                  forall (k : Z) (ys : list Z),
                    0 <= k < Zlength ys ->
                    count_regular_vowels_upto (k + 1) ys =
                      count_regular_vowels_upto k ys +
                      (if is_regular_vowel (Znth k ys 0) then 1 else 0)).
        {
          intros k ys Hk.
          unfold count_regular_vowels_upto, Znth.
          replace (Z.to_nat (k + 1)) with (S (Z.to_nat k)) by lia.
          rewrite Hsucc.
          - reflexivity.
          - apply Nat2Z.inj_lt.
            rewrite Z2Nat.id by lia.
            rewrite <- Zlength_correct.
            lia.
        }
        rewrite Hstep_gen by lia.
        rewrite app_Znth1 in Hc by lia.
        rewrite Hc.
        rewrite Hv.
        lia.
      }
      eapply Hvowel_step; eauto; try lia; vm_compute; reflexivity.
    }
    rewrite Hstep.
    lia.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_7 : p064_vowels_count_entail_wit_2_7.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - repeat split_pures; dump_pre_spatial; try assumption; try lia.
    assert (Hstep: count_regular_vowels_upto (i + 1) l =
                   count_regular_vowels_upto i l + 1).
    {
      assert (Hvowel_step:
                forall (j n c : Z) (xs : list Z),
                  0 <= j < n ->
                  Zlength xs = n ->
                  Znth j (xs ++ 0 :: nil) 0 = c ->
                  is_regular_vowel c = true ->
                  count_regular_vowels_upto (j + 1) xs =
                    count_regular_vowels_upto j xs + 1).
      {
        intros j n c xs Hj Hn Hc Hv.
        assert (Hsucc:
                  forall (m : nat) (ys : list Z),
                    (m < length ys)%nat ->
                    count_regular_vowels_list (firstn (S m) ys) =
                      count_regular_vowels_list (firstn m ys) +
                      (if is_regular_vowel (nth m ys 0) then 1 else 0)).
        {
          induction m; intros ys Hlen.
          - destruct ys as [| y ys]; simpl in *; lia.
          - destruct ys as [| y ys]; simpl in *; try lia.
            rewrite IHm by lia.
            lia.
        }
        assert (Hstep_gen:
                  forall (k : Z) (ys : list Z),
                    0 <= k < Zlength ys ->
                    count_regular_vowels_upto (k + 1) ys =
                      count_regular_vowels_upto k ys +
                      (if is_regular_vowel (Znth k ys 0) then 1 else 0)).
        {
          intros k ys Hk.
          unfold count_regular_vowels_upto, Znth.
          replace (Z.to_nat (k + 1)) with (S (Z.to_nat k)) by lia.
          rewrite Hsucc.
          - reflexivity.
          - apply Nat2Z.inj_lt.
            rewrite Z2Nat.id by lia.
            rewrite <- Zlength_correct.
            lia.
        }
        rewrite Hstep_gen by lia.
        rewrite app_Znth1 in Hc by lia.
        rewrite Hc.
        rewrite Hv.
        lia.
      }
      eapply Hvowel_step; eauto; try lia; vm_compute; reflexivity.
    }
    rewrite Hstep.
    lia.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_8 : p064_vowels_count_entail_wit_2_8.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - repeat split_pures; dump_pre_spatial; try assumption; try lia.
    assert (Hstep: count_regular_vowels_upto (i + 1) l =
                   count_regular_vowels_upto i l + 1).
    {
      assert (Hvowel_step:
                forall (j n c : Z) (xs : list Z),
                  0 <= j < n ->
                  Zlength xs = n ->
                  Znth j (xs ++ 0 :: nil) 0 = c ->
                  is_regular_vowel c = true ->
                  count_regular_vowels_upto (j + 1) xs =
                    count_regular_vowels_upto j xs + 1).
      {
        intros j n c xs Hj Hn Hc Hv.
        assert (Hsucc:
                  forall (m : nat) (ys : list Z),
                    (m < length ys)%nat ->
                    count_regular_vowels_list (firstn (S m) ys) =
                      count_regular_vowels_list (firstn m ys) +
                      (if is_regular_vowel (nth m ys 0) then 1 else 0)).
        {
          induction m; intros ys Hlen.
          - destruct ys as [| y ys]; simpl in *; lia.
          - destruct ys as [| y ys]; simpl in *; try lia.
            rewrite IHm by lia.
            lia.
        }
        assert (Hstep_gen:
                  forall (k : Z) (ys : list Z),
                    0 <= k < Zlength ys ->
                    count_regular_vowels_upto (k + 1) ys =
                      count_regular_vowels_upto k ys +
                      (if is_regular_vowel (Znth k ys 0) then 1 else 0)).
        {
          intros k ys Hk.
          unfold count_regular_vowels_upto, Znth.
          replace (Z.to_nat (k + 1)) with (S (Z.to_nat k)) by lia.
          rewrite Hsucc.
          - reflexivity.
          - apply Nat2Z.inj_lt.
            rewrite Z2Nat.id by lia.
            rewrite <- Zlength_correct.
            lia.
        }
        rewrite Hstep_gen by lia.
        rewrite app_Znth1 in Hc by lia.
        rewrite Hc.
        rewrite Hv.
        lia.
      }
      eapply Hvowel_step; eauto; try lia; vm_compute; reflexivity.
    }
    rewrite Hstep.
    lia.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_9 : p064_vowels_count_entail_wit_2_9.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - repeat split_pures; dump_pre_spatial; try assumption; try lia.
    assert (Hstep: count_regular_vowels_upto (i + 1) l =
                   count_regular_vowels_upto i l + 1).
    {
      assert (Hvowel_step:
                forall (j n c : Z) (xs : list Z),
                  0 <= j < n ->
                  Zlength xs = n ->
                  Znth j (xs ++ 0 :: nil) 0 = c ->
                  is_regular_vowel c = true ->
                  count_regular_vowels_upto (j + 1) xs =
                    count_regular_vowels_upto j xs + 1).
      {
        intros j n c xs Hj Hn Hc Hv.
        assert (Hsucc:
                  forall (m : nat) (ys : list Z),
                    (m < length ys)%nat ->
                    count_regular_vowels_list (firstn (S m) ys) =
                      count_regular_vowels_list (firstn m ys) +
                      (if is_regular_vowel (nth m ys 0) then 1 else 0)).
        {
          induction m; intros ys Hlen.
          - destruct ys as [| y ys]; simpl in *; lia.
          - destruct ys as [| y ys]; simpl in *; try lia.
            rewrite IHm by lia.
            lia.
        }
        assert (Hstep_gen:
                  forall (k : Z) (ys : list Z),
                    0 <= k < Zlength ys ->
                    count_regular_vowels_upto (k + 1) ys =
                      count_regular_vowels_upto k ys +
                      (if is_regular_vowel (Znth k ys 0) then 1 else 0)).
        {
          intros k ys Hk.
          unfold count_regular_vowels_upto, Znth.
          replace (Z.to_nat (k + 1)) with (S (Z.to_nat k)) by lia.
          rewrite Hsucc.
          - reflexivity.
          - apply Nat2Z.inj_lt.
            rewrite Z2Nat.id by lia.
            rewrite <- Zlength_correct.
            lia.
        }
        rewrite Hstep_gen by lia.
        rewrite app_Znth1 in Hc by lia.
        rewrite Hc.
        rewrite Hv.
        lia.
      }
      eapply Hvowel_step; eauto; try lia; vm_compute; reflexivity.
    }
    rewrite Hstep.
    lia.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_10 : p064_vowels_count_entail_wit_2_10.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - repeat split_pures; dump_pre_spatial; try assumption; try lia.
    assert (Hstep: count_regular_vowels_upto (i + 1) l =
                   count_regular_vowels_upto i l + 1).
    {
      assert (Hvowel_step:
                forall (j n c : Z) (xs : list Z),
                  0 <= j < n ->
                  Zlength xs = n ->
                  Znth j (xs ++ 0 :: nil) 0 = c ->
                  is_regular_vowel c = true ->
                  count_regular_vowels_upto (j + 1) xs =
                    count_regular_vowels_upto j xs + 1).
      {
        intros j n c xs Hj Hn Hc Hv.
        assert (Hsucc:
                  forall (m : nat) (ys : list Z),
                    (m < length ys)%nat ->
                    count_regular_vowels_list (firstn (S m) ys) =
                      count_regular_vowels_list (firstn m ys) +
                      (if is_regular_vowel (nth m ys 0) then 1 else 0)).
        {
          induction m; intros ys Hlen.
          - destruct ys as [| y ys]; simpl in *; lia.
          - destruct ys as [| y ys]; simpl in *; try lia.
            rewrite IHm by lia.
            lia.
        }
        assert (Hstep_gen:
                  forall (k : Z) (ys : list Z),
                    0 <= k < Zlength ys ->
                    count_regular_vowels_upto (k + 1) ys =
                      count_regular_vowels_upto k ys +
                      (if is_regular_vowel (Znth k ys 0) then 1 else 0)).
        {
          intros k ys Hk.
          unfold count_regular_vowels_upto, Znth.
          replace (Z.to_nat (k + 1)) with (S (Z.to_nat k)) by lia.
          rewrite Hsucc.
          - reflexivity.
          - apply Nat2Z.inj_lt.
            rewrite Z2Nat.id by lia.
            rewrite <- Zlength_correct.
            lia.
        }
        rewrite Hstep_gen by lia.
        rewrite app_Znth1 in Hc by lia.
        rewrite Hc.
        rewrite Hv.
        lia.
      }
      eapply Hvowel_step; eauto; try lia; vm_compute; reflexivity.
    }
    rewrite Hstep.
    lia.
Qed.

Lemma proof_of_p064_vowels_count_entail_wit_2_11 : p064_vowels_count_entail_wit_2_11.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - repeat split_pures; dump_pre_spatial; try assumption; try lia.
    assert (Hstep: count_regular_vowels_upto (i + 1) l =
                   count_regular_vowels_upto i l).
    {
      assert (Hnonvowel_step:
                forall (j n c : Z) (xs : list Z),
                  0 <= j < n ->
                  Zlength xs = n ->
                  Znth j (xs ++ 0 :: nil) 0 = c ->
                  is_regular_vowel c = false ->
                  count_regular_vowels_upto (j + 1) xs =
                    count_regular_vowels_upto j xs).
      {
        intros j n c xs Hj Hn Hc Hnon.
        assert (Hsucc:
                  forall (m : nat) (ys : list Z),
                    (m < length ys)%nat ->
                    count_regular_vowels_list (firstn (S m) ys) =
                      count_regular_vowels_list (firstn m ys) +
                      (if is_regular_vowel (nth m ys 0) then 1 else 0)).
        {
          induction m; intros ys Hlen.
          - destruct ys as [| y ys]; simpl in *; lia.
          - destruct ys as [| y ys]; simpl in *; try lia.
            rewrite IHm by lia.
            lia.
        }
        assert (Hstep_gen:
                  forall (k : Z) (ys : list Z),
                    0 <= k < Zlength ys ->
                    count_regular_vowels_upto (k + 1) ys =
                      count_regular_vowels_upto k ys +
                      (if is_regular_vowel (Znth k ys 0) then 1 else 0)).
        {
          intros k ys Hk.
          unfold count_regular_vowels_upto, Znth.
          replace (Z.to_nat (k + 1)) with (S (Z.to_nat k)) by lia.
          rewrite Hsucc.
          - reflexivity.
          - apply Nat2Z.inj_lt.
            rewrite Z2Nat.id by lia.
            rewrite <- Zlength_correct.
            lia.
        }
        rewrite Hstep_gen by lia.
        rewrite app_Znth1 in Hc by lia.
        rewrite Hc.
        rewrite Hnon.
        lia.
      }
      eapply Hnonvowel_step; eauto; try lia.
      unfold is_regular_vowel.
      repeat match goal with
             | |- context[Z.eqb ?x ?a] =>
                 let E := fresh "E" in
                 destruct (Z.eqb x a) eqn:E; [apply Z.eqb_eq in E; congruence | simpl]
             end.
      reflexivity.
    }
    rewrite Hstep.
    lia.
Qed.

Lemma proof_of_p064_vowels_count_return_wit_1 : p064_vowels_count_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - repeat split_pures; dump_pre_spatial; try assumption.
    unfold problem_64_spec.
    replace i with len in H12 by lia.
    assert (Hcount_upto_full:
              forall (n : Z) (xs : list Z),
                0 <= n ->
                Zlength xs = n ->
                count_regular_vowels_upto n xs = count_regular_vowels_list xs).
    {
      intros n xs Hnonneg Hn.
      unfold count_regular_vowels_upto.
      rewrite firstn_all2.
      - reflexivity.
      - rewrite Zlength_correct in Hn.
        lia.
    }
    rewrite Hcount_upto_full in H12 by lia.
    rewrite H12.
    assert (Hlast_y_add_eq_1:
              forall (n c : Z) (xs : list Z),
                n > 0 ->
                Zlength xs = n ->
                Znth (n - 1) (xs ++ 0 :: nil) 0 = c ->
                is_y c = true ->
                last_y_add xs = 1).
    {
      intros n c xs Hpos Hn Hc Hy.
      unfold last_y_add.
      rewrite Hn.
      destruct (Z.eqb n 0) eqn:Hzero.
      - apply Z.eqb_eq in Hzero; lia.
      - rewrite app_Znth1 in Hc by lia.
        rewrite Hc.
      rewrite Hy.
      reflexivity.
    }
    rewrite (Hlast_y_add_eq_1 len 121 l) by (eauto; try lia; vm_compute; reflexivity).
    lia.
Qed.

Lemma proof_of_p064_vowels_count_return_wit_2 : p064_vowels_count_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - repeat split_pures; dump_pre_spatial; try assumption.
    unfold problem_64_spec.
    replace i with len in H13 by lia.
    assert (Hcount_upto_full:
              forall (n : Z) (xs : list Z),
                0 <= n ->
                Zlength xs = n ->
                count_regular_vowels_upto n xs = count_regular_vowels_list xs).
    {
      intros n xs Hnonneg Hn.
      unfold count_regular_vowels_upto.
      rewrite firstn_all2.
      - reflexivity.
      - rewrite Zlength_correct in Hn.
        lia.
    }
    rewrite Hcount_upto_full in H13 by lia.
    rewrite H13.
    assert (Hlast_y_add_eq_1:
              forall (n c : Z) (xs : list Z),
                n > 0 ->
                Zlength xs = n ->
                Znth (n - 1) (xs ++ 0 :: nil) 0 = c ->
                is_y c = true ->
                last_y_add xs = 1).
    {
      intros n c xs Hpos Hn Hc Hy.
      unfold last_y_add.
      rewrite Hn.
      destruct (Z.eqb n 0) eqn:Hzero.
      - apply Z.eqb_eq in Hzero; lia.
      - rewrite app_Znth1 in Hc by lia.
        rewrite Hc.
      rewrite Hy.
      reflexivity.
    }
    rewrite (Hlast_y_add_eq_1 len 89 l) by (eauto; try lia; vm_compute; reflexivity).
    lia.
Qed.

Lemma proof_of_p064_vowels_count_return_wit_3 : p064_vowels_count_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - repeat split_pures; dump_pre_spatial; try assumption.
    unfold problem_64_spec.
    assert (Hlen0: len = 0) by lia.
    subst len.
    replace i with 0 in H11 by lia.
    assert (Hcount0: count = 0) by lia.
    subst count.
    assert (Hcount_empty:
              forall (xs : list Z),
                Zlength xs = 0 ->
                count_regular_vowels_list xs = 0).
    {
      intros xs Hn.
      destruct xs as [| x xs]; simpl; auto.
      rewrite Zlength_cons in Hn.
      pose proof (Zlength_nonneg xs).
      lia.
    }
    assert (Hlast_empty:
              forall (xs : list Z),
                Zlength xs = 0 ->
                last_y_add xs = 0).
    {
      intros xs Hn.
      unfold last_y_add.
      rewrite Hn.
      reflexivity.
    }
    rewrite Hcount_empty by assumption.
    rewrite Hlast_empty by assumption.
    lia.
Qed.

Lemma proof_of_p064_vowels_count_return_wit_4 : p064_vowels_count_return_wit_4.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - repeat split_pures; dump_pre_spatial; try assumption.
    unfold problem_64_spec.
    replace i with len in H13 by lia.
    assert (Hcount_upto_full:
              forall (n : Z) (xs : list Z),
                0 <= n ->
                Zlength xs = n ->
                count_regular_vowels_upto n xs = count_regular_vowels_list xs).
    {
      intros n xs Hnonneg Hn.
      unfold count_regular_vowels_upto.
      rewrite firstn_all2.
      - reflexivity.
      - rewrite Zlength_correct in Hn.
        lia.
    }
    rewrite Hcount_upto_full in H13 by lia.
    rewrite H13.
    assert (Hlast_y_add_eq_0_non_y:
              forall (n c : Z) (xs : list Z),
                n > 0 ->
                Zlength xs = n ->
                Znth (n - 1) (xs ++ 0 :: nil) 0 = c ->
                is_y c = false ->
                last_y_add xs = 0).
    {
      intros n c xs Hpos Hn Hc Hy.
      unfold last_y_add.
      rewrite Hn.
      destruct (Z.eqb n 0) eqn:Hzero.
      - apply Z.eqb_eq in Hzero; lia.
      - rewrite app_Znth1 in Hc by lia.
        rewrite Hc.
      rewrite Hy.
      reflexivity.
    }
    rewrite (Hlast_y_add_eq_0_non_y len (Znth (len - 1) (l ++ 0 :: nil) 0) l).
    + lia.
    + lia.
    + assumption.
    + reflexivity.
    + unfold is_y.
      repeat match goal with
             | |- context[Z.eqb ?x ?a] =>
                 let E := fresh "E" in
                 destruct (Z.eqb x a) eqn:E; [apply Z.eqb_eq in E; congruence | simpl]
             end.
      reflexivity.
Qed.
