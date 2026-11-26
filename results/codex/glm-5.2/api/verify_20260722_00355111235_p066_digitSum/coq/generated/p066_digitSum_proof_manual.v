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
From SimpleC.EE.CAV.verify_20260722_00355111235_p066_digitSum Require Import p066_digitSum_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p066_digitSum.
Local Open Scope sac.

Lemma proof_of_p066_digitSum_safety_wit_5 : p066_digitSum_safety_wit_5.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (HiZlen : i < Zlength l) by lia.
    assert (Hznth : Znth i (l ++ 0 :: nil) 0 = Znth i l 0) by (apply app_Znth1; lia).
    rewrite Hznth.
    specialize (H9 i H2 HiZlen). destruct H9 as [_ Hbound].
    rewrite <- H7 in Hbound. lia.
  - dump_pre_spatial.
    assert (HiZlen : i < Zlength l) by lia.
    assert (Hznth : Znth i (l ++ 0 :: nil) 0 = Znth i l 0) by (apply app_Znth1; lia).
    rewrite Hznth.
    specialize (H9 i H2 HiZlen). destruct H9 as [Hbound _].
    rewrite <- H7 in Hbound. lia.
Qed.

Lemma proof_of_p066_digitSum_entail_wit_1 : p066_digitSum_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. unfold sum_upper_upto. simpl. reflexivity.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H0.
Qed.

Lemma proof_of_p066_digitSum_entail_wit_2_1 : p066_digitSum_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial.
      assert (HiZlen : i < Zlength l) by lia.
      assert (Hznth : Znth i (l ++ 0 :: nil) 0 = Znth i l 0) by (apply app_Znth1; lia).
      rewrite Hznth in *.
      assert (Hisupper : is_upper (Znth i l 0) = true).
      { unfold is_upper. apply andb_true_intro. split; apply Z.leb_le; lia. }
      assert (Hstep : sum_upper_upto (i + 1) l = sum_upper_upto i l + (if is_upper (Znth i l 0) then Znth i l 0 else 0)).
      { unfold sum_upper_upto, Znth.
        assert (Hznat : Z.to_nat (i + 1) = S (Z.to_nat i)) by (apply Z2Nat.inj_succ; exact H2).
        rewrite Hznat.
        assert (Hgen : forall (n : nat) (l' : list Z), (n < length l')%nat ->
          sum_upper_list (firstn (S n) l') = sum_upper_list (firstn n l') + (if is_upper (nth n l' 0) then nth n l' 0 else 0)).
        { induction n; intros l' Hlen.
          - destruct l' as [|x xs]; [inversion Hlen | ]; cbn [firstn nth sum_upper_list]; lia.
          - destruct l' as [|x xs]; [inversion Hlen | ].
            assert (Hxs : (n < length xs)%nat) by (simpl in Hlen; lia).
            specialize (IHn xs Hxs). cbn [firstn nth] in *. cbn [sum_upper_list] in *. rewrite IHn. lia. }
        apply Hgen.
        rewrite Zlength_correct in H4. rewrite <- H4 in H1. lia. }
      rewrite Hstep, Hisupper. simpl.
      rewrite H7. reflexivity.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial. exact H10.
Qed.

Lemma proof_of_p066_digitSum_entail_wit_2_2 : p066_digitSum_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial.
      assert (HiZlen : i < Zlength l) by lia.
      assert (Hznth : Znth i (l ++ 0 :: nil) 0 = Znth i l 0) by (apply app_Znth1; lia).
      rewrite Hznth in *.
      assert (Hnotupper : is_upper (Znth i l 0) = false).
      { unfold is_upper. destruct (Z.leb 65 (Znth i l 0)) eqn:E.
        - apply Z.leb_le in E. lia.
        - reflexivity. }
      assert (Hstep : sum_upper_upto (i + 1) l = sum_upper_upto i l + (if is_upper (Znth i l 0) then Znth i l 0 else 0)).
      { unfold sum_upper_upto, Znth.
        assert (Hznat : Z.to_nat (i + 1) = S (Z.to_nat i)) by (apply Z2Nat.inj_succ; exact H1).
        rewrite Hznat.
        assert (Hgen : forall (n : nat) (l' : list Z), (n < length l')%nat ->
          sum_upper_list (firstn (S n) l') = sum_upper_list (firstn n l') + (if is_upper (nth n l' 0) then nth n l' 0 else 0)).
        { induction n; intros l' Hlen.
          - destruct l' as [|x xs]; [inversion Hlen | ]; cbn [firstn nth sum_upper_list]; lia.
          - destruct l' as [|x xs]; [inversion Hlen | ].
            assert (Hxs : (n < length xs)%nat) by (simpl in Hlen; lia).
            specialize (IHn xs Hxs). cbn [firstn nth] in *. cbn [sum_upper_list] in *. rewrite IHn. lia. }
        apply Hgen.
        rewrite Zlength_correct in H3. rewrite <- H3 in H0. lia. }
      rewrite Hstep, Hnotupper. simpl.
      rewrite H6. lia.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
Qed.

Lemma proof_of_p066_digitSum_entail_wit_2_3 : p066_digitSum_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial.
      assert (HiZlen : i < Zlength l) by lia.
      assert (Hznth : Znth i (l ++ 0 :: nil) 0 = Znth i l 0) by (apply app_Znth1; lia).
      rewrite Hznth in *.
      assert (Hnotupper : is_upper (Znth i l 0) = false).
      { unfold is_upper. destruct (Z.leb 65 (Znth i l 0)) eqn:E1.
        - destruct (Z.leb (Znth i l 0) 90) eqn:E2.
          + apply Z.leb_le in E2. lia.
          + reflexivity.
        - reflexivity. }
      assert (Hstep : sum_upper_upto (i + 1) l = sum_upper_upto i l + (if is_upper (Znth i l 0) then Znth i l 0 else 0)).
      { unfold sum_upper_upto, Znth.
        assert (Hznat : Z.to_nat (i + 1) = S (Z.to_nat i)) by (apply Z2Nat.inj_succ; exact H2).
        rewrite Hznat.
        assert (Hgen : forall (n : nat) (l' : list Z), (n < length l')%nat ->
          sum_upper_list (firstn (S n) l') = sum_upper_list (firstn n l') + (if is_upper (nth n l' 0) then nth n l' 0 else 0)).
        { induction n; intros l' Hlen.
          - destruct l' as [|x xs]; [inversion Hlen | ]; cbn [firstn nth sum_upper_list]; lia.
          - destruct l' as [|x xs]; [inversion Hlen | ].
            assert (Hxs : (n < length xs)%nat) by (simpl in Hlen; lia).
            specialize (IHn xs Hxs). cbn [firstn nth] in *. cbn [sum_upper_list] in *. rewrite IHn. lia. }
        apply Hgen.
        rewrite Zlength_correct in H4. rewrite <- H4 in H1. lia. }
      rewrite Hstep, Hnotupper. simpl.
      rewrite H7. lia.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial. exact H10.
Qed.

Lemma proof_of_p066_digitSum_return_wit_1 : p066_digitSum_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (l ++ 0 :: nil)).
  - split_pures.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial.
      unfold problem_66_spec.
      assert (Hi : i = Zlength l) by lia.
      rewrite Hi in H5. rewrite H5.
      unfold sum_upper_upto.
      rewrite firstn_all2 by (rewrite Zlength_correct; lia).
      reflexivity.
Qed.
