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
From SimpleC.EE.CAV.verify_20260625_00074129501_p128_prod_signs Require Import p128_prod_signs_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p128_prod_signs.
Local Open Scope sac.

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof. pre_process. Qed.

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof. pre_process. Qed.

Lemma proof_of_p128_prod_signs_entail_wit_1 : p128_prod_signs_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial.
      unfold prod_signs_prefix. split; [|split].
      * lia.
      * unfold sum_abs_prefix, sublist. rewrite Z2Nat.inj_0. simpl. reflexivity.
      * unfold prod_sgn_prefix, sublist. rewrite Z2Nat.inj_0. simpl. reflexivity.
Qed.

Lemma proof_of_p128_prod_signs_entail_wit_2 : p128_prod_signs_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures.
    + dump_pre_spatial.
      unfold prod_signs_int_range in H4. destruct H4 as [Hrange1 _].
      specialize (Hrange1 i).
      assert (Hbounds : 0 <= i /\ i < Zlength input_l).
      { split. exact H0. rewrite <- H3. exact H. }
      specialize (Hrange1 Hbounds).
      destruct Hrange1 as [Hlo _]. exact Hlo.
    + dump_pre_spatial.
      unfold prod_signs_int_range in H4. destruct H4 as [Hrange1 _].
      specialize (Hrange1 i).
      assert (Hbounds : 0 <= i /\ i < Zlength input_l).
      { split. exact H0. rewrite <- H3. exact H. }
      specialize (Hrange1 Hbounds).
      destruct Hrange1 as [_ Hhi]. exact Hhi.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
Qed.

Lemma proof_of_p128_prod_signs_safety_wit_7 : p128_prod_signs_safety_wit_7.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    unfold prod_signs_prefix in H6. destruct H6 as [_ [Hsum _]].
    assert (Hstep : sum_abs_prefix (i + 1) input_l = sum_abs_prefix i input_l + Z.abs (Znth i input_l 0)).
    { unfold sum_abs_prefix.
      assert (Hsub : sublist 0 (i + 1) input_l = sublist 0 i input_l ++ (Znth i input_l 0 :: nil)%list).
      { unfold sublist. rewrite Z2Nat.inj_add by lia. unfold Znth.
        assert (Hfn : forall (n : nat) (l : list Z) (d : Z), (n < length l)%nat -> firstn (n + 1%nat) l = firstn n l ++ (nth n l d :: nil)%list).
        { induction n; intros l0 d0 Hlen.
          - simpl. destruct l0; simpl in *; try lia. reflexivity.
          - simpl. destruct l0; simpl in *; try lia. f_equal. apply IHn. lia. }
        assert (Hlen : (Z.to_nat i < length input_l)%nat).
        { assert (Hzi : i < Zlength input_l) by (rewrite <- H4; exact H3).
          rewrite Zlength_correct in Hzi.
          assert (Hge : 0 <= i) by exact H2.
          apply (proj2 (Nat2Z.inj_lt (Z.to_nat i) (length input_l))).
          rewrite Z2Nat.id by exact Hge. exact Hzi. }
        simpl. apply Hfn. exact Hlen. }
      rewrite Hsub. rewrite map_app. simpl.
      rewrite fold_right_app. simpl. rewrite Z.add_0_r.
      assert (Hfr : forall (l0 : list Z) (x : Z), fold_right Z.add x l0 = fold_right Z.add 0 l0 + x).
      { intros l0 x. induction l0; simpl; lia. }
      apply Hfr. }
    unfold prod_signs_int_range in H5. destruct H5 as [_ Hrange2].
    specialize (Hrange2 (i + 1)).
    assert (Hbounds : 0 <= i + 1 /\ i + 1 <= Zlength input_l).
    { split. lia. rewrite <- H4. lia. }
    specialize (Hrange2 Hbounds).
    destruct Hrange2 as [Hlo Hhi].
    assert (Heq : sum + mag = sum_abs_prefix (i + 1) input_l).
    { rewrite Hstep. rewrite Hsum. rewrite <- H0. reflexivity. }
    rewrite Heq. exact Hhi.
  - dump_pre_spatial.
    unfold prod_signs_prefix in H6. destruct H6 as [_ [Hsum _]].
    assert (Hstep : sum_abs_prefix (i + 1) input_l = sum_abs_prefix i input_l + Z.abs (Znth i input_l 0)).
    { unfold sum_abs_prefix.
      assert (Hsub : sublist 0 (i + 1) input_l = sublist 0 i input_l ++ (Znth i input_l 0 :: nil)%list).
      { unfold sublist. rewrite Z2Nat.inj_add by lia. unfold Znth.
        assert (Hfn : forall (n : nat) (l : list Z) (d : Z), (n < length l)%nat -> firstn (n + 1%nat) l = firstn n l ++ (nth n l d :: nil)%list).
        { induction n; intros l0 d0 Hlen.
          - simpl. destruct l0; simpl in *; try lia. reflexivity.
          - simpl. destruct l0; simpl in *; try lia. f_equal. apply IHn. lia. }
        assert (Hlen : (Z.to_nat i < length input_l)%nat).
        { assert (Hzi : i < Zlength input_l) by (rewrite <- H4; exact H3).
          rewrite Zlength_correct in Hzi.
          assert (Hge : 0 <= i) by exact H2.
          apply (proj2 (Nat2Z.inj_lt (Z.to_nat i) (length input_l))).
          rewrite Z2Nat.id by exact Hge. exact Hzi. }
        simpl. apply Hfn. exact Hlen. }
      rewrite Hsub. rewrite map_app. simpl.
      rewrite fold_right_app. simpl. rewrite Z.add_0_r.
      assert (Hfr : forall (l0 : list Z) (x : Z), fold_right Z.add x l0 = fold_right Z.add 0 l0 + x).
      { intros l0 x. induction l0; simpl; lia. }
      apply Hfr. }
    unfold prod_signs_int_range in H5. destruct H5 as [_ Hrange2].
    specialize (Hrange2 (i + 1)).
    assert (Hbounds : 0 <= i + 1 /\ i + 1 <= Zlength input_l).
    { split. lia. rewrite <- H4. lia. }
    specialize (Hrange2 Hbounds).
    destruct Hrange2 as [Hlo Hhi].
    assert (Heq : sum + mag = sum_abs_prefix (i + 1) input_l).
    { rewrite Hstep. rewrite Hsum. rewrite <- H0. reflexivity. }
    rewrite Heq. lia.
Qed.

Lemma proof_of_p128_prod_signs_safety_wit_13 : p128_prod_signs_safety_wit_13.
Proof.
  pre_process.
  dump_pre_spatial.
  unfold prod_signs_prefix in H8. destruct H8 as [_ [_ Hprods]].
  assert (Hbound : -1 <= prods <= 1).
  { rewrite Hprods.
    assert (Hsgn_bound : forall (l : list Z), -1 <= fold_right Z.mul 1 (map Z.sgn l) <= 1).
    { induction l; simpl.
      - lia.
      - assert (Z.sgn a = -1 \/ Z.sgn a = 0 \/ Z.sgn a = 1) as Hsgn by (destruct a; simpl; auto).
        destruct Hsgn as [Hs | [Hs | Hs]]; rewrite Hs; simpl; destruct (fold_right Z.mul 1 (map Z.sgn l)); lia. }
    unfold prod_sgn_prefix. apply Hsgn_bound. }
  lia.
Qed.

Lemma proof_of_p128_prod_signs_safety_wit_17 : p128_prod_signs_safety_wit_17.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (Hi : i = arr_size_pre) by lia.
    unfold prod_signs_prefix in H5. destruct H5 as [_ [Hsum Hprods]].
    rewrite Hi in Hsum, Hprods. rewrite H3 in Hsum, Hprods.
    assert (Hsub : sublist 0 (Zlength input_l) input_l = input_l).
    { unfold sublist. rewrite Zlength_correct. rewrite Nat2Z.id. simpl. apply firstn_all. }
    assert (Hsumb : 0 <= sum <= 2147483647).
    { rewrite Hsum.
      unfold prod_signs_int_range in H4. destruct H4 as [_ Hrange2].
      specialize (Hrange2 (Zlength input_l)).
      assert (0 <= Zlength input_l) by apply Zlength_nonneg.
      assert (Zlength input_l <= Zlength input_l) by lia.
      specialize (Hrange2 (conj H4 H5)).
      exact Hrange2. }
    assert (Hpb : -1 <= prods <= 1).
    { rewrite Hprods. unfold prod_sgn_prefix. rewrite Hsub.
      assert (Hsgn_bound : forall (l : list Z), -1 <= fold_right Z.mul 1 (map Z.sgn l) <= 1).
      { induction l; simpl.
        - lia.
        - assert (Z.sgn a = -1 \/ Z.sgn a = 0 \/ Z.sgn a = 1) as Hsgn by (destruct a; simpl; auto).
          destruct Hsgn as [Hs | [Hs | Hs]]; rewrite Hs; simpl; destruct (fold_right Z.mul 1 (map Z.sgn l)); lia. }
      apply Hsgn_bound. }
    destruct Hpb as [Hplo Hphi]. nia.
  - dump_pre_spatial.
    assert (Hi : i = arr_size_pre) by lia.
    unfold prod_signs_prefix in H5. destruct H5 as [_ [Hsum Hprods]].
    rewrite Hi in Hsum, Hprods. rewrite H3 in Hsum, Hprods.
    assert (Hsub : sublist 0 (Zlength input_l) input_l = input_l).
    { unfold sublist. rewrite Zlength_correct. rewrite Nat2Z.id. simpl. apply firstn_all. }
    assert (Hsumb : 0 <= sum <= 2147483647).
    { rewrite Hsum.
      unfold prod_signs_int_range in H4. destruct H4 as [_ Hrange2].
      specialize (Hrange2 (Zlength input_l)).
      assert (0 <= Zlength input_l) by apply Zlength_nonneg.
      assert (Zlength input_l <= Zlength input_l) by lia.
      specialize (Hrange2 (conj H4 H5)).
      exact Hrange2. }
    assert (Hpb : -1 <= prods <= 1).
    { rewrite Hprods. unfold prod_sgn_prefix. rewrite Hsub.
      assert (Hsgn_bound : forall (l : list Z), -1 <= fold_right Z.mul 1 (map Z.sgn l) <= 1).
      { induction l; simpl.
        - lia.
        - assert (Z.sgn a = -1 \/ Z.sgn a = 0 \/ Z.sgn a = 1) as Hsgn by (destruct a; simpl; auto).
          destruct Hsgn as [Hs | [Hs | Hs]]; rewrite Hs; simpl; destruct (fold_right Z.mul 1 (map Z.sgn l)); lia. }
      apply Hsgn_bound. }
    destruct Hpb as [Hplo Hphi]. nia.
Qed.

Lemma proof_of_p128_prod_signs_entail_wit_4_1 : p128_prod_signs_entail_wit_4_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial.
      unfold prod_signs_prefix in H8. destruct H8 as [_ [Hsum Hprods]].
      unfold prod_signs_prefix. split; [|split].
      * lia.
      * rewrite Hsum. unfold sum_abs_prefix.
        assert (Hsub : sublist 0 (i + 1) input_l = sublist 0 i input_l ++ (Znth i input_l 0 :: nil)%list).
        { unfold sublist. rewrite Z2Nat.inj_add by lia. unfold Znth.
          assert (Hfn : forall (n : nat) (l : list Z) (d : Z), (n < length l)%nat -> firstn (n + 1%nat) l = firstn n l ++ (nth n l d :: nil)%list).
          { induction n; intros l0 d0 Hlen.
            - simpl. destruct l0; simpl in *; try lia. reflexivity.
            - simpl. destruct l0; simpl in *; try lia. f_equal. apply IHn. lia. }
          assert (Hlen : (Z.to_nat i < length input_l)%nat).
          { assert (Hzi : i < Zlength input_l) by (rewrite <- H6; exact H5).
            rewrite Zlength_correct in Hzi.
            assert (Hge : 0 <= i) by exact H4.
            apply (proj2 (Nat2Z.inj_lt (Z.to_nat i) (length input_l))).
            rewrite Z2Nat.id by exact Hge. exact Hzi. }
          simpl. apply Hfn. exact Hlen. }
        rewrite Hsub. rewrite map_app. simpl.
        rewrite fold_right_app. simpl. rewrite Z.add_0_r.
        assert (Hfr : forall (l0 : list Z) (x : Z), fold_right Z.add x l0 = fold_right Z.add 0 l0 + x).
        { intros l0 x. induction l0; simpl; lia. }
        rewrite (Hfr _ (Z.abs (Znth i input_l 0))). rewrite <- H2.
        reflexivity.
      * rewrite Hprods. unfold prod_sgn_prefix.
        assert (Hsub : sublist 0 (i + 1) input_l = sublist 0 i input_l ++ (Znth i input_l 0 :: nil)%list).
        { unfold sublist. rewrite Z2Nat.inj_add by lia. unfold Znth.
          assert (Hfn : forall (n : nat) (l : list Z) (d : Z), (n < length l)%nat -> firstn (n + 1%nat) l = firstn n l ++ (nth n l d :: nil)%list).
          { induction n; intros l0 d0 Hlen.
            - simpl. destruct l0; simpl in *; try lia. reflexivity.
            - simpl. destruct l0; simpl in *; try lia. f_equal. apply IHn. lia. }
          assert (Hlen : (Z.to_nat i < length input_l)%nat).
          { assert (Hzi : i < Zlength input_l) by (rewrite <- H6; exact H5).
            rewrite Zlength_correct in Hzi.
            assert (Hge : 0 <= i) by exact H4.
            apply (proj2 (Nat2Z.inj_lt (Z.to_nat i) (length input_l))).
            rewrite Z2Nat.id by exact Hge. exact Hzi. }
          simpl. apply Hfn. exact Hlen. }
        rewrite Hsub. rewrite map_app. simpl.
        rewrite fold_right_app. simpl. rewrite Z.mul_1_r.
        assert (Hfr : forall (l0 : list Z) (x : Z), fold_right Z.mul x l0 = fold_right Z.mul 1 l0 * x).
        { intros l0 x. induction l0. - cbn [fold_right]. rewrite Z.mul_1_l. reflexivity. - cbn [fold_right]. rewrite IHl0. ring. }
        rewrite (Hfr _ (Z.sgn (Znth i input_l 0))).
        assert (Hsgn : Z.sgn (Znth i input_l 0) = -1).
        { rewrite <- H3. destruct current; simpl in *; lia. }
        rewrite Hsgn. lia.
Qed.

Lemma proof_of_p128_prod_signs_entail_wit_4_2 : p128_prod_signs_entail_wit_4_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial.
      unfold prod_signs_prefix in H8. destruct H8 as [_ [Hsum Hprods]].
      unfold prod_signs_prefix. split; [|split].
      * lia.
      * rewrite Hsum. unfold sum_abs_prefix.
        assert (Hsub : sublist 0 (i + 1) input_l = sublist 0 i input_l ++ (Znth i input_l 0 :: nil)%list).
        { unfold sublist. rewrite Z2Nat.inj_add by lia. unfold Znth.
          assert (Hfn : forall (n : nat) (l : list Z) (d : Z), (n < length l)%nat -> firstn (n + 1%nat) l = firstn n l ++ (nth n l d :: nil)%list).
          { induction n; intros l0 d0 Hlen.
            - simpl. destruct l0; simpl in *; try lia. reflexivity.
            - simpl. destruct l0; simpl in *; try lia. f_equal. apply IHn. lia. }
          assert (Hlen : (Z.to_nat i < length input_l)%nat).
          { assert (Hzi : i < Zlength input_l) by (rewrite <- H6; exact H5).
            rewrite Zlength_correct in Hzi.
            assert (Hge : 0 <= i) by exact H4.
            apply (proj2 (Nat2Z.inj_lt (Z.to_nat i) (length input_l))).
            rewrite Z2Nat.id by exact Hge. exact Hzi. }
          simpl. apply Hfn. exact Hlen. }
        rewrite Hsub. rewrite map_app. simpl.
        rewrite fold_right_app. simpl. rewrite Z.add_0_r.
        assert (Hfr : forall (l0 : list Z) (x : Z), fold_right Z.add x l0 = fold_right Z.add 0 l0 + x).
        { intros l0 x. induction l0; simpl; lia. }
        rewrite (Hfr _ (Z.abs (Znth i input_l 0))). rewrite <- H2. reflexivity.
      * rewrite Hprods. unfold prod_sgn_prefix.
        assert (Hsub : sublist 0 (i + 1) input_l = sublist 0 i input_l ++ (Znth i input_l 0 :: nil)%list).
        { unfold sublist. rewrite Z2Nat.inj_add by lia. unfold Znth.
          assert (Hfn : forall (n : nat) (l : list Z) (d : Z), (n < length l)%nat -> firstn (n + 1%nat) l = firstn n l ++ (nth n l d :: nil)%list).
          { induction n; intros l0 d0 Hlen.
            - simpl. destruct l0; simpl in *; try lia. reflexivity.
            - simpl. destruct l0; simpl in *; try lia. f_equal. apply IHn. lia. }
          assert (Hlen : (Z.to_nat i < length input_l)%nat).
          { assert (Hzi : i < Zlength input_l) by (rewrite <- H6; exact H5).
            rewrite Zlength_correct in Hzi.
            assert (Hge : 0 <= i) by exact H4.
            apply (proj2 (Nat2Z.inj_lt (Z.to_nat i) (length input_l))).
            rewrite Z2Nat.id by exact Hge. exact Hzi. }
          simpl. apply Hfn. exact Hlen. }
        rewrite Hsub. rewrite map_app. simpl.
        rewrite fold_right_app. simpl. rewrite Z.mul_1_r.
        assert (Hfr : forall (l0 : list Z) (x : Z), fold_right Z.mul x l0 = fold_right Z.mul 1 l0 * x).
        { intros l0 x. induction l0. - cbn [fold_right]. rewrite Z.mul_1_l. reflexivity. - cbn [fold_right]. rewrite IHl0. ring. }
        rewrite (Hfr _ (Z.sgn (Znth i input_l 0))).
        assert (Hsgn : Z.sgn (Znth i input_l 0) = 1).
        { rewrite <- H3. destruct current; simpl in *; lia. }
        rewrite Hsgn. lia.
Qed.

Lemma proof_of_p128_prod_signs_entail_wit_4_3 : p128_prod_signs_entail_wit_4_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial.
      unfold prod_signs_prefix in H8. destruct H8 as [_ [Hsum Hprods]].
      unfold prod_signs_prefix. split; [|split].
      * lia.
      * rewrite Hsum. unfold sum_abs_prefix.
        assert (Hsub : sublist 0 (i + 1) input_l = sublist 0 i input_l ++ (Znth i input_l 0 :: nil)%list).
        { unfold sublist. rewrite Z2Nat.inj_add by lia. unfold Znth.
          assert (Hfn : forall (n : nat) (l : list Z) (d : Z), (n < length l)%nat -> firstn (n + 1%nat) l = firstn n l ++ (nth n l d :: nil)%list).
          { induction n; intros l0 d0 Hlen.
            - simpl. destruct l0; simpl in *; try lia. reflexivity.
            - simpl. destruct l0; simpl in *; try lia. f_equal. apply IHn. lia. }
          assert (Hlen : (Z.to_nat i < length input_l)%nat).
          { assert (Hzi : i < Zlength input_l) by (rewrite <- H6; exact H5).
            rewrite Zlength_correct in Hzi.
            assert (Hge : 0 <= i) by exact H4.
            apply (proj2 (Nat2Z.inj_lt (Z.to_nat i) (length input_l))).
            rewrite Z2Nat.id by exact Hge. exact Hzi. }
          simpl. apply Hfn. exact Hlen. }
        rewrite Hsub. rewrite map_app. simpl.
        rewrite fold_right_app. simpl. rewrite Z.add_0_r.
        assert (Hfr : forall (l0 : list Z) (x : Z), fold_right Z.add x l0 = fold_right Z.add 0 l0 + x).
        { intros l0 x. induction l0; simpl; lia. }
        rewrite (Hfr _ (Z.abs (Znth i input_l 0))). rewrite <- H2. reflexivity.
      * unfold prod_sgn_prefix.
        assert (Hsub : sublist 0 (i + 1) input_l = sublist 0 i input_l ++ (Znth i input_l 0 :: nil)%list).
        { unfold sublist. rewrite Z2Nat.inj_add by lia. unfold Znth.
          assert (Hfn : forall (n : nat) (l : list Z) (d : Z), (n < length l)%nat -> firstn (n + 1%nat) l = firstn n l ++ (nth n l d :: nil)%list).
          { induction n; intros l0 d0 Hlen.
            - simpl. destruct l0; simpl in *; try lia. reflexivity.
            - simpl. destruct l0; simpl in *; try lia. f_equal. apply IHn. lia. }
          assert (Hlen : (Z.to_nat i < length input_l)%nat).
          { assert (Hzi : i < Zlength input_l) by (rewrite <- H6; exact H5).
            rewrite Zlength_correct in Hzi.
            assert (Hge : 0 <= i) by exact H4.
            apply (proj2 (Nat2Z.inj_lt (Z.to_nat i) (length input_l))).
            rewrite Z2Nat.id by exact Hge. exact Hzi. }
          simpl. apply Hfn. exact Hlen. }
        rewrite Hsub. rewrite map_app. simpl.
        rewrite fold_right_app. simpl. rewrite Z.mul_1_r.
        assert (Hfr : forall (l0 : list Z) (x : Z), fold_right Z.mul x l0 = fold_right Z.mul 1 l0 * x).
        { intros l0 x. induction l0. - cbn [fold_right]. rewrite Z.mul_1_l. reflexivity. - cbn [fold_right]. rewrite IHl0. ring. }
        rewrite (Hfr _ (Z.sgn (Znth i input_l 0))).
        assert (Hsgn : Z.sgn (Znth i input_l 0) = 0).
        { rewrite <- H3. rewrite H0. reflexivity. }
        rewrite Hsgn. ring.
Qed.

Lemma proof_of_p128_prod_signs_return_wit_1 : p128_prod_signs_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - dump_pre_spatial.
    assert (Hi : i = arr_size_pre) by lia.
    assert (Hne : input_l <> nil).
    { intro Hnil. rewrite Hnil in H3. rewrite Zlength_nil in H3. lia. }
    unfold prod_signs_prefix in H5. destruct H5 as [_ [Hsum Hprods]].
    rewrite Hi in Hsum, Hprods. rewrite H3 in Hsum, Hprods.
    assert (Hsub : sublist 0 (Zlength input_l) input_l = input_l).
    { unfold sublist. rewrite Zlength_correct. rewrite Nat2Z.id. simpl. apply firstn_all. }
    unfold sum_abs_prefix in Hsum. unfold prod_sgn_prefix in Hprods.
    rewrite Hsub in Hsum, Hprods.
    unfold problem_128_spec.
    destruct input_l as [|h t] eqn:Hl.
    + exfalso. apply Hne. reflexivity.
    + simpl. simpl in Hsum, Hprods. rewrite Hsum, Hprods. reflexivity.
Qed.

Lemma proof_of_p128_prod_signs_return_wit_2 : p128_prod_signs_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - dump_pre_spatial.
    assert (Hnil : input_l = nil).
    { rewrite H2 in H. apply Zlength_nil_inv in H. exact H. }
    rewrite Hnil. unfold problem_128_spec. simpl. reflexivity.
Qed.
