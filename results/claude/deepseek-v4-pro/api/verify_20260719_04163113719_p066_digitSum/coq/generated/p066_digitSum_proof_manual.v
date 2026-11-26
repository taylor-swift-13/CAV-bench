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
From SimpleC.EE.CAV.verify_20260719_04163113719_p066_digitSum Require Import p066_digitSum_goal.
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
    assert (Znth i (app l (cons 0 nil)) 0 = Znth i l 0) as Hznth.
    { unfold Znth.
      assert (Z.to_nat i < length l)%nat as Hlen'.
      { rewrite Zlength_correct in H4.
        rewrite <- H4 in H1.
        apply Z2Nat.inj_lt in H1; [| lia..].
        lia. }
      revert Hlen'.
      generalize (Z.to_nat i).
      clear.
      intros n Hlen.
      revert n Hlen.
      induction l as [|x xs IH]; simpl; intros n Hlen; try lia.
      destruct n; simpl; auto.
      apply IH; lia. }
    rewrite Hznth.
    rewrite H7.
    red in H5.
    assert (0 <= i) by lia.
    assert (i < Zlength l) by lia.
    specialize (H5 i H10 H11).
    lia.
  - dump_pre_spatial.
    assert (Znth i (app l (cons 0 nil)) 0 = Znth i l 0) as Hznth.
    { unfold Znth.
      assert (Z.to_nat i < length l)%nat as Hlen'.
      { rewrite Zlength_correct in H4.
        rewrite <- H4 in H1.
        apply Z2Nat.inj_lt in H1; [| lia..].
        lia. }
      revert Hlen'.
      generalize (Z.to_nat i).
      clear.
      intros n Hlen.
      revert n Hlen.
      induction l as [|x xs IH]; simpl; intros n Hlen; try lia.
      destruct n; simpl; auto.
      apply IH; lia. }
    rewrite Hznth.
    rewrite H7.
    red in H5.
    assert (0 <= i) by lia.
    assert (i < Zlength l) by lia.
    specialize (H5 i H10 H11).
    lia.
Qed.

Lemma proof_of_p066_digitSum_entail_wit_1 : p066_digitSum_entail_wit_1.
Proof.
  pre_process.
  rewrite H in *.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel ((( &( "n" ) ) # Int |-> len)).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold sum_upper_upto.
      simpl. reflexivity.
    + dump_pre_spatial.
      change (-2147483648 <= 0) with (INT_MIN <= 0).
      lia.
    + dump_pre_spatial.
      change (0 <= 2147483647) with (0 <= INT_MAX).
      lia.
Qed.

Lemma proof_of_p066_digitSum_entail_wit_2_1 : p066_digitSum_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + (* sum + Znth i (app l [0]) 0 = sum_upper_upto (i+1) l *)
      dump_pre_spatial.
      pose proof H1 as H1_orig.
      assert (Znth i (app l (cons 0 nil)) 0 = Znth i l 0) as Hznth.
      { unfold Znth.
        assert (Z.to_nat i < length l)%nat as Hlen'.
        { rewrite Zlength_correct in H4.
          rewrite <- H4 in H1_orig.
          apply Z2Nat.inj_lt in H1_orig; [| lia..].
          lia. }
        revert Hlen'.
        generalize (Z.to_nat i).
        clear.
        intros n Hlen.
        revert n Hlen.
        induction l as [|x xs IH]; simpl; intros n Hlen; try lia.
        destruct n; simpl; auto.
        apply IH; lia. }
      rewrite Hznth in H.
      rewrite H7.
      unfold sum_upper_upto.
      assert (Z.to_nat (i + 1) = S (Z.to_nat i))%nat as Hnat.
      { rewrite Z2Nat.inj_add; [| lia..]. simpl. lia. }
      rewrite Hnat.
      assert (Z.to_nat i < length l)%nat as Hlen'.
      { rewrite Zlength_correct in H4.
        rewrite <- H4 in H1_orig.
        apply Z2Nat.inj_lt in H1_orig; [| lia..].
        lia. }
      assert (exists l1 l2, l = l1 ++ (Znth i l (0%Z)) :: l2 /\ length l1 = Z.to_nat i)%nat as Hsplit.
      { eapply nth_split. exact Hlen'. }
      destruct Hsplit as [l1 [l2 [Hl Hlen1]]].
      rewrite Hl.
      rewrite (firstn_app (S (Z.to_nat i)) l1 ((Znth i l (0%Z)) :: l2)).
      rewrite Hlen1.
      assert (S (Z.to_nat i) - Z.to_nat i = 1)%nat as Hminus.
      { lia. }
      rewrite Hminus.
      simpl.
      rewrite (firstn_all2 (S (Z.to_nat i)) l1); [| rewrite Hlen1; lia].
      unfold sum_upper_list.
      rewrite (firstn_app (Z.to_nat i) l1 ((Znth i l (0%Z)) :: l2)).
      rewrite Hlen1.
      assert (Z.to_nat i - Z.to_nat i = 0)%nat as Hminus0.
      { lia. }
      rewrite Hminus0.
      simpl.
      rewrite (firstn_all2 (Z.to_nat i) l1); [| rewrite Hlen1; lia].
      simpl.
      assert (is_upper (Znth i l 0) = true) as Hisup.
      { unfold is_upper.
        apply andb_true_iff.
        split; apply Z.leb_le; lia. }
      rewrite Hisup.
      lia.
    + dump_pre_spatial.
      assert (Znth i (app l (cons 0 nil)) 0 = Znth i l 0) as Hznth.
      { unfold Znth.
        assert (Z.to_nat i < length l)%nat as Hlen'.
        { rewrite Zlength_correct in H4.
          rewrite <- H4 in H1.
          apply Z2Nat.inj_lt in H1; [| lia..].
          lia. }
        revert Hlen'.
        generalize (Z.to_nat i).
        clear.
        intros n Hlen.
        revert n Hlen.
        induction l as [|x xs IH]; simpl; intros n Hlen; try lia.
        destruct n; simpl; auto.
        apply IH; lia. }
      rewrite Hznth.
      rewrite H7.
      red in H5.
      assert (0 <= i) by lia.
      assert (i < Zlength l) by lia.
      specialize (H5 i H10 H11).
      lia.
    + dump_pre_spatial.
      assert (Znth i (app l (cons 0 nil)) 0 = Znth i l 0) as Hznth.
      { unfold Znth.
        assert (Z.to_nat i < length l)%nat as Hlen'.
        { rewrite Zlength_correct in H4.
          rewrite <- H4 in H1.
          apply Z2Nat.inj_lt in H1; [| lia..].
          lia. }
        revert Hlen'.
        generalize (Z.to_nat i).
        clear.
        intros n Hlen.
        revert n Hlen.
        induction l as [|x xs IH]; simpl; intros n Hlen; try lia.
        destruct n; simpl; auto.
        apply IH; lia. }
      rewrite Hznth.
      rewrite H7.
      red in H5.
      assert (0 <= i) by lia.
      assert (i < Zlength l) by lia.
      specialize (H5 i H10 H11).
      lia.
Qed.

Lemma proof_of_p066_digitSum_entail_wit_2_2 : p066_digitSum_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + (* sum = sum_upper_upto (i+1) l *)
      dump_pre_spatial.
      rewrite H6.
      unfold sum_upper_upto.
      assert (Z.to_nat (i + 1) = S (Z.to_nat i))%nat as Hnat.
      { rewrite Z2Nat.inj_add; [| lia..]. simpl. lia. }
      rewrite Hnat.
      assert (Z.to_nat i < length l)%nat as Hlen'.
      { rewrite <- H3 in H0.
        apply Z2Nat.inj_lt in H0; [| lia..].
        rewrite Nat2Z.id in H0.
        exact H0. }
      assert (exists l1 l2, l = l1 ++ (Znth i l (0%Z)) :: l2 /\ length l1 = Z.to_nat i)%nat as Hsplit.
      { eapply nth_split. exact Hlen'. }
      destruct Hsplit as [l1 [l2 [Hl Hlen1]]].
      rewrite Hl.
      rewrite (firstn_app (S (Z.to_nat i)) l1 ((Znth i l (0%Z)) :: l2)).
      rewrite Hlen1.
      assert (S (Z.to_nat i) - Z.to_nat i = 1)%nat as Hminus.
      { lia. }
      rewrite Hminus.
      simpl.
      rewrite (firstn_all2 (S (Z.to_nat i)) l1); [| rewrite Hlen1; lia].
      unfold sum_upper_list.
      rewrite (firstn_app (Z.to_nat i) l1 ((Znth i l (0%Z)) :: l2)).
      rewrite Hlen1.
      assert (Z.to_nat i - Z.to_nat i = 0)%nat as Hminus0.
      { lia. }
      rewrite Hminus0.
      simpl.
      rewrite (firstn_all2 (Z.to_nat i) l1); [| rewrite Hlen1; lia].
      simpl.
      assert (is_upper (Znth i l 0) = false) as Hisup.
      { unfold is_upper.
        apply andb_false_iff.
        left.
        apply Z.leb_nle.
        lia. }
      rewrite Hisup.
      lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p066_digitSum_entail_wit_2_3 : p066_digitSum_entail_wit_2_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + (* sum = sum_upper_upto (i+1) l *)
      dump_pre_spatial.
      rewrite H7.
      unfold sum_upper_upto.
      assert (Z.to_nat (i + 1) = S (Z.to_nat i))%nat as Hnat.
      { rewrite Z2Nat.inj_add; [| lia..]. simpl. lia. }
      rewrite Hnat.
      assert (Z.to_nat i < length l)%nat as Hlen'.
      { rewrite Zlength_correct in H4.
        rewrite <- H4 in H1.
        apply Z2Nat.inj_lt in H1; [| lia..].
        lia. }
      assert (exists l1 l2, l = l1 ++ (Znth i l (0%Z)) :: l2 /\ length l1 = Z.to_nat i)%nat as Hsplit.
      { eapply nth_split. exact Hlen'. }
      destruct Hsplit as [l1 [l2 [Hl Hlen1]]].
      rewrite Hl.
      rewrite (firstn_app (S (Z.to_nat i)) l1 ((Znth i l (0%Z)) :: l2)).
      rewrite Hlen1.
      assert (S (Z.to_nat i) - Z.to_nat i = 1)%nat as Hminus.
      { lia. }
      rewrite Hminus.
      simpl.
      rewrite (firstn_all2 (S (Z.to_nat i)) l1); [| rewrite Hlen1; lia].
      unfold sum_upper_list.
      rewrite (firstn_app (Z.to_nat i) l1 ((Znth i l (0%Z)) :: l2)).
      rewrite Hlen1.
      assert (Z.to_nat i - Z.to_nat i = 0)%nat as Hminus0.
      { lia. }
      rewrite Hminus0.
      simpl.
      rewrite (firstn_all2 (Z.to_nat i) l1); [| rewrite Hlen1; lia].
      simpl.
      assert (is_upper (Znth i l 0) = false) as Hisup.
      { unfold is_upper.
        apply andb_false_iff.
        right.
        apply Z.leb_nle.
        lia. }
      rewrite Hisup.
      lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p066_digitSum_return_wit_1 : p066_digitSum_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. assumption.
    + (* problem_66_spec l sum *)
      dump_pre_spatial.
      unfold problem_66_spec.
      assert (i = len) by lia.
      subst i.
      rewrite H5.
      unfold sum_upper_upto.
      rewrite Zlength_correct in H2.
      apply Z2Nat.inj in H2; [| lia..].
      rewrite H2.
      rewrite firstn_all.
      reflexivity.
Qed.