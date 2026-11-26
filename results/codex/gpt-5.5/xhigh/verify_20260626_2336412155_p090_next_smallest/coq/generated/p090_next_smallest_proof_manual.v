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
From SimpleC.EE.CAV.verify_20260626_2336412155_p090_next_smallest Require Import p090_next_smallest_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p090_next_smallest.
Local Open Scope sac.

Lemma proof_of_p090_next_smallest_entail_wit_2 : p090_next_smallest_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - sep_apply_l_atomic (IntArray.full_to_seg lst_pre lst_size_pre input_l).
    rewrite IntArray.undef_seg_empty.
    cancel (IntArray.seg lst_pre 0 lst_size_pre input_l).
    cancel.
  - split_pures; dump_pre_spatial; try lia; auto.
Qed.

Lemma proof_of_p090_next_smallest_entail_wit_3 : p090_next_smallest_entail_wit_3.
Proof.
  pre_process.
  Exists sorted_l_2.
  assert (Hsame : sorted_l_2 = sorted_full_l).
  {
    rewrite <- H1.
    apply sublist_self.
    exact H0.
  }
  subst sorted_full_l.
  rename sorted_l_2 into sorted_full_l.
  assert (Hbridge : next_smallest_sorted_bridge input_l sorted_full_l lst_size_pre).
  {
    unfold next_smallest_sorted_bridge.
    split.
    - intros i [Hi_lo Hi_hi] Hprefix Hdiff.
      unfold problem_90_spec.
      right.
      unfold sorted_int_list_by in H2; simpl in H2.
      set (s1 := Znth 0 sorted_full_l 0).
      set (z := Znth i sorted_full_l 0).
      assert (Hlen_nat : Zlength sorted_full_l = Z.of_nat (length sorted_full_l)).
      { apply Zlength_correct. }
      assert (Hi_nat : (Z.to_nat i < length sorted_full_l)%nat).
      {
        apply Nat2Z.inj_lt.
        rewrite Z2Nat.id by lia.
        rewrite <- Hlen_nat.
        lia.
      }
      assert (Hi_pos_nat : (0 < Z.to_nat i)%nat).
      {
        apply Nat2Z.inj_lt.
        rewrite Z2Nat.id by lia.
        lia.
      }
      assert (Hadj_from_sorted : forall l,
        Sorted.Sorted Z.le l ->
        forall k,
        (S k < length l)%nat ->
        nth k l 0 <= nth (S k) l 0).
      {
        intros l Hsrt.
        induction Hsrt as [|a l' Hs IH Hhd]; intros k Hk; simpl in Hk.
        - exfalso; lia.
        - destruct k as [|k].
          + destruct l' as [|b t]; simpl in Hk; try lia.
            exact (Sorted.HdRel_inv Hhd).
          + simpl.
            apply IH.
            lia.
      }
      assert (Hadj : forall k,
        (S k < length sorted_full_l)%nat ->
        nth k sorted_full_l 0 <= nth (S k) sorted_full_l 0).
      { apply Hadj_from_sorted; exact H2. }
      assert (Hnth_le : forall j k,
        (j <= k)%nat ->
        (k < length sorted_full_l)%nat ->
        nth j sorted_full_l 0 <= nth k sorted_full_l 0).
      {
        intros j k Hjk Hk.
        revert j Hjk Hk.
        induction k as [|k IH]; intros j Hjk Hk.
        - assert (j = 0)%nat by lia.
          subst; lia.
        - destruct (Nat.eq_dec j (S k)) as [-> | Hneq].
          + lia.
          + assert (j <= k)%nat by lia.
            transitivity (nth k sorted_full_l 0).
            * apply IH; lia.
            * apply Hadj; lia.
      }
      assert (Hprefix_nat : forall j,
        (j < Z.to_nat i)%nat ->
        nth j sorted_full_l 0 = nth 0 sorted_full_l 0).
      {
        induction j as [|j IH]; intros Hj.
        - reflexivity.
        - assert (Hjprev : (j < Z.to_nat i)%nat) by lia.
          specialize (IH Hjprev).
          rewrite <- IH.
          assert (Hrange : 1 <= Z.of_nat (S j) < i).
          {
            split.
            - lia.
            - apply Nat2Z.inj_lt in Hj.
              rewrite Z2Nat.id in Hj by lia.
              exact Hj.
          }
          specialize (Hprefix (Z.of_nat (S j)) Hrange).
          unfold Znth in Hprefix.
          rewrite Nat2Z.id in Hprefix.
          replace (Z.of_nat (S j) - 1) with (Z.of_nat j) in Hprefix by lia.
          rewrite Nat2Z.id in Hprefix.
          exact Hprefix.
      }
      assert (Hz_in_sorted : In z sorted_full_l).
      {
        subst z; unfold Znth.
        apply nth_In.
        exact Hi_nat.
      }
      assert (Hs1_in_sorted : In s1 sorted_full_l).
      {
        subst s1; unfold Znth.
        apply nth_In.
        destruct sorted_full_l; simpl in *; try lia.
      }
      assert (Hs1_lt_z : s1 < z).
      {
        subst s1 z; unfold Znth.
        assert (Hprev_bound : (Z.to_nat (i - 1) < Z.to_nat i)%nat).
        {
          apply Nat2Z.inj_lt.
          rewrite !Z2Nat.id by lia.
          lia.
        }
        assert (Hprev_eq : nth (Z.to_nat (i - 1)) sorted_full_l 0 = nth 0 sorted_full_l 0).
        { apply Hprefix_nat; exact Hprev_bound. }
        assert (Hprev_le : nth (Z.to_nat (i - 1)) sorted_full_l 0 <= nth (Z.to_nat i) sorted_full_l 0).
        {
          apply Hnth_le; [lia | exact Hi_nat].
        }
        change (Z.to_nat 0) with O.
        rewrite <- Hprev_eq.
        unfold Znth in Hdiff.
        destruct (Z.eq_dec (nth (Z.to_nat i) sorted_full_l 0)
                            (nth (Z.to_nat (i - 1)) sorted_full_l 0)); try contradiction.
        lia.
      }
      exists s1.
      repeat split.
      + eapply Permutation_in; [apply Permutation_sym; exact H3 | exact Hs1_in_sorted].
      + intros x Hx.
        assert (Hx_sorted : In x sorted_full_l).
        { eapply Permutation_in; [exact H3 | exact Hx]. }
        destruct (In_nth sorted_full_l x 0 Hx_sorted) as [j [Hj_len Hj_eq]].
        subst s1.
        rewrite <- Hj_eq.
        unfold Znth.
        apply Hnth_le; lia.
      + eapply Permutation_in; [apply Permutation_sym; exact H3 | exact Hz_in_sorted].
      + exact Hs1_lt_z.
      + intros y Hy Hs1_y.
        assert (Hy_sorted : In y sorted_full_l).
        { eapply Permutation_in; [exact H3 | exact Hy]. }
        destruct (In_nth sorted_full_l y 0 Hy_sorted) as [j [Hj_len Hj_eq]].
        subst z.
        unfold Znth.
        rewrite <- Hj_eq.
        destruct (Nat.lt_ge_cases j (Z.to_nat i)) as [Hj_lt | Hj_ge].
        * subst s1.
          unfold Znth in Hs1_y.
          change (Z.to_nat 0) with O in Hs1_y.
          rewrite <- Hj_eq in Hs1_y.
          rewrite (Hprefix_nat j Hj_lt) in Hs1_y.
          lia.
        * apply Hnth_le; lia.
    - intros Hprefix.
      unfold problem_90_spec.
      left.
      split; [reflexivity | simpl].
      intros [x [y [Hx [Hy Hneq]]]].
      unfold not in Hneq.
      assert (Hlen_nat : Zlength sorted_full_l = Z.of_nat (length sorted_full_l)).
      { apply Zlength_correct. }
      assert (Hx_sorted : In x sorted_full_l).
      { eapply Permutation_in; [exact H3 | exact Hx]. }
      assert (Hy_sorted : In y sorted_full_l).
      { eapply Permutation_in; [exact H3 | exact Hy]. }
      destruct (In_nth sorted_full_l x 0 Hx_sorted) as [jx [Hjx_len Hjx_eq]].
      destruct (In_nth sorted_full_l y 0 Hy_sorted) as [jy [Hjy_len Hjy_eq]].
      assert (Hprefix_nat : forall j,
        (j < length sorted_full_l)%nat ->
        nth j sorted_full_l 0 = nth 0 sorted_full_l 0).
      {
        induction j as [|j IH]; intros Hj.
        - reflexivity.
        - assert (Hjprev : (j < length sorted_full_l)%nat) by lia.
          specialize (IH Hjprev).
          rewrite <- IH.
          unfold no_distinct_prefix in Hprefix.
          assert (Hrange : 1 <= Z.of_nat (S j) < lst_size_pre).
          {
            split.
            - lia.
            - rewrite H0.
              rewrite Hlen_nat.
              apply Nat2Z.inj_lt.
              exact Hj.
          }
          specialize (Hprefix (Z.of_nat (S j)) Hrange).
          unfold Znth in Hprefix.
          rewrite Nat2Z.id in Hprefix.
          replace (Z.of_nat (S j) - 1) with (Z.of_nat j) in Hprefix by lia.
          rewrite Nat2Z.id in Hprefix.
          exact Hprefix.
      }
      apply Hneq.
      rewrite <- Hjx_eq, <- Hjy_eq.
      rewrite (Hprefix_nat jx Hjx_len).
      rewrite (Hprefix_nat jy Hjy_len).
      reflexivity.
  }
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_p090_next_smallest_entail_wit_4 : p090_next_smallest_entail_wit_4.
Proof.
  pre_process.
  Exists sorted_l_2.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
    intros k Hk; lia.
Qed.

Lemma proof_of_p090_next_smallest_entail_wit_5 : p090_next_smallest_entail_wit_5.
Proof.
  pre_process.
  Exists sorted_l_2.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
    match goal with
    | Hbr : next_smallest_sorted_bridge _ _ _ |- _ =>
        destruct Hbr as [Hbr _];
        eapply Hbr; [split; lia | eassumption | eassumption]
    end.
Qed.

Lemma proof_of_p090_next_smallest_entail_wit_6 : p090_next_smallest_entail_wit_6.
Proof.
  pre_process.
  Exists sorted_l_2.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; auto; try lia.
    intros k Hk.
    destruct (Z.eq_dec k i) as [-> | Hneq].
    + assumption.
    + match goal with
      | Hp : no_distinct_prefix i sorted_l_2 |- _ =>
          apply Hp; lia
      end.
Qed.

Lemma proof_of_p090_next_smallest_entail_wit_7 : p090_next_smallest_entail_wit_7.
Proof.
  pre_process.
  Exists sorted_l_2.
  assert (Hi_eq : i = lst_size_pre) by lia.
  split_pure_spatial.
  - cancel.
  - assert (Hp_size : no_distinct_prefix lst_size_pre sorted_l_2).
    { rewrite <- Hi_eq; exact H10. }
    split_pures; dump_pre_spatial; auto; try lia.
    destruct H9 as [_ Hbr].
    apply Hbr; exact Hp_size.
Qed.

Lemma proof_of_p090_next_smallest_return_wit_2 : p090_next_smallest_return_wit_2.
Proof.
  pre_process.
  Exists sorted_l.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; auto.
Qed.

Lemma proof_of_p090_next_smallest_return_wit_3 : p090_next_smallest_return_wit_3.
Proof.
  pre_process.
  Exists input_l.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; auto.
    unfold problem_90_spec.
    left.
    split; [reflexivity | simpl].
    intros [x [y [Hx [Hy Hneq]]]].
    destruct input_l as [|a input_t].
    + simpl in Hx; tauto.
    + destruct input_t as [|b t].
      * simpl in Hx, Hy.
        destruct Hx as [Hx | []].
        destruct Hy as [Hy | []].
        subst; contradiction.
      * rewrite !Zlength_cons in H3.
        pose proof (Zlength_nonneg t).
        lia.
Qed.
