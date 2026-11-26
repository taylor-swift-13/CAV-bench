Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
Require Import Coq.Sorting.Sorted.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260616_20081410197_p025_factorize Require Import p025_factorize_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p025_factorize.
Local Open Scope sac.

Lemma proof_of_p025_factorize_safety_wit_3 : p025_factorize_safety_wit_3.
Proof.
  pre_process.
  split_pures; dump_pre_spatial;
    repeat match goal with
    | H: factorize_loop_state _ _ _ _ |- _ =>
        unfold factorize_loop_state, no_small_factor in H; simpl in H
    end; lia.
Qed.

Lemma proof_of_p025_factorize_safety_wit_4 : p025_factorize_safety_wit_4.
Proof.
  pre_process.
  split_pures; dump_pre_spatial;
    repeat match goal with
    | H: factorize_loop_state _ _ _ _ |- _ =>
        unfold factorize_loop_state, no_small_factor in H; simpl in H
    end; lia.
Qed.

Lemma proof_of_p025_factorize_safety_wit_6 : p025_factorize_safety_wit_6.
Proof.
  pre_process.
  split_pures; dump_pre_spatial;
    repeat match goal with
    | H: factorize_loop_state _ _ _ _ |- _ =>
        unfold factorize_loop_state, no_small_factor in H; simpl in H
    end; lia.
Qed.

Lemma proof_of_p025_factorize_safety_wit_9 : p025_factorize_safety_wit_9.
Proof.
  pre_process.
  split_pures; dump_pre_spatial;
    repeat match goal with
    | H: factorize_loop_state _ _ _ _ |- _ =>
        unfold factorize_loop_state, no_small_factor in H; simpl in H
    end; lia.
Qed.

Lemma proof_of_p025_factorize_safety_wit_11 : p025_factorize_safety_wit_11.
Proof.
  pre_process.
  split_pures; dump_pre_spatial;
    repeat match goal with
    | H: factorize_loop_state _ _ _ _ |- _ =>
        unfold factorize_loop_state, no_small_factor in H; simpl in H
    end; lia.
Qed.

Lemma proof_of_p025_factorize_entail_wit_1 : p025_factorize_entail_wit_1.
Proof.
  pre_process.
  subst.
  sep_apply (IntArray.undef_full_to_undef_seg retval_2 n0).
  Exists nil 0 retval_2.
  rewrite IntArray.seg_empty.
  asrt_simpl_pure; sepcon_assoc_change; andp_cancel; simpl_entail.
  unfold factorize_loop_state, no_small_factor, zprod.
  simpl.
  repeat split; try lia; try constructor.
  destruct n0; reflexivity.
Qed.

Lemma proof_of_p025_factorize_entail_wit_2_1 : p025_factorize_entail_wit_2_1.
Proof.
  pre_process.
  Exists (app factors_2 (cons i nil)) (out_size_2 + 1) out_data_2.
  asrt_simpl_pure; sepcon_assoc_change; andp_cancel; simpl_entail.
    repeat match goal with
    | Hst: factorize_loop_state _ _ _ _ |- _ =>
        unfold factorize_loop_state, no_small_factor in Hst
    end.
    match goal with
    | Hst: _ /\ _ /\ _ /\ _ /\ _ /\ _ /\ _ /\ _ /\ _ /\ _ |- _ =>
        destruct Hst as (Hnrange & Hirange & Hlen & Hrangef & Hprod &
                         Hsorted & Hprimef & Hle_i & Hle_n & Hnosmall)
    end.
    assert (Hmod : n mod i = 0).
    {
      rewrite <- Z.rem_mod_nonneg by lia.
      exact H.
    }
    assert (Hsorted_snoc :
      forall l x,
        Sorted Z.le l ->
        Forall (fun y => y <= x) l ->
        Sorted Z.le (l ++ x :: nil)).
    {
      intros l x Hsorted0.
      induction Hsorted0 as [|a l Hsorted0 IH Hhd]; intro Hle.
      - simpl.
        constructor; constructor.
      - simpl.
        inversion Hle as [|a' l' Ha Hle']; subst.
        constructor.
        + apply IH.
          exact Hle'.
        + destruct l as [|b l'].
          * constructor.
            exact Ha.
          * inversion Hhd; subst.
            constructor.
            match goal with
            | Hrel : a <= b |- _ => exact Hrel
            end.
    }
    assert (Hzprime_of :
      forall p,
        2 <= p ->
        (forall d, 2 <= d < p -> Z.rem p d <> 0) ->
        zprime p).
    {
      intros p Hp Hnodiv.
      unfold zprime, IsPrime.
      split.
      - apply Nat2Z.inj_lt.
        rewrite Z2Nat.id by lia.
        lia.
      - intros d Hdmod.
        destruct d as [|d'].
        { simpl in Hdmod. lia. }
        destruct d' as [|d''].
        { left. reflexivity. }
        set (dd := S (S d'')).
        assert (Hdd_le : (dd <= Z.to_nat p)%nat).
        {
          destruct (Nat.lt_ge_cases (Z.to_nat p) dd) as [Hlt | Hge].
          - rewrite Nat.mod_small in Hdmod by lia.
            lia.
          - lia.
        }
        destruct (Nat.lt_ge_cases dd (Z.to_nat p)) as [Hlt | Hge].
        + apply Nat.mod_divides in Hdmod; [|lia].
          destruct Hdmod as [k Hk].
          assert (Hdiv_z : (Z.of_nat dd | p)%Z).
          {
            exists (Z.of_nat k).
            rewrite <- Z2Nat.id with (n := p) by lia.
            rewrite Hk.
            rewrite Nat2Z.inj_mul.
            rewrite Z.mul_comm.
            reflexivity.
          }
          assert (Hrange_z : 2 <= Z.of_nat dd < p).
          {
            split; [lia |].
            apply Nat2Z.inj_lt in Hlt.
            rewrite Z2Nat.id in Hlt by lia.
            lia.
          }
          pose proof (Znumtheory.Zdivide_mod p (Z.of_nat dd) Hdiv_z) as Hmod_z.
          assert (Hrem_z : Z.rem p (Z.of_nat dd) = 0).
          {
            rewrite Z.rem_mod_nonneg by lia.
            exact Hmod_z.
          }
          specialize (Hnodiv (Z.of_nat dd) Hrange_z).
          contradiction.
        + assert (Hdd_eq : (dd = Z.to_nat p)%nat) by lia.
          right.
          exact Hdd_eq.
    }
    assert (Hi_nodiv : forall d, 2 <= d < i -> Z.rem i d <> 0).
    {
      intros d Hd Hrem.
      assert (Hd_div_i : (d | i)%Z).
      {
        apply Z.rem_divide in Hrem; [exact Hrem | lia].
      }
      assert (Hi_div_n : (i | n)%Z).
      {
        apply Z.mod_divide.
        - lia.
        - exact Hmod.
      }
      assert (Hd_div_n : (d | n)%Z).
      { eapply Z.divide_trans; eauto. }
      pose proof (Znumtheory.Zdivide_mod n d Hd_div_n) as Hmod_n.
      assert (Hrem_n : Z.rem n d = 0).
      {
        rewrite Z.rem_mod_nonneg by lia.
        exact Hmod_n.
      }
      specialize (Hnosmall d Hd).
      contradiction.
    }
    assert (Hzprime_i : zprime i).
    { apply Hzprime_of; auto; lia. }
    assert (Hi_nonzero : i <> 0) by lia.
    pose proof (Z_div_exact_full_2 n i Hi_nonzero Hmod) as Hdiv_eq.
    unfold factorize_loop_state, no_small_factor, zprod.
    repeat split; try lia.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil.
      rewrite Hdiv_eq in Hlen.
      lia.
    + rewrite Forall_app.
      split.
      * exact Hrangef.
      * constructor; [lia | constructor].
    + rewrite fold_right_app.
      simpl.
      rewrite Hdiv_eq in Hprod.
      lia.
    + replace ((i - 1) + 1) with i by lia.
      apply Hsorted_snoc; auto.
    + rewrite Forall_app.
      split.
      * exact Hprimef.
      * constructor; [exact Hzprime_i | constructor].
    + replace ((i - 1) + 1) with i by lia.
      rewrite Forall_app.
      split.
      * exact Hle_i.
      * constructor; [lia | constructor].
    + rewrite Forall_app.
      split.
      * eapply Forall_impl; [exact Hle_i |].
        intros x Hx.
        lia.
      * constructor; [lia | constructor].
    + replace ((i - 1) + 1) with i by lia.
      intros d Hd Hrem.
      assert (Hd_div_q : (d | n / i)%Z).
      {
        apply Z.rem_divide in Hrem; [exact Hrem | lia].
      }
      assert (Hd_div_n : (d | n)%Z).
      {
        eapply Z.divide_trans; [exact Hd_div_q |].
        exists i.
        rewrite Hdiv_eq.
        ring.
      }
      pose proof (Znumtheory.Zdivide_mod n d Hd_div_n) as Hmod_n.
      assert (Hrem_n : Z.rem n d = 0).
      {
        rewrite Z.rem_mod_nonneg by lia.
        exact Hmod_n.
      }
      specialize (Hnosmall d Hd).
      contradiction.
Qed.

Lemma proof_of_p025_factorize_entail_wit_2_2 : p025_factorize_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - Exists factors_2 out_size_2 out_data_2.
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size_2).
    cancel (IntArray.seg data 0 out_size_2 factors_2).
    cancel (IntArray.undef_seg data out_size_2 n0).
  - Exists factors_2 out_size_2 out_data_2.
    dump_pre_spatial.
    repeat match goal with
    | H: factorize_loop_state _ _ _ _ |- _ =>
        unfold factorize_loop_state, no_small_factor in H
    end.
    match goal with
    | H: _ /\ _ /\ _ /\ _ /\ _ /\ _ /\ _ /\ _ /\ _ /\ _ |- _ =>
        destruct H as (Hnrange & Hirange & Hlen & Hrangef & Hprod &
                       Hsorted & Hprimef & Hle_i & Hle_n & Hnosmall)
    end.
    assert (Hii : i * i <= n).
    {
      assert (0 <= n mod i < i) by (apply Z.mod_pos_bound; lia).
      rewrite Z.mod_eq by lia.
      lia.
    }
    unfold factorize_loop_state, no_small_factor.
    repeat split; try assumption.
    + split; [lia |].
      assert (i + 1 <= n) by lia.
      lia.
    + eapply Forall_impl; [exact Hle_i |].
      intros x Hx.
      lia.
    + intros d Hd.
      destruct (Z_lt_ge_dec d i) as [Hlt | Hge].
      * apply Hnosmall.
        lia.
      * assert (d = i) by lia.
        subst d.
        rewrite Z.rem_mod_nonneg; [| lia ..].
        match goal with
        | Hneq : (n mod i <> 0)%Z |- _ => exact Hneq
        end.
Qed.

Lemma proof_of_p025_factorize_entail_wit_3 : p025_factorize_entail_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - Exists (app factors (cons n nil)) (out_size_2 + 1) out_data_2.
    cancel (IntArray.seg data 0 (out_size_2 + 1) (app factors (cons n nil))).
    cancel (IntArray.undef_seg data (out_size_2 + 1) n0).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data_2).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> (out_size_2 + 1)).
  - Exists (app factors (cons n nil)) (out_size_2 + 1) out_data_2.
    dump_pre_spatial.
    assert (Hsorted_snoc :
      forall l x,
        Sorted Z.le l ->
        Forall (fun y => y <= x) l ->
        Sorted Z.le (l ++ x :: nil)).
    {
      intros l x Hsorted0.
      induction Hsorted0 as [|a l Hsorted0 IH Hhd]; intro Hle.
      - simpl.
        constructor; constructor.
      - simpl.
        inversion Hle as [|a' l' Ha Hle']; subst.
        constructor.
        + apply IH.
          exact Hle'.
        + destruct l as [|b l'].
          * constructor.
            exact Ha.
          * inversion Hhd; subst.
            constructor.
            match goal with
            | Hrel : a <= b |- _ => exact Hrel
            end.
    }
    assert (Hzprime_of :
      forall p,
        2 <= p ->
        (forall d, 2 <= d < p -> Z.rem p d <> 0) ->
        zprime p).
    {
      intros p Hp Hnodiv.
      unfold zprime, IsPrime.
      split.
      - apply Nat2Z.inj_lt.
        rewrite Z2Nat.id by lia.
        lia.
      - intros d Hdmod.
        destruct d as [|d'].
        { simpl in Hdmod. lia. }
        destruct d' as [|d''].
        { left. reflexivity. }
        set (dd := S (S d'')).
        assert (Hdd_le : (dd <= Z.to_nat p)%nat).
        {
          destruct (Nat.lt_ge_cases (Z.to_nat p) dd) as [Hlt | Hge].
          - rewrite Nat.mod_small in Hdmod by lia.
            lia.
          - lia.
        }
        destruct (Nat.lt_ge_cases dd (Z.to_nat p)) as [Hlt | Hge].
        + apply Nat.mod_divides in Hdmod; [|lia].
          destruct Hdmod as [k Hk].
          assert (Hdiv_z : (Z.of_nat dd | p)%Z).
          {
            exists (Z.of_nat k).
            rewrite <- Z2Nat.id with (n := p) by lia.
            rewrite Hk.
            rewrite Nat2Z.inj_mul.
            rewrite Z.mul_comm.
            reflexivity.
          }
          assert (Hrange_z : 2 <= Z.of_nat dd < p).
          {
            split; [lia |].
            apply Nat2Z.inj_lt in Hlt.
            rewrite Z2Nat.id in Hlt by lia.
            lia.
          }
          pose proof (Znumtheory.Zdivide_mod p (Z.of_nat dd) Hdiv_z) as Hmod_z.
          assert (Hrem_z : Z.rem p (Z.of_nat dd) = 0).
          {
            rewrite Z.rem_mod_nonneg by lia.
            exact Hmod_z.
          }
          specialize (Hnodiv (Z.of_nat dd) Hrange_z).
          contradiction.
        + assert (Hdd_eq : (dd = Z.to_nat p)%nat) by lia.
          right.
          exact Hdd_eq.
    }
    repeat match goal with
    | H: factorize_loop_state _ _ _ _ |- _ =>
        unfold factorize_loop_state, no_small_factor in H
    end.
    match goal with
    | H: _ /\ _ /\ _ /\ _ /\ _ /\ _ /\ _ /\ _ /\ _ /\ _ |- _ =>
        destruct H as (Hnrange & Hirange & Hlen & Hrangef & Hprod &
                       Hsorted & Hprimef & Hle_i & Hle_n & Hnosmall)
    end.
    assert (Hn_nosmall : forall d, 2 <= d < n -> Z.rem n d <> 0).
    {
      intros d Hd Hrem.
      destruct (Z_lt_ge_dec d i) as [Hlt | Hge].
      - apply Hnosmall.
        lia.
      - assert (Hdiv_n : (d | n)%Z).
        {
          apply Z.rem_divide in Hrem; [exact Hrem | lia].
        }
        apply PreOmega.Z.divide_alt in Hdiv_n.
        destruct Hdiv_n as [k Hk].
        assert (Hk_ge_2 : 2 <= k).
        {
          assert (d < d * k) by (rewrite <- Hk; lia).
          lia.
        }
        assert (Hnlt : n < i * i).
        {
          apply Z.nle_gt.
          intro Hle.
          assert (i <= n / i) by (apply Z.div_le_lower_bound; lia).
          lia.
        }
        assert (Hk_lt_i : k < i).
        {
          apply Z.nge_gt.
          intro Hki.
          rewrite Hk in Hnlt.
          lia.
        }
        assert (Hk_div_n : (k | n)%Z).
        { exists d. lia. }
        pose proof (Znumtheory.Zdivide_mod n k Hk_div_n) as Hmod_k.
        assert (Hki_range : 2 <= k < i) by lia.
        specialize (Hnosmall k Hki_range).
        contradiction.
    }
    assert (Hzprime_n : zprime n).
    { apply Hzprime_of; auto; lia. }
    unfold problem_25_spec, zprod.
    repeat split.
    + apply Hsorted_snoc; auto.
    + rewrite fold_right_app.
      simpl.
      lia.
    + rewrite Forall_app.
      split.
      * exact Hprimef.
      * constructor; [exact Hzprime_n | constructor].
Qed.

Lemma proof_of_p025_factorize_return_wit_1 : p025_factorize_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - Exists data_2 output_l_2 out_size.
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr  |-> out_data).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int  |-> out_size).
    cancel (IntArray.seg data_2 0 out_size output_l_2).
    cancel (IntArray.undef_seg data_2 out_size n0).
  - Exists data_2 output_l_2 out_size.
    split_pures; dump_pre_spatial; auto.
Qed.
