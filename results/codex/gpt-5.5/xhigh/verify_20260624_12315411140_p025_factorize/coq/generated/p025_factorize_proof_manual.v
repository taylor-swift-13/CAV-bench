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
From SimpleC.EE.CAV.verify_20260624_12315411140_p025_factorize Require Import p025_factorize_goal.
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
  unfold factorize_loop_state in H4.
  destruct H4 as ((Hn_low & Hn_high) & (Hi_low & Hi_high) & _).
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p025_factorize_safety_wit_4 : p025_factorize_safety_wit_4.
Proof.
  pre_process.
  unfold factorize_loop_state in H5.
  destruct H5 as ((Hn_low & Hn_high) & (Hi_low & Hi_high) & _).
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p025_factorize_safety_wit_6 : p025_factorize_safety_wit_6.
Proof.
  pre_process.
  unfold factorize_loop_state in H6.
  destruct H6 as ((Hn_low & Hn_high) & (Hi_low & Hi_high) & _).
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p025_factorize_safety_wit_9 : p025_factorize_safety_wit_9.
Proof.
  pre_process.
  unfold factorize_loop_state in H6.
  destruct H6 as ((Hn_low & Hn_high) & (Hi_low & Hi_high) & _).
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p025_factorize_safety_wit_11 : p025_factorize_safety_wit_11.
Proof.
  pre_process.
  unfold factorize_loop_state in H6.
  destruct H6 as ((Hn_low & Hn_high) & (Hi_low & Hi_high) & _).
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p025_factorize_entail_wit_1 : p025_factorize_entail_wit_1.
Proof.
  pre_process.
  subst n_pre.
  Exists (@nil Z).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 n0).
  rewrite (IntArray.seg_empty retval_2 0 0).
  rewrite Zlength_nil.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia.
    unfold factorize_loop_state, problem_25_pre in *.
    rewrite Zlength_nil.
    repeat split; simpl; try lia; try constructor.
    + destruct n0; reflexivity.
    + intros d Hd; lia.
Qed.

Lemma proof_of_p025_factorize_entail_wit_4 : p025_factorize_entail_wit_4.
Proof.
  pre_process.
  Exists output_l_2.
  split_pure_spatial.
  - replace (((Zlength output_l_2 - 1) + 1)) with (Zlength output_l_2) by lia.
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> Zlength output_l_2).
    cancel (IntArray.seg data 0 (Zlength output_l_2) output_l_2).
    cancel (IntArray.undef_seg data (Zlength output_l_2) n0).
  - split_pures; dump_pre_spatial; try lia; assumption.
Qed.

Lemma proof_of_p025_factorize_entail_wit_2_2 : p025_factorize_entail_wit_2_2.
Proof.
  pre_process.
  Exists factors_2.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> Zlength factors_2).
    cancel (IntArray.seg data 0 (Zlength factors_2) factors_2).
    cancel (IntArray.undef_seg data (Zlength factors_2) n0).
  - unfold factorize_loop_state in H6 |- *.
    destruct H6 as (Hn & Hi & Hlen & Hbounds & Hprod & Hsorted &
                    Hprime & Hf_i & Hf_n & Hno_small).
    destruct Hn as [Hn_low Hn_high].
    destruct Hi as [Hi_low Hi_high].
    assert (Hi_pos : 0 < i) by lia.
    assert (Hi_sq_le_n : i * i <= n).
    {
      transitivity (i * (n ÷ i)).
      - nia.
      - pose proof (Z.mul_quot_le n i) as Hquot.
        specialize (Hquot ltac:(lia) ltac:(lia)).
        lia.
    }
    assert (Hi_next_le_n0 : i + 1 <= n0).
    {
      assert (i + 1 <= i * i) by nia.
      lia.
    }
    split_pures; dump_pre_spatial; try lia.
    repeat split; try lia; try assumption.
    + eapply Forall_impl; [| exact Hf_i].
      intros x Hx.
      apply Z.le_trans with (m := i); [exact Hx | lia].
    + intros d Hd.
      destruct (Z_lt_ge_dec d i) as [Hdlt | Hdge].
      * apply Hno_small; lia.
      * assert (d = i) by lia.
        subst d; exact H.
Qed.

Lemma proof_of_p025_factorize_entail_wit_2_1 : p025_factorize_entail_wit_2_1.
Proof.
  pre_process.
  Exists (factors_2 ++ i :: nil).
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  simpl.
  replace ((Zlength factors_2 + (1 + 0))) with (Zlength factors_2 + 1) by lia.
  replace ((i - 1) + 1) with i by lia.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> (Zlength factors_2 + 1)).
    cancel (IntArray.seg data 0 (Zlength factors_2 + 1) (factors_2 ++ i :: nil)).
    cancel (IntArray.undef_seg data (Zlength factors_2 + 1) n0).
  - unfold factorize_loop_state in H6 |- *.
    destruct H6 as (Hn & Hi & Hlen & Hbounds & Hprod & Hsorted &
                    Hprime & Hf_i & Hf_n & Hno_small).
    destruct Hn as [Hn_low Hn_high].
    destruct Hi as [Hi_low Hi_high].
    assert (Hi_pos : 0 < i) by lia.
    assert (Hquot_bounds : 2 <= n ÷ i <= n0).
    {
      assert (0 <= i * (n ÷ i) <= n) by (apply Z.mul_quot_le; lia).
      nia.
    }
    assert (Hquot_len : Zlength factors_2 + 1 + (n ÷ i) <= n0).
    {
      assert (n ÷ i < n) by (apply Z.quot_lt; lia).
      lia.
    }
    assert (Hzprod_app :
      zprod (factors_2 ++ i :: nil) = zprod factors_2 * i).
    {
      assert (Hzprod_snoc : forall l j, zprod (l ++ j :: nil) = zprod l * j).
      {
        intros l.
        induction l as [| a l IH]; intros j; unfold zprod in *; simpl.
        - rewrite Z.mul_1_r.
          destruct j; reflexivity.
        - fold (fold_right Z.mul 1 l).
          rewrite (IH j).
          unfold zprod in IH.
          simpl in IH.
          fold (fold_right Z.mul 1 l) in IH.
          ring.
      }
      apply Hzprod_snoc.
    }
    assert (Hn_exact : n = i * (n ÷ i)).
    {
      pose proof (Z.quot_rem' n i) as Hqr.
      lia.
    }
    assert (Hsorted_app :
      Sorted.Sorted Z.le (factors_2 ++ i :: nil)).
    {
      assert (Hsorted_snoc :
        forall l,
          Sorted.Sorted Z.le l ->
          Forall (fun x : Z => x <= i) l ->
          Sorted.Sorted Z.le (l ++ i :: nil)).
      {
        intros l Hs Hf.
        induction Hs as [| a l Hs_tail IH Hhd]; simpl.
        - constructor; constructor.
        - inversion Hf as [| ? ? Ha Hf_tail]; subst.
          constructor.
          + apply IH; exact Hf_tail.
          + destruct l as [| b l'].
            * constructor; exact Ha.
            * inversion Hhd; subst.
              constructor; assumption.
      }
      apply Hsorted_snoc; assumption.
    }
    assert (Hi_prime : zprime i).
    {
      unfold zprime, IsPrime.
      split.
      - apply Nat2Z.inj_lt.
        rewrite Z2Nat.id by lia.
        simpl; lia.
      - intros d Hmod.
        destruct d as [| d'].
        + rewrite Nat.mod_0_r in Hmod.
          assert (Hztoi0 : Z.of_nat (Z.to_nat i) = 0) by lia.
          rewrite Z2Nat.id in Hztoi0 by lia.
          lia.
        + destruct d' as [| d''].
          * left; reflexivity.
          * set (dz := Z.of_nat (S (S d''))).
            assert (Hdz_ge2 : 2 <= dz) by (subst dz; lia).
            assert (Hdz_nonzero : dz <> 0) by lia.
            assert (Hdz_div_i : (dz | i)).
            {
              apply Z.rem_divide; [lia |].
              rewrite Z.rem_mod_nonneg by lia.
              subst dz.
              replace i with (Z.of_nat (Z.to_nat i)) by
                (rewrite Z2Nat.id by lia; reflexivity).
              rewrite <- Nat2Z.inj_mod.
              rewrite Hmod.
              reflexivity.
            }
            assert (Hi_div_n : (i | n)).
            {
              apply Z.rem_divide; lia.
            }
            assert (Hdz_div_n : (dz | n)) by
              (eapply Z.divide_trans; eauto).
            assert (Hn_rem_dz : Z.rem n dz = 0).
            {
              apply Z.rem_divide; [lia | exact Hdz_div_n].
            }
            destruct (Z_lt_ge_dec dz i) as [Hdz_lt_i | Hdz_ge_i].
            -- exfalso.
               pose proof (Hno_small dz ltac:(lia)) as Hcontra.
               exact (Hcontra Hn_rem_dz).
            -- right.
               apply Nat2Z.inj.
               rewrite Z2Nat.id by lia.
               subst dz.
               destruct Hdz_div_i as [k Hk].
               assert (0 < k).
               {
                 subst i.
                 destruct k; nia.
               }
               nia.
    }
    split_pures; dump_pre_spatial; try lia.
    repeat split; try lia; try assumption.
    + rewrite Zlength_app, Zlength_cons, Zlength_nil.
      simpl; lia.
    + apply Forall_app; split; [assumption | constructor; [lia | constructor]].
    + apply Forall_app; split; [assumption | constructor; [exact Hi_prime | constructor]].
    + apply Forall_app; split; [assumption | constructor; [lia | constructor]].
    + apply Forall_app; split.
      * eapply Forall_impl; [| exact Hf_i].
        intros x Hx.
        apply Z.le_trans with (m := i); [exact Hx | exact H0].
      * constructor; [exact H0 | constructor].
    + intros d Hd Hrem_quot_d.
      assert (Hrem_n_d : Z.rem n d = 0).
      {
        assert (Hd_div_quot : (d | n ÷ i)).
        {
          apply Z.rem_divide; [lia | exact Hrem_quot_d].
        }
        assert (Hd_div_n : (d | n)).
        {
          destruct Hd_div_quot as [k Hk].
          exists (i * k).
          rewrite Hn_exact, Hk.
          ring.
        }
        apply Z.rem_divide; [lia | exact Hd_div_n].
      }
      exact (Hno_small d ltac:(lia) Hrem_n_d).
Qed.

Lemma proof_of_p025_factorize_entail_wit_3 : p025_factorize_entail_wit_3.
Proof.
  pre_process.
  Exists (factors ++ n :: nil).
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  simpl.
  replace (Zlength factors + (1 + 0)) with (Zlength factors + 1) by lia.
  replace (Zlength factors + 1 - 1) with (Zlength factors) by lia.
  split_pure_spatial.
  - cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> Zlength factors).
    cancel (IntArray.seg data 0 (Zlength factors + 1) (factors ++ n :: nil)).
    cancel (IntArray.undef_seg data (Zlength factors + 1) n0).
  - unfold factorize_loop_state in H5.
    destruct H5 as (Hn & Hi & Hlen & Hbounds & Hprod & Hsorted &
                    Hprime & Hf_i & Hf_n & Hno_small).
    destruct Hn as [Hn_low Hn_high].
    destruct Hi as [Hi_low Hi_high].
    assert (Hzprod_app :
      zprod (factors ++ n :: nil) = zprod factors * n).
    {
      assert (Hzprod_snoc : forall l j, zprod (l ++ j :: nil) = zprod l * j).
      {
        intros l.
        induction l as [| a l IH]; intros j; unfold zprod in *; simpl.
        - rewrite Z.mul_1_r.
          destruct j; reflexivity.
        - fold (fold_right Z.mul 1 l).
          rewrite (IH j).
          unfold zprod in IH.
          simpl in IH.
          fold (fold_right Z.mul 1 l) in IH.
          ring.
      }
      apply Hzprod_snoc.
    }
    assert (Hsorted_app :
      Sorted.Sorted Z.le (factors ++ n :: nil)).
    {
      assert (Hsorted_snoc :
        forall l,
          Sorted.Sorted Z.le l ->
          Forall (fun x : Z => x <= n) l ->
          Sorted.Sorted Z.le (l ++ n :: nil)).
      {
        intros l Hs Hf.
        induction Hs as [| a l Hs_tail IH Hhd]; simpl.
        - constructor; constructor.
        - inversion Hf as [| ? ? Ha Hf_tail]; subst.
          constructor.
          + apply IH; exact Hf_tail.
          + destruct l as [| b l'].
            * constructor; exact Ha.
            * inversion Hhd; subst.
              constructor; assumption.
      }
      apply Hsorted_snoc; assumption.
    }
    assert (Hn_prime : zprime n).
    {
      unfold zprime, IsPrime.
      split.
      - apply Nat2Z.inj_lt.
        rewrite Z2Nat.id by lia.
        simpl; lia.
      - intros d Hmod.
        destruct d as [| d'].
        + rewrite Nat.mod_0_r in Hmod.
          assert (Hzton0 : Z.of_nat (Z.to_nat n) = 0) by lia.
          rewrite Z2Nat.id in Hzton0 by lia.
          lia.
        + destruct d' as [| d''].
          * left; reflexivity.
          * set (dz := Z.of_nat (S (S d''))).
            assert (Hdz_ge2 : 2 <= dz) by (subst dz; lia).
            assert (Hdz_nonzero : dz <> 0) by lia.
            assert (Hdz_div_n : (dz | n)).
            {
              apply Z.rem_divide; [lia |].
              rewrite Z.rem_mod_nonneg by lia.
              subst dz.
              replace n with (Z.of_nat (Z.to_nat n)) by
                (rewrite Z2Nat.id by lia; reflexivity).
              rewrite <- Nat2Z.inj_mod.
              rewrite Hmod.
              reflexivity.
            }
            assert (Hn_rem_dz : Z.rem n dz = 0).
            {
              apply Z.rem_divide; [lia | exact Hdz_div_n].
            }
            destruct (Z.eq_dec dz n) as [Hdz_eq_n | Hdz_ne_n].
            -- right.
               apply Nat2Z.inj.
               rewrite Z2Nat.id by lia.
               subst dz.
               lia.
            -- exfalso.
               destruct (Z_lt_ge_dec dz i) as [Hdz_lt_i | Hdz_ge_i].
               ++ exact (Hno_small dz ltac:(lia) Hn_rem_dz).
               ++ destruct Hdz_div_n as [q Hq].
                  assert (Hq_pos : 0 < q).
                  {
                    subst n.
                    destruct q; nia.
                  }
                  assert (Hq_ge2 : 2 <= q).
                  {
                    destruct (Z.eq_dec q 1) as [Hq_eq_1 | Hq_ne_1].
                    - subst q.
                      lia.
                    - lia.
                  }
                  assert (Hq_div_n : (q | n)).
                  {
                    exists dz.
                    rewrite Hq.
                    ring.
                  }
                  assert (Hq_lt_i : q < i).
                  {
                    assert (i * q <= n).
                    {
                      rewrite Hq.
                      nia.
                    }
                    assert (q <= n ÷ i).
                    {
                      apply Z.quot_le_lower_bound; lia.
                    }
                    lia.
                  }
                  assert (Hn_rem_q : Z.rem n q = 0).
                  {
                    apply Z.rem_divide; [lia | exact Hq_div_n].
                  }
                  exact (Hno_small q ltac:(lia) Hn_rem_q).
    }
    split_pures; dump_pre_spatial; try lia; try assumption.
    unfold problem_25_spec.
    repeat split.
    + exact Hsorted_app.
    + rewrite Hzprod_app.
      exact Hprod.
    + apply Forall_app; split; [assumption | constructor; [exact Hn_prime | constructor]].
Qed.
