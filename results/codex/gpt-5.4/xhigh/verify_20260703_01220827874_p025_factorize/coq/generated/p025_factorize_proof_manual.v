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
From SimpleC.EE.CAV.verify_20260703_01220827874_p025_factorize Require Import p025_factorize_goal.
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
  match goal with
  | Hstate : factorize_loop_state _ _ _ _ |- _ =>
      unfold factorize_loop_state, no_small_factor in Hstate;
      destruct Hstate as (_ & Hi_range & _ & _)
  end.
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p025_factorize_safety_wit_4 : p025_factorize_safety_wit_4.
Proof.
  pre_process.
  match goal with
  | Hstate : factorize_loop_state _ _ _ _ |- _ =>
      unfold factorize_loop_state, no_small_factor in Hstate;
      destruct Hstate as (_ & Hi_range & _ & _)
  end.
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p025_factorize_safety_wit_6 : p025_factorize_safety_wit_6.
Proof.
  pre_process.
  match goal with
  | Hstate : factorize_loop_state _ _ _ _ |- _ =>
      unfold factorize_loop_state, no_small_factor in Hstate;
      destruct Hstate as (_ & Hi_range & _ & _)
  end.
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p025_factorize_safety_wit_9 : p025_factorize_safety_wit_9.
Proof.
  pre_process.
  match goal with
  | Hstate : factorize_loop_state _ _ _ _ |- _ =>
      unfold factorize_loop_state, no_small_factor in Hstate;
      destruct Hstate as (_ & Hi_range & _ & _)
  end.
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p025_factorize_safety_wit_11 : p025_factorize_safety_wit_11.
Proof.
  pre_process.
  match goal with
  | Hstate : factorize_loop_state _ _ _ _ |- _ =>
      unfold factorize_loop_state, no_small_factor in Hstate;
      destruct Hstate as (Hn_range & Hi_range & _ & _)
  end.
  assert (Hquot_lt_n : (n ÷ i < n)%Z).
  { apply Z.quot_lt; lia. }
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p025_factorize_entail_wit_1 : p025_factorize_entail_wit_1.
Proof.
  pre_process.
  subst n_pre.
  Exists nil.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 n0).
  rewrite Zlength_nil.
  split_pure_spatial.
  - rewrite (IntArray.seg_empty retval_2 0 0).
    cancel (IntArray.undef_seg retval_2 0 n0).
    cancel (&( retval # "<anonymous struct>" ->ₛ "data") # Ptr |-> retval_2).
    cancel (&( retval # "<anonymous struct>" ->ₛ "size") # Int |-> 0).
    split_pure_spatial.
    + cancel.
    + dump_pre_spatial. reflexivity.
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold factorize_loop_state, no_small_factor, zprod.
      repeat split; simpl; try constructor; try lia.
      all: try (intros; lia).
      destruct n0; reflexivity.
Qed.

Lemma proof_of_p025_factorize_entail_wit_2_1 : p025_factorize_entail_wit_2_1.
Proof.
  pre_process.
  Exists (factors_2 ++ i :: nil).
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  replace (Zlength factors_2 + Z.succ 0) with (Zlength factors_2 + 1) by lia.
  split_pure_spatial.
  - cancel (IntArray.seg data 0 (Zlength factors_2 + 1) (factors_2 ++ i :: nil)).
    cancel (IntArray.undef_seg data (Zlength factors_2 + 1) n0).
    cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data).
    cancel (&( out # "<anonymous struct>" ->ₛ "size") # Int |-> (Zlength factors_2 + 1)).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold factorize_loop_state in H6.
      destruct H6 as (Hn_range & _ & Hlen_bound & _).
      lia.
    + dump_pre_spatial.
      unfold factorize_loop_state, no_small_factor in H6 |- *.
      destruct H6 as
        (Hn_range & Hi_range & Hlen_bound & Hfactor_range & Hprod &
         Hsorted & Hprimes & Hfactors_le_i & Hfactors_le_n & Hnosmall).
      assert (Hn_exact : n = i * (n ÷ i)).
      {
        apply (proj2 (Z.quot_exact n i ltac:(lia))).
        exact H.
      }
      assert (Hsorted_snoc :
        forall l x,
          Sorted.Sorted Z.le l ->
          Forall (fun y => y <= x) l ->
          Sorted.Sorted Z.le (l ++ x :: nil)).
      {
        intros l x Hsorted_l.
        induction l as [|a l IH]; intros Hforall.
        - simpl. repeat constructor.
        - inversion Hsorted_l as [|? ? Hsorted_tail Hhd]; subst.
          inversion Hforall as [|? ? Hax Hforall_tail]; subst.
          simpl.
          constructor.
          + apply IH; assumption.
          + destruct l as [|b l']; simpl.
            * constructor. exact Hax.
            * constructor.
              inversion Hhd; subst.
              assumption.
      }
      assert (Hzprime_i : zprime i).
      {
        unfold zprime, IsPrime.
        split.
        - change (Z.to_nat 2 <= Z.to_nat i)%nat.
          apply Z2Nat.inj_le; lia.
        - intros d Hdmod.
          destruct d as [|d']; simpl in Hdmod.
          + assert (0 < Z.to_nat i)%nat.
            {
              change (Z.to_nat 0 < Z.to_nat i)%nat.
              apply Z2Nat.inj_lt; lia.
            }
            lia.
          + assert (Hz_div_i : (Z.of_nat (S d') | i)%Z).
            {
              destruct (proj1 (Nat.mod_divides (Z.to_nat i) (S d') ltac:(lia)) Hdmod)
                as [k Hk].
              exists (Z.of_nat k).
              pose proof (f_equal Z.of_nat Hk) as Hkz.
              rewrite Z2Nat.id in Hkz by lia.
              rewrite Nat2Z.inj_mul in Hkz.
              rewrite Z.mul_comm.
              exact Hkz.
            }
            assert (Hrem_nz : Z.rem n (Z.of_nat (S d')) = 0).
            {
              rewrite Hn_exact.
              apply Z.rem_divide; [lia|].
              apply Z.divide_mul_l. exact Hz_div_i.
            }
            assert (Hz_eq : Z.of_nat (S d') = 1 \/ Z.of_nat (S d') = i).
            {
              destruct (Z_lt_ge_dec (Z.of_nat (S d')) i) as [Hzlt | Hzge].
              - destruct (Z_le_gt_dec (Z.of_nat (S d')) 1) as [Hzle1 | Hzg1].
                + left. lia.
                + exfalso.
                  pose proof (Hnosmall (Z.of_nat (S d')) ltac:(lia)) as Hcontra.
                  contradiction.
              - destruct Hz_div_i as [k Hk_div].
                assert (1 <= k) by lia.
                assert (Z.of_nat (S d') <= i) by (rewrite Hk_div; nia).
                right. lia.
            }
            destruct Hz_eq as [Hz1 | Hzi].
            * left. apply Nat2Z.inj. lia.
            * right. apply Nat2Z.inj. rewrite Z2Nat.id by lia. exact Hzi.
      }
      repeat split.
      * lia.
      * assert (Hquot_le_n : (n ÷ i <= n)%Z).
        {
          apply Z.quot_le_upper_bound; [lia|].
          nia.
        }
        lia.
      * lia.
      * lia.
      * assert (Hq_step : (1 + (n ÷ i) <= n)%Z).
        {
          assert (Hq_ge2 : (2 <= n ÷ i)%Z) by lia.
          assert (Hq_ge1 : (1 <= n ÷ i)%Z) by lia.
          assert (Hrest_ge1 : (1 <= (i - 1) * (n ÷ i))%Z).
          {
            assert (Him1_ge1 : (1 <= i - 1)%Z) by lia.
            eapply Z.le_trans with (m := 1 * (n ÷ i)).
            - rewrite Z.mul_1_l. exact Hq_ge1.
            - apply Z.mul_le_mono_nonneg_r; lia.
          }
          rewrite Hn_exact at 2.
          replace (i * (n ÷ i)) with ((n ÷ i) + (i - 1) * (n ÷ i)) by ring.
          rewrite Z.add_comm.
          apply Z.add_le_mono_l.
          exact Hrest_ge1.
        }
        apply Z.add_le_mono_l with (p := Zlength factors_2) in Hq_step.
        rewrite Zlength_app, Zlength_cons, Zlength_nil.
        replace (Zlength factors_2 + Z.succ 0 + (n ÷ i)) with
          (Zlength factors_2 + 1 + (n ÷ i)) by lia.
        replace (Zlength factors_2 + 1 + (n ÷ i)) with
          (Zlength factors_2 + (1 + (n ÷ i))) by lia.
        eapply Z.le_trans.
        -- exact Hq_step.
        -- exact Hlen_bound.
      * rewrite Forall_app. split.
        -- exact Hfactor_range.
        -- simpl. constructor; [lia|constructor].
      * unfold zprod in *.
        rewrite fold_right_app.
        simpl.
        replace (i * 1) with i by lia.
        assert (Hfold_acc :
          forall l acc,
            fold_right Z.mul acc l = fold_right Z.mul 1 l * acc).
        {
          intros l acc.
          induction l as [|a l IH]; simpl.
          - destruct acc; reflexivity.
          - rewrite IH. ring.
        }
        rewrite (Hfold_acc factors_2 i).
        rewrite <- Z.mul_assoc.
        rewrite <- Hn_exact.
        exact Hprod.
      * apply Hsorted_snoc; assumption.
      * rewrite Forall_app. split.
        -- exact Hprimes.
        -- simpl. constructor; [exact Hzprime_i|constructor].
      * replace (i - 1 + 1) with i by lia.
        rewrite Forall_app. split.
        -- exact Hfactors_le_i.
        -- simpl. constructor; [lia|constructor].
      * rewrite Forall_app. split.
        -- rewrite Forall_forall in *.
           intros x Hxin.
           specialize (Hfactors_le_i x Hxin).
           lia.
        -- simpl. constructor; [exact H0|constructor].
      * intros d HdRange HdRem.
        replace (i - 1 + 1) with i in HdRange by lia.
        assert (Hd_div_q : (d | (n ÷ i))%Z) by
          (apply (proj1 (Z.rem_divide (n ÷ i) d ltac:(lia))); exact HdRem).
        assert (Hd_div_n : (d | n)%Z).
        {
          rewrite Hn_exact.
          apply Z.divide_mul_r.
          exact Hd_div_q.
        }
        apply (Hnosmall d HdRange).
        apply (proj2 (Z.rem_divide n d ltac:(lia))).
        exact Hd_div_n.
Qed.

Lemma proof_of_p025_factorize_entail_wit_2_2 : p025_factorize_entail_wit_2_2.
Proof.
  pre_process.
  Exists factors_2.
  split_pure_spatial.
  - cancel (IntArray.undef_seg data (Zlength factors_2) n0).
    cancel (IntArray.seg data 0 (Zlength factors_2) factors_2).
    cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data).
    cancel (&( out # "<anonymous struct>" ->ₛ "size") # Int |-> Zlength factors_2).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial.
      unfold factorize_loop_state, no_small_factor in H6 |- *.
      destruct H6 as
        (Hn_range & Hi_range & Hlen_bound & Hfactor_range & Hprod &
         Hsorted & Hprimes & Hfactors_le_i & Hfactors_le_n & Hnosmall).
      assert (Hquot_lt_n : (n ÷ i < n)%Z) by (apply Z.quot_lt; lia).
      repeat split.
      * lia.
      * lia.
      * lia.
      * lia.
      * exact Hlen_bound.
      * exact Hfactor_range.
      * exact Hprod.
      * exact Hsorted.
      * exact Hprimes.
      * rewrite Forall_forall in *.
        intros x Hxin.
        specialize (Hfactors_le_i x Hxin).
        lia.
      * exact Hfactors_le_n.
      * intros d HdRange.
        destruct (Z_lt_ge_dec d i) as [Hdlt | Hdge].
        -- apply Hnosmall. lia.
        -- assert (d = i) by lia.
           subst d.
           exact H.
Qed.

Lemma proof_of_p025_factorize_return_wit_1 : p025_factorize_return_wit_1.
Proof.
  pre_process.
  Exists data_2 (factors ++ n :: nil) (Zlength factors + 1).
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  split_pure_spatial.
  - cancel (IntArray.undef_seg data_2 (Zlength factors + 1) n0).
    cancel (IntArray.seg data_2 0 (Zlength factors + 1) (factors ++ n :: nil)).
    cancel (&( out # "<anonymous struct>" ->ₛ "data") # Ptr |-> data_2).
    cancel (&( out # "<anonymous struct>" ->ₛ "size") # Int |-> (Zlength factors + 1)).
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold factorize_loop_state in H5.
      destruct H5 as (Hn_range & _ & Hlen_bound & _).
      lia.
    + dump_pre_spatial.
      unfold factorize_loop_state, no_small_factor in H5.
      destruct H5 as
        (Hn_range & Hi_range & Hlen_bound & Hfactor_range & Hprod &
         Hsorted & Hprimes & Hfactors_le_i & Hfactors_le_n & Hnosmall).
      assert (Hsorted_snoc :
        forall l x,
          Sorted.Sorted Z.le l ->
          Forall (fun y => y <= x) l ->
          Sorted.Sorted Z.le (l ++ x :: nil)).
      {
        intros l x Hsorted_l.
        induction l as [|a l IH]; intros Hforall.
        - simpl. repeat constructor.
        - inversion Hsorted_l as [|? ? Hsorted_tail Hhd]; subst.
          inversion Hforall as [|? ? Hax Hforall_tail]; subst.
          simpl.
          constructor.
          + apply IH; assumption.
          + destruct l as [|b l']; simpl.
            * constructor. exact Hax.
            * constructor.
              inversion Hhd; subst.
              assumption.
      }
      assert (Hzprime_n : zprime n).
      {
        unfold zprime, IsPrime.
        split.
        - change (Z.to_nat 2 <= Z.to_nat n)%nat.
          apply Z2Nat.inj_le; lia.
        - intros d Hdmod.
          destruct d as [|d']; simpl in Hdmod.
          + assert (0 < Z.to_nat n)%nat.
            {
              change (Z.to_nat 0 < Z.to_nat n)%nat.
              apply Z2Nat.inj_lt; lia.
            }
            lia.
          + set (z := Z.of_nat (S d')).
            assert (Hz_pos : 0 < z) by (subst z; lia).
            assert (Hz_div_n : (z | n)%Z).
            {
              destruct (proj1 (Nat.mod_divides (Z.to_nat n) (S d') ltac:(lia)) Hdmod)
                as [k Hk].
              subst z.
              exists (Z.of_nat k).
              pose proof (f_equal Z.of_nat Hk) as Hkz.
              rewrite Z2Nat.id in Hkz by lia.
              rewrite Nat2Z.inj_mul in Hkz.
              rewrite Z.mul_comm.
              exact Hkz.
            }
            assert (Hz_eq : z = 1 \/ z = n).
            {
              destruct (Z_lt_ge_dec z i) as [Hzlt | Hzge].
              - destruct (Z_le_gt_dec z 1) as [Hzle1 | Hzg1].
                + left. lia.
                + exfalso.
                  pose proof (Hnosmall z ltac:(lia)) as Hcontra.
                  apply (proj2 (Z.rem_divide n z ltac:(lia))) in Hz_div_n.
                  contradiction.
              - assert (Hz_le_n : z <= n).
                {
                  destruct Hz_div_n as [k Hk_div].
                  assert (1 <= k).
                  {
                    pose proof Hn_range as [Hn_ge2 _].
                    rewrite Hk_div in Hn_ge2.
                    nia.
                  }
                  rewrite Hk_div.
                  nia.
                }
                destruct (Z.eq_dec z n) as [Heq | Hneq].
                + right. exact Heq.
                + exfalso.
                  assert (Hz_lt_n : z < n) by lia.
                  assert (Hquot_exact_z :
                    n = z * (n ÷ z)).
                  {
                    pose proof (proj2 (Z.rem_divide n z ltac:(lia)) Hz_div_n) as Hrem_nz.
                    exact (proj2 (Z.quot_exact n z ltac:(lia)) Hrem_nz).
                  }
                  assert (Hq_pos : 0 < n ÷ z) by (apply Z.quot_str_pos; lia).
                  assert (Hq_le : n ÷ z <= n ÷ i) by (apply Z.quot_le_compat_l; lia).
                  assert (Hq_lt_i : n ÷ z < i) by lia.
                  assert (Hq_ge2 : 2 <= n ÷ z).
                  {
                    assert (n ÷ z <> 1) by (intro Hq1; rewrite Hq1 in Hquot_exact_z; lia).
                    lia.
                  }
                  apply (Hnosmall (n ÷ z)); try lia.
                  rewrite Hquot_exact_z at 1.
                  apply Z.rem_mul; lia.
            }
            destruct Hz_eq as [Hz1 | Hzn].
            * left. apply Nat2Z.inj. subst z. lia.
            * right. apply Nat2Z.inj. subst z. rewrite Z2Nat.id by lia. exact Hzn.
      }
      unfold problem_25_spec.
      split.
      * apply Hsorted_snoc; assumption.
      * split.
        -- unfold zprod in *.
           rewrite fold_right_app.
           simpl.
           replace (n * 1) with n by lia.
           assert (Hfold_acc :
             forall l acc,
               fold_right Z.mul acc l = fold_right Z.mul 1 l * acc).
           {
             intros l acc.
             induction l as [|a l IH]; simpl.
             ++ destruct acc; reflexivity.
             ++ rewrite IH. ring.
           }
           rewrite (Hfold_acc factors n).
           exact Hprod.
        -- rewrite Forall_app. split.
           ++ exact Hprimes.
           ++ simpl. constructor; [exact Hzprime_n|constructor].
Qed.
