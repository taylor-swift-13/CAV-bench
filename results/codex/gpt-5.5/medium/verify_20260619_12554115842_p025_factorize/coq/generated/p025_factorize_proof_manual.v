Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
Require Import Coq.ZArith.Znumtheory.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260619_12554115842_p025_factorize Require Import p025_factorize_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p025_factorize.
Local Open Scope sac.

Lemma proof_of_p025_factorize_entail_wit_1 : p025_factorize_entail_wit_1.
Proof.
  pre_process.
  Exists nil.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 n_pre).
  change (@nil Z) with (@nil Z).
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - rewrite Zlength_nil.
    rewrite H1.
    cancel ((&((retval)  # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval_2).
    cancel ((&((retval)  # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.undef_seg retval_2 0 n0).
  - split_pures; dump_pre_spatial; try lia; auto.
    + rewrite Zlength_nil. lia.
    + rewrite Zlength_nil. lia.
    + rewrite H1.
      unfold factorize_loop_state, problem_25_pre, zprod, no_small_factor.
      simpl.
      repeat split; simpl; try lia; try constructor.
      destruct n0; reflexivity.
Qed.

Lemma proof_of_p025_factorize_entail_wit_2_1 : p025_factorize_entail_wit_2_1.
Proof.
  pre_process.
  Exists (factors_2 ++ i :: nil).
  split_pure_spatial.
  - rewrite Zlength_app.
    rewrite Zlength_cons, Zlength_nil.
    change (Z.succ 0) with 1.
    replace (Zlength factors_2 + (1 + 0)) with (Zlength factors_2 + 1) by lia.
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> (Zlength factors_2 + 1)).
    cancel (IntArray.seg data 0 (Zlength factors_2 + 1) (factors_2 ++ i :: nil)).
    cancel (IntArray.undef_seg data (Zlength factors_2 + 1) n0).
  - destruct H10 as (Hn_rng & Hi_rng & Hlen_n & Hbound & Hprod & Hsorted & Hprime &
                    Hle_i & Hle_n & Hnosmall).
    assert (Hi_pos : 0 < i) by lia.
    assert (Hn_exact : n = i * (n ÷ i)).
    { pose proof (Z.quot_rem n i ltac:(lia)) as Hqr. lia. }
    assert (Hquot_rng : 2 <= n ÷ i <= n0).
    { split; [lia|nia]. }
    assert (Hzlen_snoc : Zlength (factors_2 ++ i :: nil) = Zlength factors_2 + 1).
    { rewrite Zlength_app, Zlength_cons, Zlength_nil; lia. }
    assert (Hlen_next : Zlength (factors_2 ++ i :: nil) + n ÷ i <= n0).
    { rewrite Hzlen_snoc. assert (n ÷ i <= n - 1) by nia. lia. }
    assert (Hzprod_snoc : zprod (factors_2 ++ i :: nil) = zprod factors_2 * i).
    {
      clear H8 H9 Hlen_n Hbound Hprod Hsorted Hprime Hle_i Hle_n
            Hzlen_snoc Hlen_next.
      unfold zprod.
      induction factors_2 as [|a l IH]; simpl;
        [ destruct i; simpl; lia | rewrite IH; apply Z.mul_assoc ].
    }
    assert (Hi_prime : zprime i).
    {
      unfold zprime, IsPrime.
      split.
      - apply Nat2Z.inj_lt.
        rewrite Z2Nat.id by lia. lia.
      - intros d Hd.
        destruct d as [|d'].
        { simpl in Hd.
          apply (f_equal Z.of_nat) in Hd.
          simpl in Hd.
          rewrite Z2Nat.id in Hd by lia.
          lia. }
        destruct d' as [|d''].
        { left. reflexivity. }
        set (dz := Z.of_nat (S (S d''))).
        assert (Hdz_ge : 2 <= dz) by lia.
        assert (Hdz_pos : 0 < dz) by lia.
        assert (Hdz_div_i : (dz | i)).
        {
          apply Nat.Div0.mod_divides in Hd.
          destruct Hd as [c Hc].
          exists (Z.of_nat c).
          unfold dz.
          rewrite <- Nat2Z.inj_mul.
          rewrite Nat.mul_comm.
          rewrite <- Hc.
          rewrite Z2Nat.id by lia.
          reflexivity.
        }
        assert (Hdz_le_i : dz <= i).
        { apply Z.divide_pos_le; try lia. exact Hdz_div_i. }
        destruct (Z.eq_dec dz i) as [Heq|Hneq].
        + right.
          apply Nat2Z.inj.
          rewrite Z2Nat.id by lia.
          exact Heq.
        + exfalso.
          assert (Hdz_lt_i : dz < i) by lia.
          assert (Hdz_div_n : (dz | n)).
          { rewrite Hn_exact. apply Z.divide_mul_l. exact Hdz_div_i. }
          apply Z.rem_divide in Hdz_div_n; try lia.
          specialize (Hnosmall dz ltac:(lia)).
          contradiction.
    }
    assert (Hbound_snoc : Forall (fun x : Z => 2 <= x <= n0) (factors_2 ++ i :: nil)).
    { apply Forall_app. split; [exact Hbound|constructor; [lia|constructor]]. }
    assert (Hprime_snoc : Forall zprime (factors_2 ++ i :: nil)).
    { apply Forall_app. split; [exact Hprime|constructor; [exact Hi_prime|constructor]]. }
    assert (Hle_i_snoc : Forall (fun x : Z => x <= i - 1 + 1) (factors_2 ++ i :: nil)).
    { replace (i - 1 + 1) with i by lia.
      apply Forall_app. split; [exact Hle_i|constructor; [lia|constructor]]. }
    assert (Hle_n_snoc : Forall (fun x : Z => x <= n ÷ i) (factors_2 ++ i :: nil)).
    { apply Forall_app. split.
      - apply Forall_forall. intros x Hin.
        rewrite Forall_forall in Hle_i.
        specialize (Hle_i x Hin). lia.
      - constructor; [exact H0|constructor]. }
    assert (Hsorted_snoc : Sorted.Sorted Z.le (factors_2 ++ i :: nil)).
    {
      clear H8 H9 Hlen_n Hbound Hprod Hprime Hle_n Hnosmall
            Hzlen_snoc Hlen_next Hzprod_snoc Hbound_snoc Hprime_snoc
            Hle_i_snoc Hle_n_snoc.
      revert Hle_i.
      induction Hsorted as [|a l Hs IH Hhd]; intros Hle.
      - simpl. constructor; [constructor|constructor].
      - inversion Hle as [|? ? Ha Htail]; subst.
        simpl. constructor.
        + apply IH. exact Htail.
        + destruct l as [|b l'].
          * constructor. exact Ha.
          * inversion Hhd; subst. constructor. assumption.
    }
    split_pures; dump_pre_spatial; auto; try lia.
    unfold factorize_loop_state.
    repeat split; auto; try lia.
    replace (i - 1 + 1) with i by lia.
    unfold no_small_factor in *.
    intros d Hd Hrem.
    specialize (Hnosmall d Hd).
    apply Hnosmall.
    assert (Hd_div_q : (d | n ÷ i)).
    { apply Z.rem_divide; lia. }
    assert (Hd_div_n : (d | n)).
    { rewrite Hn_exact. apply Z.divide_mul_r. exact Hd_div_q. }
    apply Z.rem_divide in Hd_div_n; lia.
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
  - destruct H10 as (Hn_rng & Hi_rng & Hlen_n & Hbound & Hprod & Hsorted & Hprime &
                    Hle_i & Hle_n & Hnosmall).
    assert (Hi_pos : 0 < i) by lia.
    assert (Hi_succ_bound : i + 1 <= n0).
    {
      pose proof (Z.quot_rem n i ltac:(lia)) as Hqr.
      pose proof (Z.rem_bound_pos n i ltac:(lia) ltac:(lia)) as Hrng.
      nia.
    }
    assert (Hle_i_succ : Forall (fun x : Z => x <= i + 1) factors_2).
    {
      apply Forall_forall. intros x Hin.
      rewrite Forall_forall in Hle_i.
      specialize (Hle_i x Hin). lia.
    }
    split_pures; dump_pre_spatial; auto; try lia.
    unfold factorize_loop_state.
    repeat split; auto; try lia.
    unfold no_small_factor in *.
    intros d Hd.
    assert (Hcase : d < i \/ d = i) by lia.
    destruct Hcase as [Hdlt|Heq].
    + apply Hnosmall. lia.
    + subst d. exact H.
Qed.

Lemma proof_of_p025_factorize_entail_wit_3 : p025_factorize_entail_wit_3.
Proof.
  pre_process.
  Exists (Zlength (factors_2 ++ n :: nil)) factors_2 (factors_2 ++ n :: nil).
  split_pure_spatial.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil.
    change (Z.succ 0) with 1.
    replace (Zlength factors_2 + (1 + 0)) with (Zlength factors_2 + 1) by lia.
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> (Zlength factors_2 + 1)).
    cancel (IntArray.seg data 0 (Zlength factors_2 + 1) (factors_2 ++ n :: nil)).
    cancel (IntArray.undef_seg data (Zlength factors_2 + 1) n0).
  - destruct H9 as (Hn_rng & Hi_rng & Hlen_n & Hbound & Hprod & Hsorted & Hprime &
                   Hle_i & Hle_n & Hnosmall).
    assert (Hzlen_snoc : Zlength (factors_2 ++ n :: nil) = Zlength factors_2 + 1).
    { rewrite Zlength_app, Zlength_cons, Zlength_nil; lia. }
    assert (Hzprod_snoc : zprod (factors_2 ++ n :: nil) = zprod factors_2 * n).
    {
      clear H7 H8 Hlen_n Hbound Hprod Hsorted Hprime Hle_i Hle_n Hnosmall Hzlen_snoc.
      unfold zprod.
      induction factors_2 as [|a l IH]; simpl;
        [ destruct n; simpl; lia | rewrite IH; apply Z.mul_assoc ].
    }
    assert (Hsorted_snoc : Sorted.Sorted Z.le (factors_2 ++ n :: nil)).
    {
      clear H7 H8 Hlen_n Hbound Hprod Hprime Hle_i Hnosmall Hzlen_snoc Hzprod_snoc.
      revert Hle_n.
      induction Hsorted as [|a l Hs IH Hhd]; intros Hle.
      - simpl. constructor; [constructor|constructor].
      - inversion Hle as [|? ? Ha Htail]; subst.
        simpl. constructor.
        + apply IH. exact Htail.
        + destruct l as [|b l'].
          * constructor. exact Ha.
          * inversion Hhd; subst. constructor. assumption.
    }
    assert (Hn_prime : zprime n).
    {
      unfold zprime, IsPrime.
      split.
      - apply Nat2Z.inj_lt.
        rewrite Z2Nat.id by lia. lia.
      - intros d Hd.
        destruct d as [|d'].
        { simpl in Hd.
          apply (f_equal Z.of_nat) in Hd.
          simpl in Hd.
          rewrite Z2Nat.id in Hd by lia.
          lia. }
        destruct d' as [|d''].
        { left. reflexivity. }
        set (dz := Z.of_nat (S (S d''))).
        assert (Hdz_ge : 2 <= dz) by lia.
        assert (Hdz_pos : 0 < dz) by lia.
        apply Nat.Div0.mod_divides in Hd.
        destruct Hd as [c Hc].
        set (cz := Z.of_nat c).
        assert (Hfac : n = dz * cz).
        {
          unfold dz, cz.
          rewrite <- Nat2Z.inj_mul.
          rewrite <- Hc.
          rewrite Z2Nat.id by lia.
          reflexivity.
        }
        assert (Hdz_le_n : dz <= n).
        {
          rewrite Hfac.
          assert (1 <= cz) by (destruct c; unfold cz in *; simpl in *; lia).
          nia.
        }
        destruct (Z.eq_dec dz n) as [Heq|Hneq].
        + right. apply Nat2Z.inj. rewrite Z2Nat.id by lia. exact Heq.
        + exfalso.
          assert (Hdz_lt_n : dz < n) by lia.
          assert (Hcz_ge : 2 <= cz).
          {
            destruct c as [|c'].
            - unfold cz in *. simpl in *. lia.
            - destruct c' as [|c''].
              + unfold cz in *. simpl in *. lia.
              + unfold cz in *. simpl. lia.
          }
          assert (Hsmall_factor : dz < i \/ cz < i).
          {
            destruct (Z_lt_dec dz i) as [Hlt|Hge]; [left; exact Hlt|right].
            destruct (Z_lt_dec cz i) as [Hczlt|Hczge]; [exact Hczlt|].
            assert (i <= n ÷ i).
            {
              apply Z.quot_le_lower_bound; try lia.
              rewrite Hfac.
              apply Z.mul_le_mono_nonneg; lia.
            }
            lia.
          }
          destruct Hsmall_factor as [Hdz_lt_i|Hcz_lt_i].
          * assert (Hremn : Z.rem n dz = 0).
            { rewrite Hfac. rewrite Z.mul_comm. apply Z.rem_mul. lia. }
            specialize (Hnosmall dz ltac:(lia)).
            contradiction.
          * assert (Hremn : Z.rem n cz = 0).
            { rewrite Hfac. apply Z.rem_mul. lia. }
            specialize (Hnosmall cz ltac:(lia)).
            contradiction.
    }
    assert (Hprime_snoc : Forall zprime (factors_2 ++ n :: nil)).
    { apply Forall_app. split; [exact Hprime|constructor; [exact Hn_prime|constructor]]. }
    split_pures; dump_pre_spatial; auto; try lia.
    unfold problem_25_spec.
    repeat split; auto.
    rewrite Hzprod_snoc. exact Hprod.
Qed.

Lemma proof_of_p025_factorize_return_wit_1 : p025_factorize_return_wit_1.
Proof.
  pre_process.
  Exists data_2 output_l_2 output_size_2.
  split_pure_spatial.
  - cancel ((&((out)  # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data_2).
    cancel ((&((out)  # "<anonymous struct>" ->ₛ "size")) # Int |-> output_size_2).
    cancel (IntArray.seg data_2 0 output_size_2 output_l_2).
    cancel (IntArray.undef_seg data_2 output_size_2 n0).
  - split_pures; dump_pre_spatial; auto.
Qed.
