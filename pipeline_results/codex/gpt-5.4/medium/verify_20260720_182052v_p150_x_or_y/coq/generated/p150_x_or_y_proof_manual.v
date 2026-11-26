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
From SimpleC.EE.CAV.verify_20260720_182052v_p150_x_or_y Require Import p150_x_or_y_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p150_x_or_y.
Local Open Scope sac.

Lemma proof_of_p150_x_or_y_safety_wit_18 : p150_x_or_y_safety_wit_18.
Proof.
  pre_process.
  assert (0 < i) by lia.
  assert (Hrem_abs : Z.abs (Z.rem n_pre i) < i).
  { pose proof (Z.rem_bound_abs n_pre i ltac:(lia)) as Habs.
    assert (Z.abs i = i) by (apply Z.abs_eq; lia).
    lia.
  }
  assert (Hrem_range : - i < Z.rem n_pre i < i).
  { apply Z.abs_lt. exact Hrem_abs. }
  assert (n_pre = i * (n_pre ÷ i) + Z.rem n_pre i) by (apply Z.quot_rem; lia).
  entailer!.
  lia.
Qed.

Lemma proof_of_p150_x_or_y_safety_wit_19 : p150_x_or_y_safety_wit_19.
Proof.
  pre_process.
  assert (0 < i) by lia.
  assert (Hrem_abs : Z.abs (Z.rem n_pre i) < i).
  { pose proof (Z.rem_bound_abs n_pre i ltac:(lia)) as Habs.
    assert (Z.abs i = i) by (apply Z.abs_eq; lia).
    lia.
  }
  assert (Hrem_range : - i < Z.rem n_pre i < i).
  { apply Z.abs_lt. exact Hrem_abs. }
  assert (n_pre = i * (n_pre ÷ i) + Z.rem n_pre i) by (apply Z.quot_rem; lia).
  entailer!.
  lia.
Qed.

Lemma proof_of_p150_x_or_y_safety_wit_20 : p150_x_or_y_safety_wit_20.
Proof.
  pre_process.
  assert (0 < i) by lia.
  assert (Hrem_abs : Z.abs (Z.rem n_pre i) < i).
  { pose proof (Z.rem_bound_abs n_pre i ltac:(lia)) as Habs.
    assert (Z.abs i = i) by (apply Z.abs_eq; lia).
    lia.
  }
  assert (Hrem_range : - i < Z.rem n_pre i < i).
  { apply Z.abs_lt. exact Hrem_abs. }
  assert (n_pre = i * (n_pre ÷ i) + Z.rem n_pre i) by (apply Z.quot_rem; lia).
  entailer!.
  lia.
Qed.

Lemma proof_of_p150_x_or_y_safety_wit_21 : p150_x_or_y_safety_wit_21.
Proof.
  pre_process.
  assert (0 < i) by lia.
  assert (Hrem_abs : Z.abs (Z.rem n_pre i) < i).
  { pose proof (Z.rem_bound_abs n_pre i ltac:(lia)) as Habs.
    assert (Z.abs i = i) by (apply Z.abs_eq; lia).
    lia.
  }
  assert (Hrem_range : - i < Z.rem n_pre i < i).
  { apply Z.abs_lt. exact Hrem_abs. }
  assert (n_pre = i * (n_pre ÷ i) + Z.rem n_pre i) by (apply Z.quot_rem; lia).
  entailer!.
  lia.
Qed.

Lemma proof_of_p150_x_or_y_safety_wit_22 : p150_x_or_y_safety_wit_22.
Proof.
  pre_process.
  assert (0 < i) by lia.
  assert (Hrem_abs : Z.abs (Z.rem n_pre i) < i).
  { pose proof (Z.rem_bound_abs n_pre i ltac:(lia)) as Habs.
    assert (Z.abs i = i) by (apply Z.abs_eq; lia).
    lia.
  }
  assert (Hrem_range : - i < Z.rem n_pre i < i).
  { apply Z.abs_lt. exact Hrem_abs. }
  assert (n_pre = i * (n_pre ÷ i) + Z.rem n_pre i) by (apply Z.quot_rem; lia).
  entailer!.
  lia.
Qed.

Lemma proof_of_p150_x_or_y_safety_wit_23 : p150_x_or_y_safety_wit_23.
Proof.
  pre_process.
  assert (0 < i) by lia.
  assert (Hrem_abs : Z.abs (Z.rem n_pre i) < i).
  { pose proof (Z.rem_bound_abs n_pre i ltac:(lia)) as Habs.
    assert (Z.abs i = i) by (apply Z.abs_eq; lia).
    lia.
  }
  assert (Hrem_range : - i < Z.rem n_pre i < i).
  { apply Z.abs_lt. exact Hrem_abs. }
  assert (n_pre = i * (n_pre ÷ i) + Z.rem n_pre i) by (apply Z.quot_rem; lia).
  entailer!.
  lia.
Qed.

Lemma proof_of_p150_x_or_y_entail_wit_2_2 : p150_x_or_y_entail_wit_2_2.
Proof.
  pre_process.
  right.
  left.
  Exists d_3.
  entailer!.
  lia.
Qed.

Lemma proof_of_p150_x_or_y_entail_wit_2_6 : p150_x_or_y_entail_wit_2_6.
Proof.
  pre_process.
  left.
  entailer!.
  intros d Hd.
  destruct Hd as [Hd2 Hdlt].
  destruct (Z.eq_dec d i).
  - subst d. auto.
  - match goal with
    | H : forall d : Z, ((2 <= d /\ d < i) -> n_pre mod d <> 0) |- _ =>
        apply H; lia
    end.
Qed.

Lemma proof_of_p150_x_or_y_entail_wit_5 : p150_x_or_y_entail_wit_5.
Proof.
  pre_process.
  unfold IsPrime.
  split.
  - lia.
  - intros d Hd.
    destruct Hd as [Hd2 Hdlt].
    destruct (Z_lt_ge_dec d i).
    + match goal with
      | H : forall d : Z, ((2 <= d /\ d < i) -> Z.rem n_pre d <> 0) |- _ =>
          apply H; lia
      end.
    + assert (Hi_pos : 0 < i) by lia.
      assert (Hd_pos : 0 < d) by lia.
      destruct (Z.eq_dec (Z.rem n_pre d) 0) as [Hmod_d_zero|Hmod_d_nz].
      * assert (Hq_nonneg : 0 <= n_pre ÷ d).
        { apply Z.quot_pos; lia. }
        assert (Hdiv_exact_d : n_pre = d * (n_pre ÷ d)).
        { pose proof (Z.quot_rem n_pre d ltac:(lia)) as Hqr. lia. }
        assert (Hq_ge_2 : 2 <= n_pre ÷ d).
        { lia. }
        assert (Hn_lt_i_mul_d : n_pre < i * d).
        {
          assert (0 <= Z.rem n_pre i < i) by (apply Z.rem_bound_pos; lia).
          assert (n_pre = i * (n_pre ÷ i) + Z.rem n_pre i) by (apply Z.quot_rem; lia).
          lia.
        }
        assert (Hq_lt_i : n_pre ÷ d < i).
        { apply Z.quot_lt_upper_bound; lia. }
        assert (Hq_divides : Z.rem n_pre (n_pre ÷ d) = 0).
        {
          rewrite Hdiv_exact_d at 1.
          rewrite Z.mul_comm.
          apply Z.rem_mul.
          lia.
        }
        match goal with
        | H : forall d0 : Z, ((2 <= d0 /\ d0 < i) -> Z.rem n_pre d0 <> 0) |- _ =>
            specialize (H (n_pre ÷ d));
            assert (2 <= n_pre ÷ d /\ n_pre ÷ d < i) by lia;
            specialize (H H0);
            rewrite Hq_divides in H;
            contradiction
        end
      * exact Hmod_d_nz.
Qed.

Lemma proof_of_p150_x_or_y_entail_wit_6_1 : p150_x_or_y_entail_wit_6_1.
Proof.
  pre_process.
  unfold NotPrime, IsPrime.
  intro Hprime.
  destruct Hprime as [Hlb _].
  lia.
Qed.

Lemma proof_of_p150_x_or_y_entail_wit_6_2 : p150_x_or_y_entail_wit_6_2.
Proof.
  pre_process.
  unfold NotPrime, IsPrime.
  intro Hprime.
  destruct Hprime as [_ Hnodiv].
  specialize (Hnodiv d).
  assert (2 <= d < n_pre) by lia.
  specialize (Hnodiv H).
  lia.
Qed.
