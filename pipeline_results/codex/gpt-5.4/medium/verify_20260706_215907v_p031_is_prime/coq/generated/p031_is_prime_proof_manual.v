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
From SimpleC.EE.CAV.verify_20260706_215907v_p031_is_prime Require Import p031_is_prime_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p031_is_prime_safety_wit_8 : p031_is_prime_safety_wit_8.
Proof.
  left.
  pre_process.
  prop_apply (valid_store_int64 (&( "n" )) n_pre).
  Intros.
  prop_apply (valid_store_int64 (&( "i" )) i).
  Intros.
  entailer!.
  destruct H as [[_ Hnmax] _].
  assert (0 < i) by lia.
  assert (0 <= Z.rem n_pre i < i) by (apply Z.rem_bound_pos; lia).
  assert (n_pre = i * (n_pre ÷ i) + Z.rem n_pre i) by (apply Z.quot_rem; lia).
  assert (i * i < n_pre).
  {
    rewrite H2.
    assert (i * i <= i * (n_pre ÷ i)).
    {
      apply Z.mul_le_mono_nonneg_l; lia.
    }
    lia.
  }
  assert (Hineq : i + 1 <= n_pre) by nia.
  eapply Z.le_trans; eauto.
Qed.

Lemma proof_of_p031_is_prime_entail_wit_2 : p031_is_prime_entail_wit_2.
Proof.
  left.
  pre_process.
  entailer!.
  intros d Hd.
  destruct Hd as [Hd_low Hd_hi].
  assert (d < i \/ d = i) by lia.
  destruct H as [Hd_lt | ->].
  - apply PreH5; lia.
  - exact PreH1.
Qed.

Lemma proof_of_p031_is_prime_entail_wit_3 : p031_is_prime_entail_wit_3.
Proof.
  left.
  pre_process.
  entailer!.
  intros d Hd.
  destruct Hd as [Hd_low Hd_hi].
  destruct (Z.eq_dec (Z.rem n_pre d) 0) as [Hremd | Hremd].
  - destruct (Z_lt_ge_dec d i) as [Hd_lt | Hd_ge].
    + exfalso.
      apply (PreH4 d); lia.
    + assert (Hqpos : 0 < n_pre ÷ d).
      {
        apply Z.quot_str_pos; lia.
      }
      assert (Hd_nonzero : d <> 0) by lia.
      assert (Hqle : n_pre ÷ d <= n_pre ÷ i).
      {
        apply Z.quot_le_compat_l; lia.
      }
      assert (Hqlt : n_pre ÷ d < i) by lia.
      assert (Hdiv_eq : n_pre = d * (n_pre ÷ d)).
      {
        apply (proj2 (Z.quot_exact n_pre d Hd_nonzero)).
        exact Hremd.
      }
      assert (Hqge2 : 2 <= n_pre ÷ d).
      {
        assert ((n_pre ÷ d) <> 1).
        {
          intro Hq1.
          rewrite Hq1 in Hdiv_eq.
          lia.
        }
        lia.
      }
      assert (Hd_as_quot : d = n_pre ÷ (n_pre ÷ d)).
      {
        apply Z.quot_unique_exact; lia.
      }
      assert (Hqnonzero : n_pre ÷ d <> 0) by lia.
      assert (Hrem_q : Z.rem n_pre (n_pre ÷ d) = 0).
      {
        apply (proj1 (Z.quot_exact n_pre (n_pre ÷ d) Hqnonzero)).
        rewrite Z.mul_comm.
        rewrite <- Hd_as_quot.
        exact Hdiv_eq.
      }
      assert (Hcontra : Z.rem n_pre (n_pre ÷ d) <> 0).
      {
        apply PreH4; lia.
      }
      contradiction.
  - exact Hremd.
Qed.

Lemma proof_of_p031_is_prime_return_wit_2 : p031_is_prime_return_wit_2.
Proof.
  pre_process.
  Left.
  Right.
  Exists i.
  entailer!.
  assert (0 < i) by lia.
  assert (0 <= Z.rem n_pre i < i) by (apply Z.rem_bound_pos; lia).
  assert (n_pre = i * (n_pre ÷ i) + Z.rem n_pre i) by (apply Z.quot_rem; lia).
  nia.
Qed.
