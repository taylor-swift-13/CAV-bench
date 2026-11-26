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
From SimpleC.EE.CAV.proof_20260625_14583225526_p150_x_or_y Require Import p150_x_or_y_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p150_x_or_y.
Local Open Scope sac.

Lemma proof_of_p150_x_or_y_safety_wit_9 : p150_x_or_y_safety_wit_9.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (HiSq : i * i <= n_pre).
    {
      destruct (Z_lt_ge_dec n_pre (i * i)) as [Hlt | Hge].
      - assert (0 <= n_pre) by lia.
        assert (0 < i) by lia.
        pose proof (Z.quot_lt_upper_bound n_pre i i H12 H13 Hlt).
        lia.
      - lia.
    }
    assert (i + 1 <= n_pre) by nia.
    lia.
  - dump_pre_spatial.
    lia.
Qed.

Lemma proof_of_p150_x_or_y_safety_wit_10 : p150_x_or_y_safety_wit_10.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (HiSq : i * i <= n_pre).
    {
      destruct (Z_lt_ge_dec n_pre (i * i)) as [Hlt | Hge].
      - assert (0 <= n_pre) by lia.
        assert (0 < i) by lia.
        pose proof (Z.quot_lt_upper_bound n_pre i i H12 H13 Hlt).
        lia.
      - lia.
    }
    assert (i + 1 <= n_pre) by nia.
    lia.
  - dump_pre_spatial.
    lia.
Qed.

Lemma proof_of_p150_x_or_y_entail_wit_1 : p150_x_or_y_entail_wit_1.
Proof. pre_process. Qed.

Lemma proof_of_p150_x_or_y_entail_wit_2_1 : p150_x_or_y_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - repeat split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (i * i <= n_pre).
      {
        destruct (Z_lt_ge_dec n_pre (i * i)) as [Hlt | Hge].
        - assert (0 <= n_pre) by lia.
          assert (0 < i) by lia.
          pose proof (Z.quot_lt_upper_bound n_pre i i H12 H13 Hlt).
          lia.
        - lia.
      }
      nia.
    + dump_pre_spatial.
      intros Hnz.
      contradiction.
    + dump_pre_spatial.
      intros _.
      exists i.
      lia.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial. exact H11.
Qed.

Lemma proof_of_p150_x_or_y_entail_wit_2_2 : p150_x_or_y_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - repeat split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (i * i <= n_pre).
      {
        destruct (Z_lt_ge_dec n_pre (i * i)) as [Hlt | Hge].
        - assert (0 <= n_pre) by lia.
          assert (0 < i) by lia.
          pose proof (Z.quot_lt_upper_bound n_pre i i H12 H13 Hlt).
          lia.
        - lia.
      }
      nia.
    + dump_pre_spatial.
      intros Hnz k Hk.
      destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
      * apply (H3 Hnz). lia.
      * assert (k = i) by lia.
        subst k.
        exact H.
    + dump_pre_spatial.
      intros Hisp0.
      destruct (H4 Hisp0) as [k [Hk Hmod]].
      exists k.
      lia.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. exact H6.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial. exact H8.
    + dump_pre_spatial. exact H9.
    + dump_pre_spatial. exact H10.
    + dump_pre_spatial. exact H11.
Qed.

Lemma proof_of_p150_x_or_y_return_wit_1 : p150_x_or_y_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold problem_150_spec.
    split.
    + intro Hprime.
      exfalso.
      destruct (H3 H11) as [d [[Hdlo Hdlt] Hdmod]].
      assert (Hddiv : (d | n_pre)).
      { apply Z.rem_divide; [lia | exact Hdmod]. }
      pose proof (Znumtheory.prime_divisors _ Hprime _ Hddiv) as Hcases.
      lia.
    + intros _.
      reflexivity.
Qed.

Lemma proof_of_p150_x_or_y_return_wit_2 : p150_x_or_y_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - dump_pre_spatial.
    unfold problem_150_spec.
    split.
    + intros _.
      reflexivity.
    + intro Hnprime.
      exfalso.
      assert (Hnodiv : forall k : Z, 2 <= k -> k < i -> Z.rem n_pre k <> 0).
      {
        intros k Hk1 Hk2.
        change (Z.rem n_pre k <> 0).
        apply (H2 H11).
        lia.
      }
      assert (1 < n_pre) by lia.
      destruct (Znumtheory.not_prime_divide _ H12 Hnprime) as [d [HdRange Hddiv]].
      destruct (Z_lt_ge_dec d i) as [Hdlt | Hdge].
      * pose proof (Hnodiv d) as Hnz.
        specialize (Hnz ltac:(lia) Hdlt).
        apply Hnz.
        apply Z.rem_divide; [lia | exact Hddiv].
      * destruct Hddiv as [q Heq].
        assert (2 <= q) by nia.
        assert (q < i).
        {
          assert (i * q <= n_pre) by nia.
          pose proof (Z.quot_le_lower_bound n_pre i q) as Hqbound.
          assert (0 < i) by lia.
          specialize (Hqbound H15 H14).
          lia.
        }
        pose proof (Hnodiv q H13 H14) as Hnz.
        apply Hnz.
        apply Z.rem_divide; [lia |].
        exists d.
        nia.
Qed.
