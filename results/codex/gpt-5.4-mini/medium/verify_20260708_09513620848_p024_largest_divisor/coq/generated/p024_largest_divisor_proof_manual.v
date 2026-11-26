Require Import Coq.ZArith.ZArith.
Require Import Coq.Arith.Arith.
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
From SimpleC.EE.CAV.verify_20260708_09513620848_p024_largest_divisor Require Import p024_largest_divisor_goal.
From SimpleC.EE.CAV.verify_20260708_09513620848_p024_largest_divisor Require Import p024_largest_divisor_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p024_largest_divisor.
Local Open Scope sac.

Lemma proof_of_largest_divisor_safety_wit_2_split_goal_1 : largest_divisor_safety_wit_2_split_goal_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_largest_divisor_safety_wit_2_split_goal_2 : largest_divisor_safety_wit_2_split_goal_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_largest_divisor_safety_wit_2 : largest_divisor_safety_wit_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_largest_divisor_entail_wit_2_split_goal_1 : largest_divisor_entail_wit_2_split_goal_1.
Proof.
  pre_process.
  dump_pre_spatial.
  split.
  - destruct (Z.eq_dec i 2) as [Hieq | Hineq].
    + rewrite Hieq in PreH1. exact PreH1.
    + apply (PreH5 2); lia.
  - assert (i + 1 - 1 = i) by lia.
    rewrite H. exact PreH1.
Qed.

Lemma proof_of_largest_divisor_entail_wit_2_split_goal_2 : largest_divisor_entail_wit_2_split_goal_2.
Proof.
  pre_process.
  dump_pre_spatial.
  assert (Hsq : 46340 * 46340 = 2147395600) by reflexivity.
  assert (Hneq : i <> 46340).
  { intro Hi.
    subst i.
    rewrite Hsq in PreH2.
    assert (n_pre = 2147395600) by lia.
    subst n_pre.
    rewrite <- Hsq in PreH1.
    assert (Hzero : (46340 * 46340) % 46340 = 0)
      by (vm_compute; reflexivity).
    rewrite Hzero in PreH1. lia.
  }
  lia.
Qed.

Lemma proof_of_largest_divisor_entail_wit_2 : largest_divisor_entail_wit_2.
Proof.
  pre_process.
  entailer!.
  - intros k [Hk1 Hk2].
    assert (k = i \/ k < i) by lia.
    destruct H as [-> | Hlt].
    + exact PreH1.
    + apply PreH5; lia.
  - assert (Hsq : 46340 * 46340 = 2147395600) by reflexivity.
    assert (Hneq : i <> 46340).
    { intro Hi.
      subst i.
      rewrite Hsq in PreH2.
      assert (n_pre = 2147395600) by lia.
      subst n_pre.
      rewrite <- Hsq in PreH1.
      assert (Hzero : (46340 * 46340) % 46340 = 0)
        by (vm_compute; reflexivity).
      rewrite Hzero in PreH1. lia.
    }
    lia.
Qed.

Lemma proof_of_largest_divisor_return_wit_1_split_goal_1 : largest_divisor_return_wit_1_split_goal_1.
Proof.
  pre_process.
  unfold problem_24_spec_z, problem_24_spec.
  cbn.
  split.
  - reflexivity.
  - split.
    + lia.
    + intros j [Hj1 Hj2] Hmod.
      destruct (Nat.leb_spec0 j 1) as [Hjle1 | Hjgt1].
      * lia.
      * assert (2 <= j)%nat by lia.
        assert (Hcmp : Z.of_nat j < i \/ i <= Z.of_nat j) by lia.
        destruct Hcmp as [Hlt | Hge].
        { exfalso.
          apply Nat.mod_divides in Hmod; try lia.
          destruct Hmod as [c Hc].
          assert (HcZ : n_pre = Z.of_nat j * Z.of_nat c).
          { assert (Hc0 : Z.of_nat (Z.to_nat n_pre) = Z.of_nat (j * c)) by (rewrite Hc; reflexivity).
            rewrite Z2Nat.id in Hc0 by lia.
            rewrite Nat2Z.inj_mul in Hc0.
            exact Hc0.
          }
          assert (Hjzmod : Z.rem n_pre (Z.of_nat j) = 0).
          { apply Z.rem_divide; [lia | exists (Z.of_nat c); rewrite HcZ; ring].
          }
          assert (Hjz : (2 <= Z.of_nat j < i)%Z) by lia.
          assert (Hnz : Z.rem n_pre (Z.of_nat j) <> 0).
          { apply (PreH4 (Z.of_nat j)).
            exact Hjz.
          }
          specialize (Hnz Hjzmod). contradiction.
        }
        { apply Nat.mod_divides in Hmod; try lia.
          destruct Hmod as [c Hc].
          assert (2 <= c)%nat.
          { destruct c as [|c].
            - simpl in Hc; lia.
            - destruct c as [|c].
              + simpl in Hc; lia.
              + lia.
          }
          assert (HcZ : n_pre = Z.of_nat j * Z.of_nat c).
          { assert (Hc0 : Z.of_nat (Z.to_nat n_pre) = Z.of_nat (j * c)) by (rewrite Hc; reflexivity).
            rewrite Z2Nat.id in Hc0 by lia.
            rewrite Nat2Z.inj_mul in Hc0.
            exact Hc0.
          }
          assert (Hcz : (2 <= Z.of_nat c < i)%Z) by nia.
          exfalso.
          assert (Hnz : Z.rem n_pre (Z.of_nat c) <> 0).
          { apply (PreH4 (Z.of_nat c)).
            exact Hcz.
          }
          assert (Hzero : Z.rem n_pre (Z.of_nat c) = 0).
          { apply Z.rem_divide; [lia | exists (Z.of_nat j); rewrite HcZ; ring].
          }
          specialize (Hnz Hzero). contradiction.
        }
Qed.

Lemma proof_of_largest_divisor_return_wit_1 : largest_divisor_return_wit_1.
Proof.
  left.
  split.
  - exact proof_of_largest_divisor_return_wit_1_split_goal_1.
  - entailer!.
Qed.

Lemma proof_of_largest_divisor_return_wit_2_split_goal_1 : largest_divisor_return_wit_2_split_goal_1.
Proof.
  pre_process.
  unfold problem_24_spec_z, problem_24_spec.
  cbn.
  split.
  - rewrite Z2Nat.inj_mod; try lia.
    rewrite Z.quot_div_exact by lia.
    apply Nat.Lcm0.mod_divides.
    exists (Z.to_nat i).
    rewrite Z2Nat.inj_mul; try lia.
    rewrite Nat.mul_comm.
    reflexivity.
  - split.
    + rewrite Z2Nat.inj_lt; try lia.
      apply Znumtheory.Zdivide_Zdiv_lt_pos; try lia.
      apply Z.mod_divide.
      lia.
    + intros j [Hj1 Hj2] Hmod.
      assert (2 <= j) by lia.
      assert (j < Z.to_nat (n_pre / i) \/ Z.to_nat (n_pre / i) <= j) by lia.
      destruct H as [Hlt | Hge].
      * exfalso.
        apply (PreH4 (Z.of_nat j)).
        -- lia.
        -- lia.
        -- rewrite Z2Nat.inj_mod in Hmod; try lia.
           exact Hmod.
      * apply Nat.Lcm0.mod_divides in Hmod.
        destruct Hmod as [c Hc].
        assert (2 <= c).
        { destruct c as [|c].
          - simpl in Hc; lia.
          - destruct c as [|c].
            + simpl in Hc; lia.
            + lia.
        }
        assert (c < Z.to_nat (n_pre / i)).
        { apply (Nat.mul_lt_mono_pos_l j c (Z.to_nat (n_pre / i))).
          - lia.
          - rewrite Hc.
            rewrite <- Z2Nat.inj_mul by lia.
            rewrite Z.quot_div_exact by lia.
            assert (0 < i)%Z by lia.
            assert (0 < n_pre / i)%Z.
            { apply (Znumtheory.Zdivide_Zdiv_lt_pos i n_pre); try lia.
              apply Z.mod_divide.
              lia.
            }
            nia.
        }
        exfalso.
        apply (PreH4 (Z.of_nat c)).
        -- lia.
        -- lia.
        -- rewrite Z2Nat.inj_mod; try lia.
           rewrite Hc.
           rewrite Nat.mul_comm.
           reflexivity.
Qed.

Lemma proof_of_largest_divisor_return_wit_2 : largest_divisor_return_wit_2.
Proof.
  left.
  exact proof_of_largest_divisor_return_wit_2_split_goal_1.
Qed.
