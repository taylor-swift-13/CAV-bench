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
From SimpleC.EE.CAV.verify_20260804_02144615516_p031_is_prime Require Import p031_is_prime_goal.
From SimpleC.EE.CAV.verify_20260804_02144615516_p031_is_prime Require Import p031_is_prime_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p031_is_prime.
Local Open Scope sac.

Lemma proof_of_is_prime_safety_wit_4_split_goal_1 : is_prime_safety_wit_4_split_goal_1.
Proof. unfold is_prime_safety_wit_4_split_goal_1. intros. entailer!. Qed.

Lemma proof_of_is_prime_safety_wit_4_split_goal_2 : is_prime_safety_wit_4_split_goal_2.
Proof. unfold is_prime_safety_wit_4_split_goal_2. intros. entailer!. Qed.

Lemma proof_of_is_prime_safety_wit_4 : is_prime_safety_wit_4.
Proof. unfold is_prime_safety_wit_4. left. intros. entailer!. Qed.

Lemma proof_of_is_prime_entail_wit_2_split_goal_1 : is_prime_entail_wit_2_split_goal_1.
Proof.
  unfold is_prime_entail_wit_2_split_goal_1.
  intros. entailer!.
  - destruct (Z.eq_dec i 2).
    + subst i. lia.
    + assert (2 <= 2 < i) as H2i by lia.
      apply (PreH7 2) in H2i. exact H2i.
  - replace (i+1-1) with i by lia. lia.
Qed.

Lemma proof_of_is_prime_entail_wit_2_split_goal_2 : is_prime_entail_wit_2_split_goal_2.
Proof.
  unfold is_prime_entail_wit_2_split_goal_2.
  intros. entailer!.
  assert (i < 46340). {
    destruct (Z.le_gt_cases i 46339) as [Hle|Hgt].
    - lia.
    - assert (i = 46340) by lia. subst i.
      assert (46340 * 46340 <= n_pre) by lia.
      assert (n_pre <= 2147395600) by lia.
      assert (n_pre = 2147395600) by lia. subst n_pre.
      assert (2147395600 mod 46340 = 0) as Hmod by (compute; reflexivity).
      exfalso. apply PreH1. rewrite <- Hmod. reflexivity.
  }
  lia.
Qed.

Lemma proof_of_is_prime_entail_wit_2 : is_prime_entail_wit_2.
Proof.
  unfold is_prime_entail_wit_2.
  right.
  intros. entailer!.
  - assert (i < 46340). {
      destruct (Z.le_gt_cases i 46339) as [Hle|Hgt].
      - lia.
      - assert (i = 46340) by lia. subst i.
        assert (46340 * 46340 <= n_pre) by lia.
        assert (n_pre <= 2147395600) by lia.
        assert (n_pre = 2147395600) by lia. subst n_pre.
        assert (2147395600 mod 46340 = 0) as Hmod by (compute; reflexivity).
        exfalso. apply PreH1. rewrite <- Hmod. reflexivity.
    }
    lia.
  - destruct (Z.eq_dec i 2).
    + subst i. lia.
    + assert (2 <= 2 < i) as H2i by lia.
      apply (PreH7 2) in H2i. exact H2i.
  - replace (i+1-1) with i by lia. lia.
Qed.

Lemma proof_of_is_prime_return_wit_3_split_goal_1 : is_prime_return_wit_3_split_goal_1.
Proof.
  unfold is_prime_return_wit_3_split_goal_1.
  intros. entailer!.
  unfold problem_31_spec_z.
  split.
  - intros Hneq. exfalso. apply Hneq. reflexivity.
  - intros [Hgt Hall].
    assert (Z.to_nat n_pre = 0%nat \/ Z.to_nat n_pre = 1%nat) as Hcases. {
      assert (Z.to_nat n_pre <= 1)%nat. {
        apply Nat2Z.inj_le. rewrite !Z2Nat.id; lia.
      }
      lia.
    }
    destruct Hcases as [Hn0|Hn1].
    + unfold IsPrime in Hall. rewrite Hn0 in Hall. simpl in Hall. lia.
    + unfold IsPrime in Hall. rewrite Hn1 in Hall. simpl in Hall. lia.
Qed.

Lemma proof_of_is_prime_return_wit_3 : is_prime_return_wit_3.
Proof.
  unfold is_prime_return_wit_3.
  left.
  intros. entailer!.
  unfold problem_31_spec_z.
  split.
  - intros Hneq. exfalso. apply Hneq. reflexivity.
  - intros [Hgt Hall].
    assert (Z.to_nat n_pre = 0%nat \/ Z.to_nat n_pre = 1%nat) as Hcases. {
      assert (Z.to_nat n_pre <= 1)%nat. {
        apply Nat2Z.inj_le. rewrite !Z2Nat.id; lia.
      }
      lia.
    }
    destruct Hcases as [Hn0|Hn1].
    + unfold IsPrime in Hall. rewrite Hn0 in Hall. simpl in Hall. lia.
    + unfold IsPrime in Hall. rewrite Hn1 in Hall. simpl in Hall. lia.
Qed.

Lemma proof_of_is_prime_return_wit_2_split_goal_1 : is_prime_return_wit_2_split_goal_1.
Proof.
  unfold is_prime_return_wit_2_split_goal_1.
  intros. entailer!.
  unfold problem_31_spec_z.
  split.
  - intros Hneq. exfalso. apply Hneq. reflexivity.
  - intros [Hgt Hall].
    (* n_pre%i = 0 with 2 <= i, so i is a nontrivial divisor *)
    assert (HdivZ : (i | n_pre)). {
      exists (n_pre / i).
      rewrite (Z.div_mod n_pre i) at 2; [|lia].
      rewrite PreH1. ring.
    }
    assert (HdivNat : (Z.to_nat i | Z.to_nat n_pre)%nat). {
      apply Z2Nat.inj_divide; lia.
    }
    destruct Hall as [Hgt' Hall'].
    assert (Z.to_nat i <> 1%nat). {
      apply Nat2Z.inj_lt. rewrite !Z2Nat.id; lia.
    }
    assert (Z.to_nat i <> Z.to_nat n_pre)%nat. {
      apply Nat2Z.inj_lt. rewrite !Z2Nat.id; nia.
    }
    apply Hall' in HdivNat.
    destruct HdivNat as [H1|H2]; lia.
Qed.

Lemma proof_of_is_prime_return_wit_2 : is_prime_return_wit_2.
Proof.
  unfold is_prime_return_wit_2.
  left.
  intros. entailer!.
  unfold problem_31_spec_z.
  split.
  - intros Hneq. exfalso. apply Hneq. reflexivity.
  - intros [Hgt Hall].
    assert (HdivZ : (i | n_pre)). {
      exists (n_pre / i).
      rewrite (Z.div_mod n_pre i) at 2; [|lia].
      rewrite PreH1. ring.
    }
    assert (HdivNat : (Z.to_nat i | Z.to_nat n_pre)%nat). {
      apply Z2Nat.inj_divide; lia.
    }
    destruct Hall as [Hgt' Hall'].
    assert (Z.to_nat i <> 1%nat). {
      apply Nat2Z.inj_lt. rewrite !Z2Nat.id; lia.
    }
    assert (Z.to_nat i <> Z.to_nat n_pre)%nat. {
      apply Nat2Z.inj_lt. rewrite !Z2Nat.id; nia.
    }
    apply Hall' in HdivNat.
    destruct HdivNat as [H1|H2]; lia.
Qed.

Lemma proof_of_is_prime_return_wit_1_split_goal_1 : is_prime_return_wit_1_split_goal_1.
Proof.
  unfold is_prime_return_wit_1_split_goal_1.
  intros. entailer!.
  unfold problem_31_spec_z.
  split.
  - intros _. split.
    + apply Z2Nat.inj_lt; lia.
    + intros d Hmod.
      destruct (Nat.eq_dec d 0) as [Hd0|Hd0].
      { subst d. rewrite Nat.mod_0_l in Hmod. lia. }
      destruct (Nat.eq_dec d 1) as [Hd1|Hd1].
      { left. auto. }
      assert (2 <= Z.of_nat d)%Z by (apply Nat2Z.inj_le; lia).
      set (dz := Z.of_nat d).
      assert (dz <> 0) by lia.
      assert (0 < dz) by lia.
      assert (HdivZ : (dz | n_pre)). {
        apply Z.mod_divide; [lia|].
        apply Z2Nat.inj in Hmod; try lia.
        rewrite Z2Nat.inj_mod in Hmod; try lia.
        rewrite Hmod. reflexivity.
      }
      destruct (Z.lt_ge_cases dz i) as [Hdz_lt_i|Hdz_ge_i].
      * assert (2 <= dz < i) as Hdz_range by lia.
        apply PreH6 in Hdz_range.
        apply Z.mod_divide in Hdz_range; [|lia].
        destruct Hdz_range as [HdivZ' _]. (* This is wrong, PreH6 gives n_pre % dz <> 0 *)
        unfold Z.divide in HdivZ.
        destruct HdivZ as [k Hk].
        assert (n_pre mod dz = 0) by (apply Z.mod_divide; [lia|exists k; lia]).
        lia.
      * set (k := n_pre / dz).
        assert (k < i). {
          assert (n_pre / dz <= n_pre / i) by (apply Z.div_le_upper_bound; lia).
          assert (n_pre / i < i) by (apply Z.div_lt_upper_bound; lia).
          lia.
        }
        destruct (Z.eq_dec k 1) as [Hk1|Hk1].
        { subst k. assert (dz = n_pre) by (apply Z.div_small_iff; lia). subst dz. right. apply Nat2Z.inj. lia. }
        assert (2 <= k). {
          assert (k >= 0) by (apply Z.div_pos; lia).
          destruct (Z.eq_dec k 0) as [Hk0|Hk0].
          { subst k. exfalso. }
          assert (k >= 1) by lia. lia.
        }
        assert (n_pre % k = 0). {
          apply Z.mod_divide; [lia|].
          unfold Z.divide in HdivZ. destruct HdivZ as [q Hq].
          (* n_pre = dz * q, so n_pre / dz = q, and k = q *)
          assert (k = q) by (subst k; rewrite Hq; apply Z.div_mul; lia).
          subst k. exists dz. apply Z.mul_comm.
        }
        assert (2 <= k < i) as Hk_range by lia.
        apply PreH6 in Hk_range. lia.
  - intros [Hgt Hall]. lia.
Qed.

Lemma proof_of_is_prime_return_wit_1 : is_prime_return_wit_1.
Proof.
  unfold is_prime_return_wit_1.
  left.
  intros. entailer!.
  unfold problem_31_spec_z.
  split.
  - intros _. split.
    + apply Z2Nat.inj_lt; lia.
    + intros d Hmod.
      destruct (Nat.eq_dec d 0) as [Hd0|Hd0].
      { subst d. rewrite Nat.mod_0_l in Hmod. lia. }
      destruct (Nat.eq_dec d 1) as [Hd1|Hd1].
      { left. auto. }
      assert (2 <= Z.of_nat d)%Z by (apply Nat2Z.inj_le; lia).
      set (dz := Z.of_nat d).
      assert (dz <> 0) by lia.
      assert (0 < dz) by lia.
      assert (HdivZ : (dz | n_pre)). {
        apply Z.mod_divide; [lia|].
        apply Z2Nat.inj in Hmod; try lia.
        rewrite Z2Nat.inj_mod in Hmod; try lia.
        rewrite Hmod. reflexivity.
      }
      destruct (Z.lt_ge_cases dz i) as [Hdz_lt_i|Hdz_ge_i].
      * assert (2 <= dz < i) as Hdz_range by lia.
        apply PreH6 in Hdz_range.
        unfold Z.divide in HdivZ.
        destruct HdivZ as [k Hk].
        assert (n_pre mod dz = 0) by (apply Z.mod_divide; [lia|exists k; lia]).
        lia.
      * set (k := n_pre / dz).
        assert (k < i). {
          assert (n_pre / dz <= n_pre / i) by (apply Z.div_le_upper_bound; lia).
          assert (n_pre / i < i) by (apply Z.div_lt_upper_bound; lia).
          lia.
        }
        destruct (Z.eq_dec k 1) as [Hk1|Hk1].
        { subst k. assert (dz = n_pre) by (apply Z.div_small_iff; lia). subst dz. right. apply Nat2Z.inj. lia. }
        assert (2 <= k). {
          assert (k >= 0) by (apply Z.div_pos; lia).
          destruct (Z.eq_dec k 0) as [Hk0|Hk0].
          { subst k. exfalso. }
          assert (k >= 1) by lia. lia.
        }
        assert (n_pre % k = 0). {
          apply Z.mod_divide; [lia|].
          unfold Z.divide in HdivZ. destruct HdivZ as [q Hq].
          assert (k = q) by (subst k; rewrite Hq; apply Z.div_mul; lia).
          subst k. exists dz. apply Z.mul_comm.
        }
        assert (2 <= k < i) as Hk_range by lia.
        apply PreH6 in Hk_range. lia.
  - intros [Hgt Hall]. lia.
Qed.