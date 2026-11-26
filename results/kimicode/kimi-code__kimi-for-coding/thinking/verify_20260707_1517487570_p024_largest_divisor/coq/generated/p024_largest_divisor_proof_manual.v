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
From SimpleC.EE.CAV.verify_20260707_1517487570_p024_largest_divisor Require Import p024_largest_divisor_goal.
From SimpleC.EE.CAV.verify_20260707_1517487570_p024_largest_divisor Require Import p024_largest_divisor_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p024_largest_divisor.
Local Open Scope sac.

Lemma proof_of_largest_divisor_safety_wit_2 : largest_divisor_safety_wit_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_largest_divisor_entail_wit_2 : largest_divisor_entail_wit_2.
Proof.
  pre_process.
  entailer!.
  - intros k [Hk1 Hk2].
    destruct (Z_lt_dec k i).
    + apply PreH5; lia.
    + assert (k = i) by lia. subst. apply PreH1.
  - assert (i < 46340).
    { destruct (Z.eq_dec i 46340).
      - subst. assert (n_pre = 2147395600) by nia. subst. exfalso. apply PreH1. compute. reflexivity.
      - lia. }
    lia.
Qed.

Lemma proof_of_largest_divisor_return_wit_1 : largest_divisor_return_wit_1.
Proof.
  pre_process.
  entailer!.
  unfold problem_24_spec_z, problem_24_spec, problem_24_pre_z, problem_24_pre in *.
  repeat split.
  - apply Z2Nat.inj_lt; lia.
  - intros i0 Hi0 Hmod.
    destruct (le_lt_dec 2 i0) as [Hi0ge2 | Hi0le1].
    + exfalso.
      set (j := Z.of_nat i0) in *.
      assert (Hmodz: Z.rem n_pre j = 0).
      { replace (Z.rem n_pre j) with (Z.of_nat (Z.to_nat n_pre mod i0)).
        - rewrite Hmod. reflexivity.
        - rewrite Z.rem_mod_nonneg; try lia. rewrite Nat2Z.inj_mod.
          rewrite Z2Nat.id by lia. unfold j. reflexivity. }
      assert (Hj2: 2 <= j).
      { unfold j. change 2 with (Z.of_nat 2). apply Nat2Z.inj_le. lia. }
      destruct (Z_lt_dec j i) as [Hji | Hjige].
      * assert (Hjrange: 2 <= j /\ j < i) by (split; auto).
        specialize (PreH4 j Hjrange).
        exfalso. apply PreH4. exact Hmodz.
      * apply (proj2 (Z.quot_exact n_pre j ltac:(lia))) in Hmodz.
        set (q := Z.quot n_pre j) in *.
        assert (H2q: 2 <= q).
        { nia. }
        assert (Hqi: q < i).
        { assert (Z.quot n_pre j <= Z.quot n_pre i).
          { apply Z.quot_le_compat_l; lia. }
          assert (Z.quot n_pre i < i).
          { apply Z.quot_lt_upper_bound; lia. }
          lia. }
        assert (Hmodq: Z.rem n_pre q = 0).
        { assert (Hnq: n_pre ÷ q = j).
          { symmetry. apply Z.quot_unique_exact; [lia | nia]. }
          rewrite Z.rem_eq by lia. rewrite Hnq. nia. }
        assert (Hqrange: 2 <= q /\ q < i) by lia.
        specialize (PreH4 q Hqrange).
        exfalso. apply PreH4. exact Hmodq.
    + lia.
Qed.

Lemma proof_of_largest_divisor_return_wit_2 : largest_divisor_return_wit_2.
Proof.
  pre_process.
  entailer!.
  unfold problem_24_spec_z, problem_24_spec, problem_24_pre_z, problem_24_pre in *.
  repeat split.
  - (* n_pre / i divides n_pre *)
    assert (Hrem: Z.rem n_pre (Z.quot n_pre i) = 0).
    { assert (Heq: n_pre = i * Z.quot n_pre i).
      { apply (proj2 (Z.quot_exact n_pre i ltac:(lia))). exact PreH1. }
      assert (Hnq: n_pre ÷ (n_pre ÷ i) = i).
      { symmetry. apply Z.quot_unique_exact; [lia | nia]. }
      assert (Hpos: Z.quot n_pre i <> 0).
      { assert (1 <= Z.quot n_pre i) by (apply Z.quot_le_lower_bound; nia). lia. }
      rewrite Z.rem_eq by lia. rewrite Hnq. nia. }
    assert (Hconv: (Z.to_nat (Z.rem n_pre (Z.quot n_pre i)) = Z.to_nat n_pre mod Z.to_nat (Z.quot n_pre i))%nat).
    { assert (Hpos: 0 < Z.quot n_pre i).
      { assert (i <= Z.quot n_pre i) by (apply Z.quot_le_lower_bound; nia). lia. }
      rewrite Z.rem_mod_nonneg; try lia. rewrite Z2Nat.inj_mod by lia. reflexivity. }
    rewrite <- Hconv. rewrite Hrem. reflexivity.
  - (* n_pre / i < n_pre *)
    apply Z2Nat.inj_lt; try lia.
    + apply Z.quot_pos; lia.
    + apply Z.quot_lt; lia.
  - (* any proper divisor is at most n_pre / i *)
    intros i0 Hi0 Hmod.
    destruct (le_lt_dec 2 i0) as [Hi0ge2 | Hi0le1].
    + set (j := Z.of_nat i0) in *.
      assert (Hmodz: Z.rem n_pre j = 0).
      { replace (Z.rem n_pre j) with (Z.of_nat (Z.to_nat n_pre mod i0)).
        - rewrite Hmod. reflexivity.
        - rewrite Z.rem_mod_nonneg; try lia. rewrite Nat2Z.inj_mod.
          rewrite Z2Nat.id by lia. unfold j. reflexivity. }
      assert (Hj2: 2 <= j).
      { unfold j. change 2 with (Z.of_nat 2). apply Nat2Z.inj_le. lia. }
      apply (proj2 (Z.quot_exact n_pre j ltac:(lia))) in Hmodz.
      set (q := Z.quot n_pre j) in *.
      assert (Hmodq: Z.rem n_pre q = 0).
      { assert (Hnq: n_pre ÷ q = j).
        { symmetry. apply Z.quot_unique_exact; [lia | nia]. }
        rewrite Z.rem_eq by lia. rewrite Hnq. nia. }
      assert (Hqi: i <= q).
      { assert (Hqrange: 2 <= q /\ q < i -> False).
        { intros Hr. specialize (PreH5 q Hr). exfalso. apply PreH5. exact Hmodq. }
        destruct (Z_lt_dec q i).
        - exfalso. apply Hqrange. split; nia.
        - lia. }
      assert (Hjle: j <= Z.quot n_pre i).
      { assert (Hqq: Z.quot n_pre q = j).
        { symmetry. apply Z.quot_unique_exact; [lia | nia]. }
        assert (Hqle: Z.quot n_pre q <= Z.quot n_pre i).
        { apply Z.quot_le_compat_l; lia. }
        rewrite Hqq in Hqle. lia. }
      assert (Hi0le: (Z.to_nat j <= Z.to_nat (Z.quot n_pre i))%nat).
      { apply (proj1 (Z2Nat.inj_le j (Z.quot n_pre i) ltac:(lia) ltac:(lia))). exact Hjle. }
      unfold j in Hi0le. rewrite Nat2Z.id in Hi0le. exact Hi0le.
    + assert (Hone: (1 <= Z.to_nat (Z.quot n_pre i))%nat).
      { assert (1 <= Z.quot n_pre i) by (apply Z.quot_le_lower_bound; nia).
        apply Nat2Z.inj_le. change 1 with (Z.to_nat 1). rewrite Z2Nat.id by lia. auto. }
      lia.
Qed.
