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
From SimpleC.EE.CAV.verify_20260709_17090611903_p024_largest_divisor Require Import p024_largest_divisor_goal.
From SimpleC.EE.CAV.verify_20260709_17090611903_p024_largest_divisor Require Import p024_largest_divisor_proof_auto.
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
  left.
  pre_process.
Qed.

Lemma proof_of_largest_divisor_entail_wit_2_split_goal_1 : largest_divisor_entail_wit_2_split_goal_1.
Proof.
  pre_process.
  entailer!.
  - destruct (Z.eq_dec i 2) as [-> | Hneq].
    + exact PreH1.
    + assert (2 < i) by lia.
      apply PreH5.
      lia.
  - replace (i + 1 - 1) with i by lia.
    exact PreH1.
Qed.

Lemma proof_of_largest_divisor_entail_wit_2_split_goal_2 : largest_divisor_entail_wit_2_split_goal_2.
Proof.
  pre_process.
  entailer!.
  assert (i < 46340).
  { destruct (Z.eq_dec i 46340) as [-> | Hneq].
    - assert (n_pre = 2147395600) by lia.
      subst n_pre.
      vm_compute in PreH1.
      contradiction.
    - lia. }
  lia.
Qed.

Lemma proof_of_largest_divisor_entail_wit_2 : largest_divisor_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      assert (i < 46340).
      { destruct (Z.eq_dec i 46340) as [-> | Hneq].
        - assert (n_pre = 2147395600) by lia.
          subst n_pre.
          vm_compute in PreH1.
          contradiction.
        - lia. }
      lia.
    + dump_pre_spatial.
      intros k Hk.
      assert (k < i \/ k = i) by lia.
      destruct H as [Hlt | Heq].
      * apply PreH5.
        lia.
      * subst k.
        exact PreH1.
    + dump_pre_spatial.
      exact PreH6.
    + dump_pre_spatial.
      exact PreH7.
    + dump_pre_spatial.
      exact PreH8.
Qed.

Lemma proof_of_largest_divisor_return_wit_1_split_goal_1 : largest_divisor_return_wit_1_split_goal_1.
Proof.
  pre_process.
  entailer!.
  unfold problem_24_spec_z, problem_24_spec.
  cbn [Z.to_nat].
  set (N := Z.to_nat n_pre).
  set (I := Z.to_nat i).
  split.
  - apply Nat.mod_1_r.
  - split.
    + lia.
    + intros d [Hdpos Hdlt] Hddiv.
      destruct (le_gt_dec d 1) as [Hdle | Hdgt].
      * exact Hdle.
      * exfalso.
        assert (Hdge2 : (2 <= d)%nat) by lia.
        apply Nat.Div0.mod_divides in Hddiv as [c Hfac].
        assert (Hcge2 : (2 <= c)%nat).
        { destruct c as [| [| c']]; simpl in Hfac; lia. }
        assert (HfacZ : (n_pre = Z.of_nat d * Z.of_nat c)%Z).
        { unfold N in Hfac.
          assert (HZ : (Z.of_nat (Z.to_nat n_pre) = Z.of_nat (d * c))%Z).
          { now rewrite Hfac. }
          rewrite Nat2Z.inj_mul in HZ.
          rewrite Z2Nat.id in HZ by lia.
          exact HZ. }
        assert (Hsq : (N < I * I)%nat).
        { unfold N, I.
          rewrite <- Z2Nat.inj_mul by lia.
          apply Z2Nat.inj_lt; lia. }
        assert (Hsmall : (d < I)%nat \/ (c < I)%nat).
        { destruct (lt_dec d I) as [HdI | HdI].
          - left; exact HdI.
          - right.
            apply Nat.lt_nge.
            intro Hcge.
            assert (Hle : (I * I <= d * c)%nat).
            { apply Nat.mul_le_mono; lia. }
            rewrite <- Hfac in Hle.
            lia. }
        destruct Hsmall as [HdI | HcI].
        -- assert (Hd_range : (2 <= Z.of_nat d < i)%Z).
           { split.
             - lia.
             - apply Nat2Z.inj_lt in HdI.
               unfold I in HdI.
               rewrite Z2Nat.id in HdI by lia.
               exact HdI. }
           pose proof (PreH4 (Z.of_nat d) Hd_range) as Hnodiv.
           change (Z.rem n_pre (Z.of_nat d) <> 0) in Hnodiv.
           assert (Hd_mod : Z.rem n_pre (Z.of_nat d) = 0).
           { rewrite HfacZ.
             rewrite Z.mul_comm.
             apply Z.rem_mul.
             lia. }
           exact (Hnodiv Hd_mod).
        -- assert (Hc_range : (2 <= Z.of_nat c < i)%Z).
           { split.
             - lia.
             - apply Nat2Z.inj_lt in HcI.
               unfold I in HcI.
               rewrite Z2Nat.id in HcI by lia.
               exact HcI. }
           pose proof (PreH4 (Z.of_nat c) Hc_range) as Hnodiv.
           change (Z.rem n_pre (Z.of_nat c) <> 0) in Hnodiv.
           assert (Hc_mod : Z.rem n_pre (Z.of_nat c) = 0).
           { rewrite HfacZ.
             apply Z.rem_mul.
             lia. }
           exact (Hnodiv Hc_mod).
Qed.

Lemma proof_of_largest_divisor_return_wit_1 : largest_divisor_return_wit_1.
Proof.
  left.
  pre_process.
  split_pure_spatial.
  - cancel.
  - unfold problem_24_spec_z, problem_24_spec.
    cbn [Z.to_nat].
    set (N := Z.to_nat n_pre).
    set (I := Z.to_nat i).
    split.
    + apply Nat.mod_1_r.
    + split.
      * lia.
      * intros d [Hdpos Hdlt] Hddiv.
        destruct (le_gt_dec d 1) as [Hdle | Hdgt].
        -- exact Hdle.
        -- exfalso.
           assert (Hdge2 : (2 <= d)%nat) by lia.
           apply Nat.Div0.mod_divides in Hddiv as [c Hfac].
           assert (Hcge2 : (2 <= c)%nat).
           { destruct c as [| [| c']]; simpl in Hfac; lia. }
           assert (HfacZ : (n_pre = Z.of_nat d * Z.of_nat c)%Z).
           { unfold N in Hfac.
             assert (HZ : (Z.of_nat (Z.to_nat n_pre) = Z.of_nat (d * c))%Z).
             { now rewrite Hfac. }
             rewrite Nat2Z.inj_mul in HZ.
             rewrite Z2Nat.id in HZ by lia.
             exact HZ. }
           assert (Hsq : (N < I * I)%nat).
           { unfold N, I.
             rewrite <- Z2Nat.inj_mul by lia.
             apply Z2Nat.inj_lt; lia. }
           assert (Hsmall : (d < I)%nat \/ (c < I)%nat).
           { destruct (lt_dec d I) as [HdI | HdI].
             - left; exact HdI.
             - right.
               apply Nat.lt_nge.
               intro Hcge.
               assert (Hle : (I * I <= d * c)%nat).
               { apply Nat.mul_le_mono; lia. }
               rewrite <- Hfac in Hle.
               lia. }
           destruct Hsmall as [HdI | HcI].
           ++ assert (Hd_range : (2 <= Z.of_nat d < i)%Z).
              { split.
                - lia.
                - apply Nat2Z.inj_lt in HdI.
                  unfold I in HdI.
                  rewrite Z2Nat.id in HdI by lia.
                  exact HdI. }
              pose proof (PreH4 (Z.of_nat d) Hd_range) as Hnodiv.
              change (Z.rem n_pre (Z.of_nat d) <> 0) in Hnodiv.
              assert (Hd_mod : Z.rem n_pre (Z.of_nat d) = 0).
              { rewrite HfacZ.
                rewrite Z.mul_comm.
                apply Z.rem_mul.
                lia. }
              exact (Hnodiv Hd_mod).
           ++ assert (Hc_range : (2 <= Z.of_nat c < i)%Z).
              { split.
                - lia.
                - apply Nat2Z.inj_lt in HcI.
                  unfold I in HcI.
                  rewrite Z2Nat.id in HcI by lia.
                  exact HcI. }
              pose proof (PreH4 (Z.of_nat c) Hc_range) as Hnodiv.
              change (Z.rem n_pre (Z.of_nat c) <> 0) in Hnodiv.
              assert (Hc_mod : Z.rem n_pre (Z.of_nat c) = 0).
              { rewrite HfacZ.
                apply Z.rem_mul.
                lia. }
              exact (Hnodiv Hc_mod).
Qed.

Lemma proof_of_largest_divisor_return_wit_2_split_goal_1 : largest_divisor_return_wit_2_split_goal_1.
Proof.
  pre_process.
  entailer!.
  unfold problem_24_spec_z, problem_24_spec.
  set (N := Z.to_nat n_pre).
  set (I := Z.to_nat i).
  set (Q := Z.to_nat (Z.quot n_pre i)).
  fold Q.
  apply Z.rem_divide in PreH1; [| lia].
  destruct PreH1 as [qz Hqz].
  assert (Hqeq : (Z.quot n_pre i = qz)%Z).
  { rewrite Hqz.
    apply Z.quot_mul.
    lia. }
  assert (Hqpos : (0 < qz)%Z) by nia.
  assert (HQ : Q = Z.to_nat qz).
  { unfold Q.
    now rewrite Hqeq. }
  assert (HNfac : (N = I * Q)%nat).
  { unfold N, I.
    rewrite HQ.
    rewrite Hqz.
    rewrite Z2Nat.inj_mul by lia.
    rewrite Nat.mul_comm.
    reflexivity. }
  assert (HIge2 : (2 <= I)%nat)
    by (unfold I; apply (proj1 (Z2Nat.inj_le 2 i ltac:(lia) ltac:(lia))); lia).
  assert (HQpos : (0 < Q)%nat).
  { rewrite HQ.
    apply (proj1 (Z2Nat.inj_lt 0 qz ltac:(lia) ltac:(lia))).
    exact Hqpos. }
  assert (HNraw : (N = I * Z.to_nat (Z.quot n_pre i))%nat).
  { unfold Q in HNfac.
    exact HNfac. }
  split.
  - rewrite HNraw.
    apply Nat.Div0.mod_mul.
  - split.
    + rewrite HNfac.
      nia.
    + intros d [Hdpos Hdlt] Hddiv.
      destruct (le_gt_dec d Q) as [Hdle | Hdgt].
      * unfold Q in Hdle.
        exact Hdle.
      * exfalso.
        apply Nat.Div0.mod_divides in Hddiv as [c Hdc].
        assert (Hcge2 : (2 <= c)%nat).
        { destruct c as [| [| c']]; simpl in Hdc; lia. }
        assert (HdcZ : (n_pre = Z.of_nat d * Z.of_nat c)%Z).
        { unfold N in Hdc.
          assert (HZ : (Z.of_nat (Z.to_nat n_pre) = Z.of_nat (d * c))%Z).
          { now rewrite Hdc. }
          rewrite Nat2Z.inj_mul in HZ.
          rewrite Z2Nat.id in HZ by lia.
          exact HZ. }
        assert (HcI : (c < I)%nat).
        { apply Nat.lt_nge.
          intro HIc.
          assert (HIQ_lt_HId : (I * Q < I * d)%nat) by nia.
          assert (HId_le_N : (I * d <= N)%nat).
          { rewrite Hdc.
            replace (I * d)%nat with (d * I)%nat by lia.
            apply Nat.mul_le_mono_l.
            lia. }
          rewrite HNfac in HId_le_N.
          lia. }
        assert (Hc_range : (2 <= Z.of_nat c < i)%Z).
        { split.
          - lia.
          - apply Nat2Z.inj_lt in HcI.
            unfold I in HcI.
            rewrite Z2Nat.id in HcI by lia.
            exact HcI. }
        pose proof (PreH5 (Z.of_nat c) Hc_range) as Hnodiv.
        change (Z.rem n_pre (Z.of_nat c) <> 0) in Hnodiv.
        assert (Hc_mod : Z.rem n_pre (Z.of_nat c) = 0).
        { rewrite HdcZ.
          apply Z.rem_mul.
          lia. }
        exact (Hnodiv Hc_mod).
Qed.

Lemma proof_of_largest_divisor_return_wit_2 : largest_divisor_return_wit_2.
Proof.
  left.
  pre_process.
  split_pure_spatial.
  - cancel.
  - unfold problem_24_spec_z, problem_24_spec.
    set (N := Z.to_nat n_pre).
    set (I := Z.to_nat i).
    set (Q := Z.to_nat (Z.quot n_pre i)).
    fold Q.
    apply Z.rem_divide in PreH1; [| lia].
    destruct PreH1 as [qz Hqz].
    assert (Hqeq : (Z.quot n_pre i = qz)%Z).
    { rewrite Hqz.
      apply Z.quot_mul.
      lia. }
    assert (Hqpos : (0 < qz)%Z) by nia.
    assert (HQ : Q = Z.to_nat qz).
    { unfold Q.
      now rewrite Hqeq. }
    assert (HNfac : (N = I * Q)%nat).
    { unfold N, I.
      rewrite HQ.
      rewrite Hqz.
      rewrite Z2Nat.inj_mul by lia.
      rewrite Nat.mul_comm.
      reflexivity. }
    assert (HIge2 : (2 <= I)%nat)
      by (unfold I; apply (proj1 (Z2Nat.inj_le 2 i ltac:(lia) ltac:(lia))); lia).
    assert (HQpos : (0 < Q)%nat).
    { rewrite HQ.
      apply (proj1 (Z2Nat.inj_lt 0 qz ltac:(lia) ltac:(lia))).
      exact Hqpos. }
    assert (HNraw : (N = I * Z.to_nat (Z.quot n_pre i))%nat).
    { unfold Q in HNfac.
      exact HNfac. }
    split.
    + rewrite HNraw.
      apply Nat.Div0.mod_mul.
    + split.
      * rewrite HNfac.
        nia.
      * intros d [Hdpos Hdlt] Hddiv.
        destruct (le_gt_dec d Q) as [Hdle | Hdgt].
        -- unfold Q in Hdle.
           exact Hdle.
        -- exfalso.
           apply Nat.Div0.mod_divides in Hddiv as [c Hdc].
           assert (Hcge2 : (2 <= c)%nat).
           { destruct c as [| [| c']]; simpl in Hdc; lia. }
           assert (HdcZ : (n_pre = Z.of_nat d * Z.of_nat c)%Z).
           { unfold N in Hdc.
             assert (HZ : (Z.of_nat (Z.to_nat n_pre) = Z.of_nat (d * c))%Z).
             { now rewrite Hdc. }
             rewrite Nat2Z.inj_mul in HZ.
             rewrite Z2Nat.id in HZ by lia.
             exact HZ. }
           assert (HcI : (c < I)%nat).
           { apply Nat.lt_nge.
             intro HIc.
             assert (HIQ_lt_HId : (I * Q < I * d)%nat) by nia.
             assert (HId_le_N : (I * d <= N)%nat).
             { rewrite Hdc.
               replace (I * d)%nat with (d * I)%nat by lia.
               apply Nat.mul_le_mono_l.
               lia. }
             rewrite HNfac in HId_le_N.
             lia. }
           assert (Hc_range : (2 <= Z.of_nat c < i)%Z).
           { split.
             - lia.
             - apply Nat2Z.inj_lt in HcI.
               unfold I in HcI.
               rewrite Z2Nat.id in HcI by lia.
               exact HcI. }
           pose proof (PreH5 (Z.of_nat c) Hc_range) as Hnodiv.
           change (Z.rem n_pre (Z.of_nat c) <> 0) in Hnodiv.
           assert (Hc_mod : Z.rem n_pre (Z.of_nat c) = 0).
           { rewrite HdcZ.
             apply Z.rem_mul.
             lia. }
           exact (Hnodiv Hc_mod).
Qed.
