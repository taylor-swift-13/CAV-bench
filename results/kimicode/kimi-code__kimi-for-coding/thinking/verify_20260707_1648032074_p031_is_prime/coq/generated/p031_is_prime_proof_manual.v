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
From SimpleC.EE.CAV.verify_20260707_1648032074_p031_is_prime Require Import p031_is_prime_goal.
From SimpleC.EE.CAV.verify_20260707_1648032074_p031_is_prime Require Import p031_is_prime_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p031_is_prime.
Local Open Scope sac.

Lemma proof_of_is_prime_safety_wit_4_split_goal_1 : is_prime_safety_wit_4_split_goal_1.
Proof. pre_process. Qed.

Lemma proof_of_is_prime_safety_wit_4_split_goal_2 : is_prime_safety_wit_4_split_goal_2.
Proof. pre_process. Qed.

Lemma proof_of_is_prime_safety_wit_4 : is_prime_safety_wit_4.
Proof. pre_process. Qed.

Lemma proof_of_is_prime_entail_wit_2_split_goal_1 : is_prime_entail_wit_2_split_goal_1.
Proof.
  pre_process.
  entailer!.
  - destruct (Z.eq_dec i 2).
    + subst i. exact PreH1.
    + apply PreH6; split; lia.
  - replace ((i + 1 - 1)) with i by ring. exact PreH1.
Qed.

Lemma proof_of_is_prime_entail_wit_2_split_goal_2 : is_prime_entail_wit_2_split_goal_2.
Proof. pre_process. Qed.

Lemma proof_of_is_prime_entail_wit_2_split_goal_3 : is_prime_entail_wit_2_split_goal_3.
Proof.
  pre_process.
  entailer!.
  assert (i < 46340).
  { destruct (Z.eq_dec i 46340) as [Heq | Hne]; [|lia].
    subst.
    assert (n_pre = 46340 * 46340) by nia.
    assert (n_pre mod 46340 = 0).
    { rewrite H. apply Z.mod_mul. lia. }
    assert (n_pre % 46340 = 0).
    { apply Z.rem_mod_eq_0; lia. }
    contradiction. }
  lia.
Qed.

Lemma proof_of_is_prime_entail_wit_2 : is_prime_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - split_pures.
    all: try entailer!.
    + assert (i < 46340).
      { destruct (Z.eq_dec i 46340) as [Heq | Hne]; [|lia].
        subst.
        assert (n_pre = 46340 * 46340) by nia.
        assert (n_pre mod 46340 = 0).
        { rewrite H. apply Z.mod_mul. lia. }
        assert (n_pre % 46340 = 0).
        { apply Z.rem_mod_eq_0; lia. }
        contradiction. }
      lia.
    + intros k [Hk1 Hk2].
      assert (k < i \/ k = i) by lia.
      destruct H as [Hlt | Heq].
      * apply PreH6; split; lia.
      * subst k. exact PreH1.
Qed.

Lemma proof_of_is_prime_return_wit_1_split_goal_1 : is_prime_return_wit_1_split_goal_1.
Proof.
  pre_process.
  entailer!.
  unfold problem_31_spec_z, IsPrime.
  split.
  - intros _. split.
    + assert (2 <= n_pre) by nia.
      apply (Z2Nat.inj_lt 1 n_pre); lia.
    + intros d Hmod.
      assert (Hbridge: forall d0 : nat, (1 <= d0)%nat ->
                       (Z.to_nat n_pre mod d0)%nat = 0%nat ->
                       Z.rem n_pre (Z.of_nat d0) = 0).
      { intros d0 Hd0 Hm.
        assert (n_pre mod (Z.of_nat d0) = 0).
        { rewrite <- (Z2Nat.id n_pre) at 1 by lia.
          rewrite <- Nat2Z.inj_mod by lia.
          rewrite Hm.
          reflexivity. }
        apply Z.rem_mod_eq_0; lia. }
      destruct d as [|[|d]].
      { simpl in Hmod. exfalso. lia. }
      { auto. }
      { set (d' := S (S d)).
        assert (Hrem_d: Z.rem n_pre (Z.of_nat d') = 0).
        { apply (Hbridge d'); [lia | exact Hmod]. }
        destruct (Nat.eq_dec d' (Z.to_nat n_pre)) as [Heq | Hne].
        { right. exact Heq. }
        { assert (Hdvd: Nat.divide d' (Z.to_nat n_pre)).
          { apply (Nat.mod_divide (Z.to_nat n_pre) d'); [unfold d'; lia | exact Hmod]. }
          destruct Hdvd as [q Hq_eq].
          assert (Hq_eq': (Z.to_nat n_pre = d' * q)%nat)
            by (rewrite Hq_eq; apply Nat.mul_comm).
          assert (Hlt_d_n: (d' < Z.to_nat n_pre)%nat).
          { destruct q as [|[|q]].
            - exfalso.
              assert (Z.to_nat n_pre = 0)%nat
                by (rewrite Hq_eq'; rewrite Nat.mul_0_r; reflexivity).
              lia.
            - exfalso. apply Hne. rewrite Hq_eq'. rewrite Nat.mul_1_r. reflexivity.
            - rewrite Hq_eq'. lia. }
          assert (Hn_eq: n_pre = Z.of_nat d' * Z.of_nat q).
          { rewrite <- (Z2Nat.id n_pre) by lia.
            rewrite Hq_eq'.
            rewrite Nat2Z.inj_mul.
            reflexivity. }
          destruct (Z_lt_dec (Z.of_nat d') i) as [Hltd | Hged].
          { assert (Hbound: 2 <= Z.of_nat d' < i)
              by (split; [lia | exact Hltd]).
            specialize (PreH5 (Z.of_nat d') Hbound).
            contradiction. }
          { assert (Hq_val: Z.of_nat q = Z.div n_pre (Z.of_nat d')).
            { apply Z.div_unique_pos with (r := 0); [lia |].
              rewrite Hn_eq. ring. }
            assert (Hq_lt_i: Z.of_nat q < i).
            { rewrite Hq_val.
              apply Z.le_lt_trans with (m := Z.div n_pre i).
              - assert (Hi_le_d: i <= Z.of_nat d') by lia.
                apply Z.div_le_compat_l; [lia | split; [lia | exact Hi_le_d]].
              - apply Z.div_lt_upper_bound; [lia | nia]. }
            assert (Hq_mod: (Z.to_nat n_pre mod q)%nat = 0%nat).
            { rewrite Hq_eq'. rewrite Nat.mod_mul by lia. reflexivity. }
            assert (Hrem_q: Z.rem n_pre (Z.of_nat q) = 0).
            { apply (Hbridge q); [lia | exact Hq_mod]. }
            assert (Hq2: (2 <= q)%nat).
            { destruct q as [|[|q]]; try (rewrite Hq_eq' in Hlt_d_n; simpl in Hlt_d_n; exfalso; lia); lia. }
            assert (Hboundq: 2 <= Z.of_nat q < i)
              by (split; [lia | exact Hq_lt_i]).
            specialize (PreH5 (Z.of_nat q) Hboundq).
            contradiction. } } }
  - intros _. discriminate.
Qed.

Lemma proof_of_is_prime_return_wit_1 : is_prime_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold problem_31_spec_z, IsPrime.
    split.
    + intros _. split.
      * assert (2 <= n_pre) by nia.
        apply (Z2Nat.inj_lt 1 n_pre); lia.
      * intros d Hmod.
        assert (Hbridge: forall d0 : nat, (1 <= d0)%nat ->
                         (Z.to_nat n_pre mod d0)%nat = 0%nat ->
                         Z.rem n_pre (Z.of_nat d0) = 0).
        { intros d0 Hd0 Hm.
          assert (n_pre mod (Z.of_nat d0) = 0).
          { rewrite <- (Z2Nat.id n_pre) at 1 by lia.
            rewrite <- Nat2Z.inj_mod by lia.
            rewrite Hm.
            reflexivity. }
          apply Z.rem_mod_eq_0; lia. }
        destruct d as [|[|d]].
        { simpl in Hmod. exfalso. lia. }
        { auto. }
        { set (d' := S (S d)).
          assert (Hrem_d: Z.rem n_pre (Z.of_nat d') = 0).
          { apply (Hbridge d'); [lia | exact Hmod]. }
          destruct (Nat.eq_dec d' (Z.to_nat n_pre)) as [Heq | Hne].
          { right. exact Heq. }
          { assert (Hdvd: Nat.divide d' (Z.to_nat n_pre)).
            { apply (Nat.mod_divide (Z.to_nat n_pre) d'); [unfold d'; lia | exact Hmod]. }
            destruct Hdvd as [q Hq_eq].
            assert (Hq_eq': (Z.to_nat n_pre = d' * q)%nat)
              by (rewrite Hq_eq; apply Nat.mul_comm).
            assert (Hlt_d_n: (d' < Z.to_nat n_pre)%nat).
            { destruct q as [|[|q]].
              - exfalso.
                assert (Z.to_nat n_pre = 0)%nat
                  by (rewrite Hq_eq'; rewrite Nat.mul_0_r; reflexivity).
                lia.
              - exfalso. apply Hne. rewrite Hq_eq'. rewrite Nat.mul_1_r. reflexivity.
              - rewrite Hq_eq'. lia. }
            assert (Hn_eq: n_pre = Z.of_nat d' * Z.of_nat q).
            { rewrite <- (Z2Nat.id n_pre) by lia.
              rewrite Hq_eq'.
              rewrite Nat2Z.inj_mul.
              reflexivity. }
            destruct (Z_lt_dec (Z.of_nat d') i) as [Hltd | Hged].
            { assert (Hbound: 2 <= Z.of_nat d' < i)
                by (split; [lia | exact Hltd]).
              specialize (PreH5 (Z.of_nat d') Hbound).
              contradiction. }
            { assert (Hq_val: Z.of_nat q = Z.div n_pre (Z.of_nat d')).
              { apply Z.div_unique_pos with (r := 0); [lia |].
                rewrite Hn_eq. ring. }
              assert (Hq_lt_i: Z.of_nat q < i).
              { rewrite Hq_val.
                apply Z.le_lt_trans with (m := Z.div n_pre i).
                - assert (Hi_le_d: i <= Z.of_nat d') by lia.
                  apply Z.div_le_compat_l; [lia | split; [lia | exact Hi_le_d]].
                - apply Z.div_lt_upper_bound; [lia | nia]. }
              assert (Hq_mod: (Z.to_nat n_pre mod q)%nat = 0%nat).
              { rewrite Hq_eq'. rewrite Nat.mod_mul by lia. reflexivity. }
              assert (Hrem_q: Z.rem n_pre (Z.of_nat q) = 0).
              { apply (Hbridge q); [lia | exact Hq_mod]. }
              assert (Hq2: (2 <= q)%nat).
              { destruct q as [|[|q]]; try (rewrite Hq_eq' in Hlt_d_n; simpl in Hlt_d_n; exfalso; lia); lia. }
              assert (Hboundq: 2 <= Z.of_nat q < i)
                by (split; [lia | exact Hq_lt_i]).
              specialize (PreH5 (Z.of_nat q) Hboundq).
              contradiction. } } }
    + intros _. discriminate.
Qed.

Lemma proof_of_is_prime_return_wit_2_split_goal_1 : is_prime_return_wit_2_split_goal_1.
Proof.
  pre_process.
  entailer!.
  unfold problem_31_spec_z, IsPrime.
  split.
  - intros HF. exfalso. apply HF. reflexivity.
  - intros [Hlt Hdiv].
    assert (Himod0: n_pre mod i = 0).
    { apply Z.rem_mod_eq_0; lia. }
    assert (Hmod: (Z.to_nat n_pre mod Z.to_nat i = 0)%nat).
    { rewrite <- (Z2Nat.inj_mod n_pre i) by lia.
      rewrite Himod0.
      reflexivity. }
    assert (Hi_lt_n: i < n_pre) by nia.
    specialize (Hdiv (Z.to_nat i) Hmod).
    destruct Hdiv as [H1 | Heq];
      [ apply (f_equal Z.of_nat) in H1; rewrite Z2Nat.id in H1 by lia; lia
      | apply Z2Nat.inj in Heq; lia ].
Qed.

Lemma proof_of_is_prime_return_wit_2 : is_prime_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold problem_31_spec_z, IsPrime.
    split.
    + intros HF. exfalso. apply HF. reflexivity.
    + intros [Hlt Hdiv].
      assert (Himod0: n_pre mod i = 0).
      { apply Z.rem_mod_eq_0; lia. }
      assert (Hmod: (Z.to_nat n_pre mod Z.to_nat i = 0)%nat).
      { rewrite <- (Z2Nat.inj_mod n_pre i) by lia.
        rewrite Himod0.
        reflexivity. }
      assert (Hi_lt_n: i < n_pre) by nia.
      specialize (Hdiv (Z.to_nat i) Hmod).
      destruct Hdiv as [H1 | Heq];
        [ apply (f_equal Z.of_nat) in H1; rewrite Z2Nat.id in H1 by lia; lia
        | apply Z2Nat.inj in Heq; lia ].
Qed.

Lemma proof_of_is_prime_return_wit_3_split_goal_1 : is_prime_return_wit_3_split_goal_1.
Proof.
  pre_process.
  entailer!.
  unfold problem_31_spec_z, IsPrime.
  split.
  - intros HF. exfalso. apply HF. reflexivity.
  - intros [Hlt Hdiv].
    assert (Z.to_nat n_pre < Z.to_nat 2)%nat.
    { apply -> Z2Nat.inj_lt; lia. }
    lia.
Qed.

Lemma proof_of_is_prime_return_wit_3 : is_prime_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel emp.
  - dump_pre_spatial.
    unfold problem_31_spec_z, IsPrime.
    split.
    + intros HF. exfalso. apply HF. reflexivity.
    + intros [Hlt Hdiv].
      assert (Z.to_nat n_pre < Z.to_nat 2)%nat.
      { apply -> Z2Nat.inj_lt; lia. }
      lia.
Qed.
