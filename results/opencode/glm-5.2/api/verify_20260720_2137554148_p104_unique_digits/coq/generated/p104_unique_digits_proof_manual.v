Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
Require Import Coq.Init.Wf.
Require Import Coq.Arith.Wf_nat.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260720_2137554148_p104_unique_digits Require Import p104_unique_digits_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import ListNotations.
Import naive_C_Rules.
Require Import p104_unique_digits.
Local Open Scope sac.

Lemma proof_of_has_only_odd_digits_int_entail_wit_1 : has_only_odd_digits_int_entail_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. apply odd_scan_init. assumption.
Qed.

Lemma proof_of_has_only_odd_digits_int_entail_wit_2_1 : has_only_odd_digits_int_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial.
      assert (Hn : 0 <= num) by assumption.
      assert (Hp : 0 < 10) by lia.
      pose proof (Z.quot_pos num 10 Hn Hp) as Hdiv. exact Hdiv.
    + dump_pre_spatial.
      assert (Hn : 0 <= num) by assumption.
      assert (Hlt : num < INT_MAX) by assumption.
      assert (Hp : 0 < 10) by lia.
      rewrite (Z.quot_div_nonneg num 10 Hn Hp).
      assert (Hneq : 10 <> 0) by lia.
      pose proof (Z.div_mod num 10 Hneq) as Hdm.
      pose proof (Z.mod_bound_pos num 10 Hn Hp) as Hmb.
      lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      assert (Hn : 0 <= num) by assumption.
      assert (Hp : 0 < 10) by lia.
      rewrite (Z.quot_div_nonneg num 10 Hn Hp).
      assert (Hu1 : u = 1).
      { inversion H6; [reflexivity | lia | reflexivity]. }
      apply odd_scan_even.
      ** rewrite <- Hu1. assumption.
      ** lia.
      ** assert (Hp2 : 0 < 2) by lia.
         assert (Hneq2 : 2 <> 0) by lia.
         pose proof (Z.quot_rem num 2 Hneq2) as Hqr.
         pose proof (Z.div_mod num 2 Hneq2) as Hdm.
         pose proof (Z.quot_div_nonneg num 2 Hn Hp2) as Hqd.
         assert (Hrm : Z.rem num 2 = num mod 2) by lia.
         rewrite <- Hrm.
         assumption.
Qed.

Lemma proof_of_has_only_odd_digits_int_entail_wit_2_2 : has_only_odd_digits_int_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial.
      assert (Hn : 0 <= num) by assumption.
      assert (Hp : 0 < 10) by lia.
      pose proof (Z.quot_pos num 10 Hn Hp) as Hdiv. exact Hdiv.
    + dump_pre_spatial.
      assert (Hn : 0 <= num) by assumption.
      assert (Hlt : num < INT_MAX) by assumption.
      assert (Hp : 0 < 10) by lia.
      rewrite (Z.quot_div_nonneg num 10 Hn Hp).
      assert (Hneq : 10 <> 0) by lia.
      pose proof (Z.div_mod num 10 Hneq) as Hdm.
      pose proof (Z.mod_bound_pos num 10 Hn Hp) as Hmb.
      lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      assert (Hn : 0 <= num) by assumption.
      assert (Hp : 0 < 10) by lia.
      rewrite (Z.quot_div_nonneg num 10 Hn Hp).
      assert (Hu1 : u = 1).
      { inversion H6; [reflexivity | lia | reflexivity]. }
      rewrite Hu1.
      apply odd_scan_odd.
      ** rewrite <- Hu1. assumption.
      ** lia.
      ** assert (Hp2 : 0 < 2) by lia.
         assert (Hneq2 : 2 <> 0) by lia.
         pose proof (Z.quot_rem num 2 Hneq2) as Hqr.
         pose proof (Z.div_mod num 2 Hneq2) as Hdm.
         pose proof (Z.quot_div_nonneg num 2 Hn Hp2) as Hqd.
         assert (Hrm : Z.rem num 2 = num mod 2) by lia.
         rewrite <- Hrm.
         assumption.
Qed.

Lemma proof_of_has_only_odd_digits_int_return_wit_1 : has_only_odd_digits_int_return_wit_1.
Proof.
  pre_process.
  assert (Hfuel : forall (m k : nat), (k >= m)%nat -> nat_to_digits_fueled m k = nat_to_digits_fueled m m).
  { intros m.
    apply (@well_founded_ind nat Nat.lt lt_wf (fun m0 => forall k, (k >= m0)%nat -> nat_to_digits_fueled m0 k = nat_to_digits_fueled m0 m0)).
    intros m' IH k Hk.
    destruct m' as [|m''].
    - destruct k; reflexivity.
    - destruct k as [|k'].
      + simpl in Hk. lia.
      + change (Nat.modulo (S m'') 10 :: nat_to_digits_fueled (Nat.div (S m'') 10) k' = Nat.modulo (S m'') 10 :: nat_to_digits_fueled (Nat.div (S m'') 10) m'').
        f_equal.
        assert (Hdiv_lt : (Nat.div (S m'') 10 < S m'')%nat) by (apply Nat.div_lt; lia).
        assert (Hk'div : (k' >= Nat.div (S m'') 10)%nat) by lia.
        assert (Hm'div : (m'' >= Nat.div (S m'') 10)%nat) by lia.
        rewrite (IH (Nat.div (S m'') 10) Hdiv_lt k' Hk'div).
        rewrite (IH (Nat.div (S m'') 10) Hdiv_lt m'' Hm'div).
        reflexivity.
  }
  assert (Hdecomp : forall (n : nat), (n > 0)%nat -> nat_to_digits n = (n mod 10)%nat :: nat_to_digits (n / 10)%nat).
  { intros n Hn.
    unfold nat_to_digits.
    destruct n as [|n'].
    - lia.
    - change (Nat.modulo (S n') 10 :: nat_to_digits_fueled (Nat.div (S n') 10) n' = Nat.modulo (S n') 10 :: nat_to_digits_fueled (Nat.div (S n') 10) (Nat.div (S n') 10)).
      f_equal.
      assert (Hlt : (Nat.div (S n') 10 < S n')%nat) by (apply Nat.div_lt; lia).
      apply Hfuel. lia.
  }
  assert (Hzdiv : forall (m : Z), 0 <= m -> Z.to_nat (m / 10) = (Z.to_nat m / 10)%nat).
  { intros m Hm. apply Z2Nat.inj_div; [exact Hm | lia]. }
  assert (Heven_digit : forall (d : nat), (d < 10)%nat -> (d mod 2 = 0)%nat -> odd_digit_bool_104 d = false).
  { intros d Hdlt Hd.
    destruct d as [|[|[|[|[|[|[|[|[|[|d'']]]]]]]]]]; try reflexivity; try (compute in Hd; lia); lia.
  }
  assert (Hodd_digit : forall (d : nat), (d < 10)%nat -> (d mod 2 <> 0)%nat -> odd_digit_bool_104 d = true).
  { intros d Hdlt Hd.
    destruct d as [|[|[|[|[|[|[|[|[|[|d'']]]]]]]]]]; try reflexivity; try (compute in Hd; lia); lia.
  }
  assert (Hhas : forall n, (n > 0)%nat -> (has_only_odd_digits_bool n = odd_digit_bool_104 (n mod 10)%nat && has_only_odd_digits_bool (n / 10)%nat)%bool).
  { intros n Hn. unfold has_only_odd_digits_bool at 1. rewrite Hdecomp by exact Hn. reflexivity. }
  assert (Heven_impl : forall (m : Z), 0 < m -> m mod 2 = 0 -> has_only_odd_digits_bool (Z.to_nat m) = false).
  { intros m Hm Hmod.
    assert (Hmnat : (0 < Z.to_nat m)%nat) by (destruct m; simpl; lia).
    rewrite Hhas by exact Hmnat.
    assert (Hmod2nat : (Z.to_nat m mod 2 = 0)%nat).
    { assert (Hinj : Z.to_nat (m mod 2) = (Z.to_nat m mod 2)%nat) by (apply Z2Nat.inj_mod; lia).
      rewrite Hmod in Hinj.
      assert (Hz0 : Z.to_nat 0 = 0%nat) by reflexivity.
      rewrite Hz0 in Hinj.
      lia. }
    assert (Hdlt : (Z.to_nat m mod 10 < 10)%nat) by (apply Nat.mod_upper_bound; lia).
    assert (Heven : odd_digit_bool_104 ((Z.to_nat m mod 10)%nat) = false).
    { apply (Heven_digit ((Z.to_nat m mod 10)%nat) Hdlt).
      assert (Hconv : ((Z.to_nat m mod 10 mod 2)%nat = (Z.to_nat m mod 2)%nat)).
      { pose proof (Nat.div_mod (Z.to_nat m) 10 ltac:(lia)) as Hdm10.
        pose proof (Nat.div_mod (Z.to_nat m) 2 ltac:(lia)) as Hdm2.
        pose proof (Nat.div_mod ((Z.to_nat m mod 10)%nat) 2 ltac:(lia)) as Hdmm2.
        pose proof (Nat.mod_upper_bound (Z.to_nat m) 2 ltac:(lia)) as Hmb2.
        pose proof (Nat.mod_upper_bound ((Z.to_nat m mod 10)%nat) 2 ltac:(lia)) as Hmbm2.
        lia. }
      rewrite Hconv. exact Hmod2nat. }
    rewrite Heven. rewrite Bool.andb_false_l. reflexivity.
  }
  assert (Hodd_impl : forall (m : Z), 0 < m -> m mod 2 <> 0 -> has_only_odd_digits_bool (Z.to_nat m) = has_only_odd_digits_bool (Z.to_nat (m / 10))).
  { intros m Hm Hmod.
    assert (Hmnat : (0 < Z.to_nat m)%nat) by (destruct m; simpl; lia).
    rewrite Hhas by exact Hmnat.
    assert (Hmod2nat : (Z.to_nat m mod 2 <> 0)%nat).
    { assert (Hinj : Z.to_nat (m mod 2) = (Z.to_nat m mod 2)%nat) by (apply Z2Nat.inj_mod; lia).
      assert (Hmod_nonneg : 0 <= m mod 2) by (apply Z.mod_bound_pos; lia).
      rewrite <- Hinj.
      intro Hc.
      assert (Hz0nat : Z.to_nat 0 = 0%nat) by reflexivity.
      assert (Hle : (Z.to_nat (m mod 2) <= Z.to_nat 0)%nat).
      { rewrite Hz0nat. lia. }
      assert (Hz0 : 0 <= 0) by lia.
      apply (proj2 (Z2Nat.inj_le (m mod 2) 0 Hmod_nonneg Hz0)) in Hle.
      lia. }
    assert (Hdlt : (Z.to_nat m mod 10 < 10)%nat) by (apply Nat.mod_upper_bound; lia).
    assert (Hodd_digit_true : odd_digit_bool_104 ((Z.to_nat m mod 10)%nat) = true).
    { apply (Hodd_digit ((Z.to_nat m mod 10)%nat) Hdlt).
      assert (Hconv : ((Z.to_nat m mod 10 mod 2)%nat = (Z.to_nat m mod 2)%nat)).
      { pose proof (Nat.div_mod (Z.to_nat m) 10 ltac:(lia)) as Hdm10.
        pose proof (Nat.div_mod (Z.to_nat m) 2 ltac:(lia)) as Hdm2.
        pose proof (Nat.div_mod ((Z.to_nat m mod 10)%nat) 2 ltac:(lia)) as Hdmm2.
        pose proof (Nat.mod_upper_bound (Z.to_nat m) 2 ltac:(lia)) as Hmb2.
        pose proof (Nat.mod_upper_bound ((Z.to_nat m mod 10)%nat) 2 ltac:(lia)) as Hmbm2.
        lia. }
      rewrite Hconv. exact Hmod2nat. }
    rewrite Hodd_digit_true.
    rewrite Bool.andb_true_l.
    rewrite Hzdiv by lia.
    reflexivity.
  }
  assert (Hkey : forall (v n u : Z),
    0 <= v -> 0 <= n ->
    odd_digit_scan_state v n u ->
    (u = 1 -> n = 0 -> has_only_odd_digits_bool (Z.to_nat v) = true) /\
    (u = 0 -> has_only_odd_digits_bool (Z.to_nat v) = false)).
  { intros v n u Hv Hn Hst.
    induction Hst.
    - split.
      + intros _ Hn0. subst. unfold has_only_odd_digits_bool. unfold nat_to_digits. reflexivity.
      + intros Hc. discriminate.
    - destruct IHst as [IH1 _].
      split.
      + intros Hc. discriminate.
      + intros _.
        rewrite IH1 by lia.
        apply Heven_impl; assumption.
    - destruct IHst as [IH1 _].
      split.
      + intros _ Hn0.
        rewrite IH1 by lia.
        unfold has_only_odd_digits_bool. unfold nat_to_digits. reflexivity.
      + intros Hc. discriminate.
  }
  split_pure_spatial.
  - cancel.
  - inversion H5.
    + lia.
    + Right.
      split_pure_spatial.
      * cancel.
      * split_pures.
        -- dump_pre_spatial. reflexivity.
        -- dump_pre_spatial.
           unfold has_even_digit.
           apply (proj2 (Hkey value_pre num u) (lia) (lia) H5 (eq_refl)).
    + Left.
      split_pure_spatial.
      * cancel.
      * split_pures.
        -- dump_pre_spatial. lia.
        -- dump_pre_spatial.
           unfold only_odd_digits.
           apply (proj1 (Hkey value_pre num u) (lia) (lia) H5 (eq_refl) (eq_refl)).
Qed.

Lemma proof_of_has_only_odd_digits_int_return_wit_2 : has_only_odd_digits_int_return_wit_2.
Proof.
  pre_process.
  assert (Hfuel : forall (m k : nat), (k >= m)%nat -> nat_to_digits_fueled m k = nat_to_digits_fueled m m).
  { intros m.
    apply (@well_founded_ind nat Nat.lt lt_wf (fun m0 => forall k, (k >= m0)%nat -> nat_to_digits_fueled m0 k = nat_to_digits_fueled m0 m0)).
    intros m' IH k Hk.
    destruct m' as [|m''].
    - destruct k; reflexivity.
    - destruct k as [|k'].
      + simpl in Hk. lia.
      + change (Nat.modulo (S m'') 10 :: nat_to_digits_fueled (Nat.div (S m'') 10) k' = Nat.modulo (S m'') 10 :: nat_to_digits_fueled (Nat.div (S m'') 10) m'').
        f_equal.
        assert (Hdiv_lt : (Nat.div (S m'') 10 < S m'')%nat) by (apply Nat.div_lt; lia).
        assert (Hk'div : (k' >= Nat.div (S m'') 10)%nat) by lia.
        assert (Hm'div : (m'' >= Nat.div (S m'') 10)%nat) by lia.
        rewrite (IH (Nat.div (S m'') 10) Hdiv_lt k' Hk'div).
        rewrite (IH (Nat.div (S m'') 10) Hdiv_lt m'' Hm'div).
        reflexivity.
  }
  assert (Hdecomp : forall (n : nat), (n > 0)%nat -> nat_to_digits n = (n mod 10)%nat :: nat_to_digits (n / 10)%nat).
  { intros n Hn.
    unfold nat_to_digits.
    destruct n as [|n'].
    - lia.
    - change (Nat.modulo (S n') 10 :: nat_to_digits_fueled (Nat.div (S n') 10) n' = Nat.modulo (S n') 10 :: nat_to_digits_fueled (Nat.div (S n') 10) (Nat.div (S n') 10)).
      f_equal.
      assert (Hlt : (Nat.div (S n') 10 < S n')%nat) by (apply Nat.div_lt; lia).
      apply Hfuel. lia.
  }
  assert (Hzdiv : forall (m : Z), 0 <= m -> Z.to_nat (m / 10) = (Z.to_nat m / 10)%nat).
  { intros m Hm. apply Z2Nat.inj_div; [exact Hm | lia]. }
  assert (Heven_digit : forall (d : nat), (d < 10)%nat -> (d mod 2 = 0)%nat -> odd_digit_bool_104 d = false).
  { intros d Hdlt Hd.
    destruct d as [|[|[|[|[|[|[|[|[|[|d'']]]]]]]]]]; try reflexivity; try (compute in Hd; lia); lia.
  }
  assert (Hodd_digit : forall (d : nat), (d < 10)%nat -> (d mod 2 <> 0)%nat -> odd_digit_bool_104 d = true).
  { intros d Hdlt Hd.
    destruct d as [|[|[|[|[|[|[|[|[|[|d'']]]]]]]]]]; try reflexivity; try (compute in Hd; lia); lia.
  }
  assert (Hhas : forall n, (n > 0)%nat -> (has_only_odd_digits_bool n = odd_digit_bool_104 (n mod 10)%nat && has_only_odd_digits_bool (n / 10)%nat)%bool).
  { intros n Hn. unfold has_only_odd_digits_bool at 1. rewrite Hdecomp by exact Hn. reflexivity. }
  assert (Heven_impl : forall (m : Z), 0 < m -> m mod 2 = 0 -> has_only_odd_digits_bool (Z.to_nat m) = false).
  { intros m Hm Hmod.
    assert (Hmnat : (0 < Z.to_nat m)%nat) by (destruct m; simpl; lia).
    rewrite Hhas by exact Hmnat.
    assert (Hmod2nat : (Z.to_nat m mod 2 = 0)%nat).
    { assert (Hinj : Z.to_nat (m mod 2) = (Z.to_nat m mod 2)%nat) by (apply Z2Nat.inj_mod; lia).
      rewrite Hmod in Hinj.
      assert (Hz0 : Z.to_nat 0 = 0%nat) by reflexivity.
      rewrite Hz0 in Hinj.
      lia. }
    assert (Hdlt : (Z.to_nat m mod 10 < 10)%nat) by (apply Nat.mod_upper_bound; lia).
    assert (Heven : odd_digit_bool_104 ((Z.to_nat m mod 10)%nat) = false).
    { apply (Heven_digit ((Z.to_nat m mod 10)%nat) Hdlt).
      assert (Hconv : ((Z.to_nat m mod 10 mod 2)%nat = (Z.to_nat m mod 2)%nat)).
      { pose proof (Nat.div_mod (Z.to_nat m) 10 ltac:(lia)) as Hdm10.
        pose proof (Nat.div_mod (Z.to_nat m) 2 ltac:(lia)) as Hdm2.
        pose proof (Nat.div_mod ((Z.to_nat m mod 10)%nat) 2 ltac:(lia)) as Hdmm2.
        pose proof (Nat.mod_upper_bound (Z.to_nat m) 2 ltac:(lia)) as Hmb2.
        pose proof (Nat.mod_upper_bound ((Z.to_nat m mod 10)%nat) 2 ltac:(lia)) as Hmbm2.
        lia. }
      rewrite Hconv. exact Hmod2nat. }
    rewrite Heven. rewrite Bool.andb_false_l. reflexivity.
  }
  assert (Hodd_impl : forall (m : Z), 0 < m -> m mod 2 <> 0 -> has_only_odd_digits_bool (Z.to_nat m) = has_only_odd_digits_bool (Z.to_nat (m / 10))).
  { intros m Hm Hmod.
    assert (Hmnat : (0 < Z.to_nat m)%nat) by (destruct m; simpl; lia).
    rewrite Hhas by exact Hmnat.
    assert (Hmod2nat : (Z.to_nat m mod 2 <> 0)%nat).
    { assert (Hinj : Z.to_nat (m mod 2) = (Z.to_nat m mod 2)%nat) by (apply Z2Nat.inj_mod; lia).
      assert (Hmod_nonneg : 0 <= m mod 2) by (apply Z.mod_bound_pos; lia).
      rewrite <- Hinj.
      intro Hc.
      assert (Hz0nat : Z.to_nat 0 = 0%nat) by reflexivity.
      assert (Hle : (Z.to_nat (m mod 2) <= Z.to_nat 0)%nat).
      { rewrite Hz0nat. lia. }
      assert (Hz0 : 0 <= 0) by lia.
      apply (proj2 (Z2Nat.inj_le (m mod 2) 0 Hmod_nonneg Hz0)) in Hle.
      lia. }
    assert (Hdlt : (Z.to_nat m mod 10 < 10)%nat) by (apply Nat.mod_upper_bound; lia).
    assert (Hodd_digit_true : odd_digit_bool_104 ((Z.to_nat m mod 10)%nat) = true).
    { apply (Hodd_digit ((Z.to_nat m mod 10)%nat) Hdlt).
      assert (Hconv : ((Z.to_nat m mod 10 mod 2)%nat = (Z.to_nat m mod 2)%nat)).
      { pose proof (Nat.div_mod (Z.to_nat m) 10 ltac:(lia)) as Hdm10.
        pose proof (Nat.div_mod (Z.to_nat m) 2 ltac:(lia)) as Hdm2.
        pose proof (Nat.div_mod ((Z.to_nat m mod 10)%nat) 2 ltac:(lia)) as Hdmm2.
        pose proof (Nat.mod_upper_bound (Z.to_nat m) 2 ltac:(lia)) as Hmb2.
        pose proof (Nat.mod_upper_bound ((Z.to_nat m mod 10)%nat) 2 ltac:(lia)) as Hmbm2.
        lia. }
      rewrite Hconv. exact Hmod2nat. }
    rewrite Hodd_digit_true.
    rewrite Bool.andb_true_l.
    rewrite Hzdiv by lia.
    reflexivity.
  }
  assert (Hkey : forall (v n u : Z),
    0 <= v -> 0 <= n ->
    odd_digit_scan_state v n u ->
    (u = 1 -> n = 0 -> has_only_odd_digits_bool (Z.to_nat v) = true) /\
    (u = 0 -> has_only_odd_digits_bool (Z.to_nat v) = false)).
  { intros v n u Hv Hn Hst.
    induction Hst.
    - split.
      + intros _ Hn0. subst. unfold has_only_odd_digits_bool. unfold nat_to_digits. reflexivity.
      + intros Hc. discriminate.
    - destruct IHst as [IH1 _].
      split.
      + intros Hc. discriminate.
      + intros _.
        rewrite IH1 by lia.
        apply Heven_impl; assumption.
    - destruct IHst as [IH1 _].
      split.
      + intros _ Hn0.
        rewrite IH1 by lia.
        unfold has_only_odd_digits_bool. unfold nat_to_digits. reflexivity.
      + intros Hc. discriminate.
  }
  split_pure_spatial.
  - cancel.
  - Right.
    split_pure_spatial.
    * cancel.
    * split_pures.
      -- dump_pre_spatial. reflexivity.
      -- dump_pre_spatial.
         unfold has_even_digit.
         apply (proj2 (Hkey value_pre num u) (lia) (lia) H5 (eq_refl)).
Qed.

Lemma proof_of_p104_unique_digits_entail_wit_1 : p104_unique_digits_entail_wit_1.
Proof.
  pre_process.
  Exists nil.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite Zlength_nil. reflexivity.
    + dump_pre_spatial.
      unfold unique_digits_prefix.
      split; [lia | simpl. reflexivity].
Qed.

Lemma proof_of_p104_unique_digits_entail_wit_4_1 : p104_unique_digits_entail_wit_4_1.
Proof.
  pre_process.
  Exists (app output_l_2 (cons (Znth i input_l 0) nil)).
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite Zlength_app. rewrite Zlength_cons. rewrite Zlength_nil. simpl.
      assumption.
    + dump_pre_spatial.
      unfold unique_digits_prefix in *.
      destruct H11 as [Hirange Hfilt].
      split; [lia | ].
      assert (Hsub : sublist 0 (i + 1) input_l = app (sublist 0 i input_l) (cons (Znth i input_l 0) nil)).
      { rewrite <- (sublist_self input_l (i + 1)) at 1 by lia.
        rewrite (sublist_split 0 (i + 1) i input_l) by lia.
        rewrite (sublist_single 0 i input_l) by lia.
        simpl. reflexivity.
      }
      rewrite Hsub.
      unfold only_odd_digits in H0.
      rewrite H0.
      rewrite Hfilt.
      reflexivity.
Qed.

Lemma proof_of_p104_unique_digits_entail_wit_4_2 : p104_unique_digits_entail_wit_4_2.
Proof.
  pre_process.
  Exists output_l_2.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold unique_digits_prefix in *.
      destruct H9 as [Hirange Hfilt].
      split; [lia | ].
      assert (Hsub : sublist 0 (i + 1) input_l = app (sublist 0 i input_l) (cons (Znth i input_l 0) nil)).
      { rewrite <- (sublist_self input_l (i + 1)) at 1 by lia.
        rewrite (sublist_split 0 (i + 1) i input_l) by lia.
        rewrite (sublist_single 0 i input_l) by lia.
        simpl. reflexivity.
      }
      rewrite Hsub.
      unfold has_even_digit in H1.
      rewrite H1.
      rewrite Hfilt.
      reflexivity.
Qed.

Lemma proof_of_p104_unique_digits_return_wit_1 : p104_unique_digits_return_wit_1.
Proof.
  pre_process.
  Exists data_2.
  Exists sorted_l.
  Exists output_size_2.
  Exists data_2.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold unique_digits_prefix in *.
      destruct H16 as [Hirange Hfilt].
      assert (Hsublist : sublist 0 x_size_pre input_l = input_l).
      { apply sublist_self. exact H7. }
      rewrite H8 in Hfilt.
      rewrite Hsublist in Hfilt.
      unfold sorted_int_list_by in H10.
      rewrite Z.eqb_refl in H10.
      specialize (H10 output_l_2 H13).
      assert (Hmap_filt : map Z.to_nat output_l_2 = filter_odd_digits_nat (map Z.to_nat input_l)).
      { rewrite <- Hfilt.
        assert (Hfm : forall (l : list Z),
          map Z.to_nat (filter_odd_digits l) = filter_odd_digits_nat (map Z.to_nat l)).
        { induction l as [|h t IH].
          - reflexivity.
          - simpl.
            destruct (has_only_odd_digits_bool (Z.to_nat h)) eqn:E.
            + simpl. f_equal. exact IH.
            + simpl. exact IH.
        }
        apply Hfm.
      }
      unfold problem_104_spec.
      unfold unique_digits_impl.
      rewrite H10.
      rewrite Hmap_filt.
      reflexivity.
Qed.

Lemma proof_of_p104_unique_digits_partial_solve_wit_4_pure : p104_unique_digits_partial_solve_wit_4_pure.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial.
      unfold problem_104_pre in *.
      assert (Hlen : (Z.to_nat i < length input_l)%nat).
      { pose proof (Zlength_correct input_l) as Hzl.
        rewrite Hzl in *.
        assert (Hi0 : 0 <= i) by assumption.
        assert (Hzl0 : 0 <= Z.of_nat (length input_l)) by lia.
        apply (proj1 (Z2Nat.inj_lt i (Z.of_nat (length input_l)) Hi0 Hzl0)).
        lia.
      }
      pose proof (proj1 (Forall_nth _ (fun n => 0 < n < INT_MAX) H5 (Z.to_nat i) 0) Hlen) as Hnth.
      assert (HZnth : Znth i input_l 0 = nth (Z.to_nat i) input_l 0) by reflexivity.
      rewrite HZnth in *.
      lia.
    + dump_pre_spatial.
      unfold problem_104_pre in *.
      assert (Hlen : (Z.to_nat i < length input_l)%nat).
      { pose proof (Zlength_correct input_l) as Hzl.
        rewrite Hzl in *.
        assert (Hi0 : 0 <= i) by assumption.
        assert (Hzl0 : 0 <= Z.of_nat (length input_l)) by lia.
        apply (proj1 (Z2Nat.inj_lt i (Z.of_nat (length input_l)) Hi0 Hzl0)).
        lia.
      }
      pose proof (proj1 (Forall_nth _ (fun n => 0 < n < INT_MAX) H5 (Z.to_nat i) 0) Hlen) as Hnth.
      assert (HZnth : Znth i input_l 0 = nth (Z.to_nat i) input_l 0) by reflexivity.
      rewrite HZnth in *.
      lia.
Qed.

Lemma proof_of_p104_unique_digits_partial_solve_wit_6_pure : p104_unique_digits_partial_solve_wit_6_pure.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
Qed.
