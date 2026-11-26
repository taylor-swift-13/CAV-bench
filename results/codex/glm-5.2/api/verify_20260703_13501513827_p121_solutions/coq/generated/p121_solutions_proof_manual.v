Require Import Coq.ZArith.ZArith.
Require Import Coq.micromega.Lia.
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
From SimpleC.EE.CAV.verify_20260703_13501513827_p121_solutions Require Import p121_solutions_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p121_solutions.
Local Open Scope sac.

Lemma Znth_ge_length : forall (lv : list Z) (idx : Z),
  idx >= Zlength lv -> 0 <= idx -> Znth idx lv 0 = 0.
Proof.
  intros lv idx Hge Hpos.
  unfold Znth.
  apply nth_overflow.
  assert (Hlen : Zlength lv = Z.of_nat (length lv)) by apply Zlength_correct.
  rewrite Hlen in Hge.
  zify. lia.
Qed.

Lemma sum_odd_nat_zero_tail : forall (n m : nat) (lv : list Z),
  (m <= n)%nat ->
  (forall k : nat, (m <= k)%nat -> (k < n)%nat -> Znth (2 * Z.of_nat k) lv 0 = 0) ->
  sum_odd_at_even_upto_nat n lv = sum_odd_at_even_upto_nat m lv.
Proof.
  intros n. elim n.
  - intros m lv Hmn Hzero. inversion Hmn. reflexivity.
  - intros n' IHn' m lv Hmn Hzero.
    destruct (Nat.le_gt_cases m n') as [Hle | Hgt].
    + cbn [sum_odd_at_even_upto_nat].
      assert (Hzero' : forall k, (m <= k)%nat -> (k < n')%nat -> Znth (2 * Z.of_nat k) lv 0 = 0).
      { intros k Hmk Hkn. apply Hzero; lia. }
      rewrite (IHn' m lv Hle Hzero').
      assert (Hz : Znth (2 * Z.of_nat n') lv 0 = 0) by (apply Hzero; lia).
      rewrite Hz. simpl. lia.
    + assert (Heq : m = S n') by lia. subst. reflexivity.
Qed.

Lemma sum_odd_at_even_upto_beyond :
  forall lv i, 0 <= i -> i * 2 >= Zlength lv ->
  sum_odd_at_even_upto (Zlength lv) lv = sum_odd_at_even_upto i lv.
Proof.
  intros lv i Hi Hbound.
  unfold sum_odd_at_even_upto.
  destruct (Zlength lv <=? i)%Z eqn:Hcmp.
  + apply Z.leb_le in Hcmp.
    symmetry.
    apply sum_odd_nat_zero_tail.
    -- assert (Hid2 : Z.of_nat (Z.to_nat (Zlength lv)) = Zlength lv) by (apply Z2Nat.id; apply Zlength_nonneg).
       assert (Hid1 : Z.of_nat (Z.to_nat i) = i) by (apply Z2Nat.id; assumption).
       lia.
    -- intros k Hmk Hkn.
       apply Znth_ge_length.
       assert (Hid2 : Z.of_nat (Z.to_nat (Zlength lv)) = Zlength lv) by (apply Z2Nat.id; apply Zlength_nonneg).
       assert (Hid1 : Z.of_nat (Z.to_nat i) = i) by (apply Z2Nat.id; assumption).
       lia.
       lia.
  + apply Z.leb_gt in Hcmp.
    apply sum_odd_nat_zero_tail.
    -- assert (Hid2 : Z.of_nat (Z.to_nat (Zlength lv)) = Zlength lv) by (apply Z2Nat.id; apply Zlength_nonneg).
       assert (Hid1 : Z.of_nat (Z.to_nat i) = i) by (apply Z2Nat.id; assumption).
       lia.
    -- intros k Hmk Hkn.
       apply Znth_ge_length.
       assert (Hid2 : Z.of_nat (Z.to_nat (Zlength lv)) = Zlength lv) by (apply Z2Nat.id; apply Zlength_nonneg).
       assert (Hid1 : Z.of_nat (Z.to_nat i) = i) by (apply Z2Nat.id; assumption).
       lia.
       lia.
Qed.

Lemma sum_odd_step : forall i lv, 0 <= i ->
  sum_odd_at_even_upto (i + 1) lv =
  (if Z.eqb (Z.rem (Znth (i * 2) lv 0) 2) 1
   then sum_odd_at_even_upto i lv + Znth (i * 2) lv 0
   else sum_odd_at_even_upto i lv).
Proof.
  intros i lv Hi.
  unfold sum_odd_at_even_upto.
  rewrite Z2Nat.inj_add by lia.
  replace (Pos.to_nat 1) with 1%nat by reflexivity.
  rewrite Nat.add_1_r.
  cbn [sum_odd_at_even_upto_nat].
  rewrite Z2Nat.id by lia.
  rewrite (Z.mul_comm 2 i).
  reflexivity.
Qed.

Lemma proof_of_p121_solutions_safety_wit_10 : p121_solutions_safety_wit_10.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (H2ilt : 2 * i < Zlength lv) by (rewrite <- H3; lia).
    destruct (H5 i H6 H2ilt) as [_ Hpair].
    rewrite <- H8 in Hpair.
    replace (2 * i) with (i * 2) in Hpair by lia.
    lia.
  - dump_pre_spatial.
    assert (H2ilt : 2 * i < Zlength lv) by (rewrite <- H3; lia).
    destruct (H5 i H6 H2ilt) as [_ Hpair].
    rewrite <- H8 in Hpair.
    replace (2 * i) with (i * 2) in Hpair by lia.
    lia.
Qed.

Lemma proof_of_p121_solutions_entail_wit_1 : p121_solutions_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p121_solutions_entail_wit_2_1 : p121_solutions_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Hstep := sum_odd_step i lv H6).
      rewrite <- H8 in Hstep.
      rewrite Hstep.
      assert (Hrem1 : Z.eqb (Z.rem (Znth (i * 2) lv 0) 2) 1 = true).
      { apply Z.eqb_eq. exact H. }
      rewrite Hrem1.
      reflexivity.
Qed.

Lemma proof_of_p121_solutions_entail_wit_2_2 : p121_solutions_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Hstep := sum_odd_step i lv H6).
      rewrite <- H8 in Hstep.
      rewrite Hstep.
      assert (Hrem1 : Z.eqb (Z.rem (Znth (i * 2) lv 0) 2) 1 = false).
      { apply Z.eqb_neq. exact H. }
      rewrite Hrem1.
      reflexivity.
Qed.

Lemma proof_of_p121_solutions_return_wit_1 : p121_solutions_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - dump_pre_spatial.
    unfold problem_121_spec.
    rewrite H7.
    assert (Hexit : i * 2 >= Zlength lv) by (rewrite <- H2; exact H).
    symmetry. apply sum_odd_at_even_upto_beyond; [exact H5 | exact Hexit].
Qed.
