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
From SimpleC.EE.CAV.verify_20260702_18443216120_p121_solutions Require Import p121_solutions_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p121_solutions.
Local Open Scope sac.

Lemma sum_odd_at_even_upto_tail_zero :
  forall (i : Z) (l : list Z), 0 <= i -> 2 * i >= Zlength l ->
  sum_odd_at_even_upto i l = sum_odd_at_even_upto (Zlength l) l.
Proof.
  intros i l Hi Hge. unfold sum_odd_at_even_upto.
  assert (Hoob : forall (m : Z) (l1 : list Z), m >= Zlength l1 -> Znth m l1 0 = 0).
  { intros m l1 Hm.
    assert (Hnil : forall (p : Z), Znth p nil 0 = 0) by (intros p; cbn; destruct (Z.to_nat p); reflexivity).
    rewrite <- (app_nil_r l1) at 1.
    rewrite app_Znth2. 2: exact Hm.
    apply Hnil. }
  assert (Hstep : forall (n : nat), Znth (2 * Z.of_nat n) l 0 = 0 ->
                         sum_odd_at_even_upto_nat (S n) l = sum_odd_at_even_upto_nat n l).
  { intros n Hn. cbn beta iota zeta delta [sum_odd_at_even_upto_nat]. rewrite Hn. cbn [Z.rem Z.eqb]. reflexivity. }
  assert (Hext : forall (n m : nat), Nat.le n m ->
    (forall k, Nat.le n k -> Nat.lt k m -> Znth (2 * Z.of_nat k) l 0 = 0) ->
    sum_odd_at_even_upto_nat m l = sum_odd_at_even_upto_nat n l).
  { intros n m0. induction m0 as [| m' IH]; intros Hnm Hprop.
    - assert (n = 0%nat) by lia. subst. cbn. reflexivity.
    - destruct (le_lt_dec n m') as [Hle | Hgt].
      + erewrite Hstep. 2: { apply (Hprop m'); lia. }
        apply IH. lia. intros k Hk1 Hk2. apply (Hprop k); lia.
      + assert (n = S m') by lia. subst. reflexivity. }
  destruct (le_lt_dec (Z.to_nat (Zlength l)) (Z.to_nat i)) as [Hle | Hgt].
  + apply Hext. exact Hle.
    intros k Hk1 Hk2.
    assert (HkZ : 2 * Z.of_nat k >= Zlength l).
    { assert (Hkl : Z.of_nat (Z.to_nat (Zlength l)) <= Z.of_nat k) by (apply Nat2Z.inj_le; exact Hk1).
      rewrite (Z2Nat.id (Zlength l) (Zlength_nonneg l)) in Hkl. lia. }
    apply Hoob. exact HkZ.
  + symmetry. apply Hext. lia.
    intros k Hk1 Hk2.
    assert (HkZ : 2 * Z.of_nat k >= Zlength l).
    { assert (Hkl : Z.of_nat (Z.to_nat i) <= Z.of_nat k) by (apply Nat2Z.inj_le; exact Hk1).
      rewrite (Z2Nat.id i Hi) in Hkl. lia. }
    apply Hoob. exact HkZ.
Qed.

Lemma proof_of_p121_solutions_return_wit_1 : p121_solutions_return_wit_1.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - dump_pre_spatial.
    unfold problem_121_spec.
    assert (Hge : 2 * i >= Zlength lv) by (rewrite Hlen; lia).
    rewrite H5.
    apply (sum_odd_at_even_upto_tail_zero i lv H3 Hge).
Qed.

Lemma proof_of_p121_solutions_safety_wit_10 : p121_solutions_safety_wit_10.
Proof.
  pre_process.
  prop_apply IntArray.full_Zlength.
  Intros_p Hlen.
  split_pures.
  + dump_pre_spatial.
    assert (Hb : 2 * i < Zlength lv) by (rewrite Hlen; lia).
    destruct (H3 i H4 Hb) as [[_ _] [Hlo Hhi]].
    rewrite <- H6 in Hhi.
    assert (Heq : Znth (2 * i) lv 0 = Znth (i * 2) lv 0) by (f_equal; lia).
    rewrite Heq in Hhi.
    lia.
  + dump_pre_spatial.
    assert (Hb : 2 * i < Zlength lv) by (rewrite Hlen; lia).
    destruct (H3 i H4 Hb) as [[_ _] [Hlo Hhi]].
    rewrite <- H6 in Hlo.
    assert (Heq : Znth (2 * i) lv 0 = Znth (i * 2) lv 0) by (f_equal; lia).
    rewrite Heq in Hlo.
    lia.
Qed.

Lemma proof_of_p121_solutions_entail_wit_1 : p121_solutions_entail_wit_1.
Proof. pre_process. Qed.

Lemma proof_of_p121_solutions_entail_wit_2_1 : p121_solutions_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold sum_odd_at_even_upto.
      replace (i + 1) with (Z.succ i) by lia.
      rewrite Z2Nat.inj_succ by lia.
      cbn beta iota zeta delta [sum_odd_at_even_upto_nat].
      rewrite Z2Nat.id by lia.
      unfold sum_odd_at_even_upto in H6.
      rewrite <- H6.
      assert (Heq : Znth (2 * i) lv 0 = Znth (i * 2) lv 0) by (f_equal; lia).
      rewrite Heq.
      rewrite H.
      rewrite Z.eqb_refl.
      reflexivity.
Qed.

Lemma proof_of_p121_solutions_entail_wit_2_2 : p121_solutions_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold sum_odd_at_even_upto.
      replace (i + 1) with (Z.succ i) by lia.
      rewrite Z2Nat.inj_succ by lia.
      cbn beta iota zeta delta [sum_odd_at_even_upto_nat].
      rewrite Z2Nat.id by lia.
      unfold sum_odd_at_even_upto in H6.
      rewrite <- H6.
      assert (Heq : Znth (2 * i) lv 0 = Znth (i * 2) lv 0) by (f_equal; lia).
      rewrite Heq.
      assert (Hf : Z.eqb (Z.rem (Znth (i * 2) lv 0) 2) 1 = false) by (apply Z.eqb_neq; exact H).
      rewrite Hf.
      reflexivity.
Qed.
