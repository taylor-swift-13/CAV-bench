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
From SimpleC.EE.CAV.verify_20260720_20183213408_p085_add Require Import p085_add_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p085_add.
Local Open Scope sac.

Lemma proof_of_p085_add_safety_wit_14 : p085_add_safety_wit_14.
Proof.
  pre_process.
  split_pures.
  + dump_pre_spatial.
    assert (Hlt : 2 * i + 1 < Zlength lv).
    { rewrite <- H3. rewrite (Z.mul_comm i 2) in H0. exact H0. }
    destruct (H5 i H6 Hlt) as [[_ _] [Hle_min Hle_max]].
    rewrite H8. rewrite (Z.mul_comm i 2). exact Hle_max.
  + dump_pre_spatial.
    assert (Hlt : 2 * i + 1 < Zlength lv).
    { rewrite <- H3. rewrite (Z.mul_comm i 2) in H0. exact H0. }
    destruct (H5 i H6 Hlt) as [[_ _] [Hle_min Hle_max]].
    rewrite H8. rewrite (Z.mul_comm i 2). exact Hle_min.
Qed.

Lemma proof_of_p085_add_entail_wit_1 : p085_add_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p085_add_entail_wit_2_1 : p085_add_entail_wit_2_1.
Proof.
  pre_process.
  split_pures.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite H8.
      unfold sum_even_at_odd_upto.
      assert (Hzn : Z.to_nat (i + 1) = S (Z.to_nat i)).
      { rewrite Z2Nat.inj_add by lia.
        assert (H1n : Z.to_nat 1 = 1%nat) by reflexivity.
        rewrite H1n. lia. }
      rewrite Hzn.
      cbn [sum_even_at_odd_upto_nat].
      rewrite Z2Nat.id by lia.
      rewrite (Z.mul_comm i 2).
      rewrite (Z.mul_comm i 2) in H.
      destruct (Z.eqb (Z.rem (Znth (2 * i + 1) lv 0) 2) 0) eqn:Heq.
      * reflexivity.
      * apply Z.eqb_neq in Heq. exfalso. apply Heq. exact H.
Qed.

Lemma proof_of_p085_add_entail_wit_2_2 : p085_add_entail_wit_2_2.
Proof.
  pre_process.
  split_pures.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite H8.
      unfold sum_even_at_odd_upto.
      assert (Hzn : Z.to_nat (i + 1) = S (Z.to_nat i)).
      { rewrite Z2Nat.inj_add by lia.
        assert (H1n : Z.to_nat 1 = 1%nat) by reflexivity.
        rewrite H1n. lia. }
      rewrite Hzn.
      cbn [sum_even_at_odd_upto_nat].
      rewrite Z2Nat.id by lia.
      rewrite (Z.mul_comm i 2) in H.
      destruct (Z.eqb (Z.rem (Znth (2 * i + 1) lv 0) 2) 0) eqn:Heq.
      * apply Z.eqb_eq in Heq. exfalso. apply H. exact Heq.
      * reflexivity.
Qed.

Lemma proof_of_p085_add_return_wit_1 : p085_add_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - dump_pre_spatial.
    unfold problem_85_spec.
    rewrite H7.
    assert (Hd : Zlength lv / 2 = i).
    { rewrite <- H2. symmetry.
      apply Z.div_unique with (r := lst_size_pre - 2 * i); lia. }
    rewrite Hd.
    reflexivity.
Qed.
