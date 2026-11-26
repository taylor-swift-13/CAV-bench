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
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260613_14201514724_p073_smallest_change Require Import p073_smallest_change_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p073_smallest_change.
Local Open Scope sac.

Lemma proof_of_p073_smallest_change_entail_wit_1 : p073_smallest_change_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p073_smallest_change_safety_wit_9 : p073_smallest_change_safety_wit_9.
Proof.
  pre_process.
  pose proof (H5 i H6 ltac:(rewrite <- H3; lia)) as Hrange.
  subst out.
  destruct Hrange as [_ [Hlo Hhi]].
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p073_smallest_change_entail_wit_2_1 : p073_smallest_change_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre lv).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      subst out.
      unfold count_half_mismatches_upto.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)).
      2:{
        rewrite Z2Nat.inj_add by lia.
        simpl.
        lia.
      }
      simpl.
      replace (Z.of_nat (Z.to_nat i)) with i by (symmetry; apply Z2Nat.id; lia).
      destruct (Z.eqb (Znth i lv 0) (Znth (Zlength lv - 1 - i) lv 0)) eqn:Heqb.
      * apply Z.eqb_eq in Heqb.
        rewrite <- H3 in Heqb.
        contradiction.
      * reflexivity.
Qed.

Lemma proof_of_p073_smallest_change_entail_wit_2_2 : p073_smallest_change_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre lv).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      subst out.
      unfold count_half_mismatches_upto.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)).
      2:{
        rewrite Z2Nat.inj_add by lia.
        simpl.
        lia.
      }
      simpl.
      replace (Z.of_nat (Z.to_nat i)) with i by (symmetry; apply Z2Nat.id; lia).
      destruct (Z.eqb (Znth i lv 0) (Znth (Zlength lv - 1 - i) lv 0)) eqn:Heqb.
      * rewrite Z.add_0_r.
        reflexivity.
      * apply Z.eqb_neq in Heqb.
        rewrite <- H3 in Heqb.
        contradiction.
Qed.

Lemma proof_of_p073_smallest_change_return_wit_1 : p073_smallest_change_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre lv).
  - subst out.
    unfold problem_73_spec.
    dump_pre_spatial.
    assert (Hlower : Zlength lv - 1 <= 2 * i) by lia.
    destruct (Z_le_gt_dec (2 * i) (Zlength lv - 1)) as [Hle | Hgt].
    + assert (Hcase : 2 * i = Zlength lv - 1) by lia.
      assert (Hdiv : Zlength lv / 2 = i).
      {
        assert (Hz : Zlength lv = 2 * i + 1) by lia.
        rewrite Hz.
        replace (2 * i + 1) with (i * 2 + 1) by lia.
        rewrite Z.div_add_l by lia.
        rewrite Z.div_small by lia.
        lia.
      }
      rewrite Hdiv.
      reflexivity.
    + assert (Hcase : 2 * i = Zlength lv) by lia.
      assert (Hdiv : Zlength lv / 2 = i).
      {
        rewrite <- Hcase.
        rewrite Z.mul_comm.
        rewrite Z.div_mul by lia.
        lia.
      }
      rewrite Hdiv.
      reflexivity.
Qed.
