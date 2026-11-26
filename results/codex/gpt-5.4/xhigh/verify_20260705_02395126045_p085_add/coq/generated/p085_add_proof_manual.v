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
From SimpleC.EE.CAV.verify_20260705_02395126045_p085_add Require Import p085_add_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p085_add.
Local Open Scope sac.

Lemma proof_of_p085_add_entail_wit_1 : p085_add_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p085_add_entail_wit_2_1 : p085_add_entail_wit_2_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      subst s.
      unfold sum_even_at_odd_upto.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      simpl.
      replace (Z.of_nat (Z.to_nat i)) with i by lia.
      replace
        (match i with
         | 0 => 0
         | Z.pos y' => Z.pos y'~0
         | Z.neg y' => Z.neg y'~0
         end + 1) with (i * 2 + 1).
      2: { destruct i; simpl; lia. }
      change ((Znth (i * 2 + 1) lv 0) % 2 = 0) in H.
      rewrite H.
      reflexivity.
Qed.

Lemma proof_of_p085_add_entail_wit_2_2 : p085_add_entail_wit_2_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      subst s.
      unfold sum_even_at_odd_upto.
      replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
      simpl.
      replace (Z.of_nat (Z.to_nat i)) with i by lia.
      replace
        (match i with
         | 0 => 0
         | Z.pos y' => Z.pos y'~0
         | Z.neg y' => Z.neg y'~0
         end + 1) with (i * 2 + 1).
      2: { destruct i; simpl; lia. }
      assert (Z.eqb (Z.rem (Znth (i * 2 + 1) lv 0) 2) 0 = false) as Heq.
      { apply Z.eqb_neq. change (Z.rem (Znth (i * 2 + 1) lv 0) 2 <> 0) in H. exact H. }
      rewrite Heq.
      reflexivity.
Qed.

Lemma proof_of_p085_add_safety_wit_14 : p085_add_safety_wit_14.
Proof.
  pre_process.
  subst s.
  pose proof (H6 i H4) as Hrange.
  assert (2 * i + 1 < Zlength lv) by (rewrite <- H1; lia).
  specialize (Hrange H7).
  destruct Hrange as [_ [Hlow Hhigh]].
  replace (2 * i + 1) with (i * 2 + 1) in Hlow by lia.
  replace (2 * i + 1) with (i * 2 + 1) in Hhigh by lia.
  split_pures.
  - dump_pre_spatial. exact Hhigh.
  - dump_pre_spatial. exact Hlow.
Qed.

Lemma proof_of_p085_add_return_wit_1 : p085_add_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre lv).
  - dump_pre_spatial.
    subst s.
    unfold problem_85_spec.
    assert (Hd : Zlength lv = 2 * i \/ Zlength lv = 2 * i + 1) by lia.
    destruct Hd as [Hd | Hd].
    + rewrite Hd.
      replace (2 * i) with (i * 2) by lia.
      rewrite Z.div_mul by lia.
      reflexivity.
    + rewrite Hd.
      replace (2 * i + 1) with (i * 2 + 1) by lia.
      rewrite Z.div_add_l by lia.
      rewrite Z.div_small by lia.
      replace (i + 0) with i by lia.
      reflexivity.
Qed.
