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
From SimpleC.EE.CAV.verify_20260617_23430831135_p061_correct_bracketing Require Import p061_correct_bracketing_goal.
From SimpleC.EE.CAV.verify_20260617_23430831135_p061_correct_bracketing Require Import p061_correct_bracketing_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Require Import p061_correct_bracketing.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p061_correct_bracketing_entail_wit_1 : p061_correct_bracketing_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  unfold paren_nonnegative_prefix.
  entailer!.
Qed.

Lemma proof_of_p061_correct_bracketing_entail_wit_2_1 : p061_correct_bracketing_entail_wit_2_1.
Proof.
  pre_process.
  assert (Hi_len : 0 <= i < Zlength l).
  { rewrite H5. lia. }
  assert (Hi40 : Znth i l 0 <> 40).
  { intro Hi40.
    apply H1.
    pose proof (@app_Znth1 Z 0 l (cons 0 nil) i Hi_len) as Happ.
    rewrite Happ.
    exact Hi40. }
  assert (Hi41 : Znth i l 0 <> 41).
  { intro Hi41.
    apply H0.
    pose proof (@app_Znth1 Z 0 l (cons 0 nil) i Hi_len) as Happ.
    rewrite Happ.
    exact Hi41. }
  assert (Hstep : paren_level_upto (i + 1) l = level).
  { rewrite H11.
    unfold paren_level_upto.
    rewrite Z2Nat.inj_add by lia.
    rewrite Nat.add_1_r.
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    unfold paren_delta.
    set (c := Znth i l 0).
    destruct (Z.eqb c 40) eqn:Heq40.
    { apply Z.eqb_eq in Heq40. subst c. contradiction. }
    destruct (Z.eqb c 41) eqn:Heq41.
    { apply Z.eqb_eq in Heq41. subst c. contradiction. }
    lia. }
  entailer!.
  intros k Hk.
  destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
  - apply H12. lia.
  - assert (k = i) by lia.
    subst k.
    rewrite Hstep.
    lia.
Qed.

Lemma proof_of_p061_correct_bracketing_entail_wit_2_2 : p061_correct_bracketing_entail_wit_2_2.
Proof.
  pre_process.
  assert (Hi_len : 0 <= i < Zlength l).
  { rewrite H5. lia. }
  assert (Hi41 : Znth i l 0 = 41).
  { pose proof (@app_Znth1 Z 0 l (cons 0 nil) i Hi_len) as Happ.
    rewrite <- Happ.
    exact H0. }
  assert (Hstep : paren_level_upto (i + 1) l = level - 1).
  { rewrite H11.
    unfold paren_level_upto.
    rewrite Z2Nat.inj_add by lia.
    rewrite Nat.add_1_r.
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    unfold paren_delta.
    replace (Znth i l 0) with 41 by now symmetry.
    simpl.
    lia. }
  entailer!.
  intros k Hk.
  destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
  - apply H12. lia.
  - assert (k = i) by lia.
    subst k.
    rewrite Hstep.
    lia.
Qed.

Lemma proof_of_p061_correct_bracketing_entail_wit_2_3 : p061_correct_bracketing_entail_wit_2_3.
Proof.
  pre_process.
  assert (Hi_len : 0 <= i < Zlength l).
  { rewrite H4. lia. }
  assert (Hi40 : Znth i l 0 = 40).
  { pose proof (@app_Znth1 Z 0 l (cons 0 nil) i Hi_len) as Happ.
    rewrite <- Happ.
    exact H0. }
  assert (Hstep : paren_level_upto (i + 1) l = level + 1).
  { rewrite H10.
    unfold paren_level_upto.
    rewrite Z2Nat.inj_add by lia.
    rewrite Nat.add_1_r.
    simpl.
    replace (Z.of_nat (Z.to_nat i)) with i by lia.
    unfold paren_delta.
    replace (Znth i l 0) with 40 by now symmetry.
    simpl.
    lia. }
  entailer!.
  intros k Hk.
  destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
  - apply H11. lia.
  - assert (k = i) by lia.
    subst k.
    rewrite Hstep.
    lia.
Qed.

Lemma proof_of_p061_correct_bracketing_return_wit_1 : p061_correct_bracketing_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = len) by lia.
  assert (Hzlen : Zlength l = i) by lia.
  assert (Hspec : problem_61_spec l 1).
  { unfold problem_61_spec, bool_of, paren_balanced.
    split.
    - intros _.
      split.
      + rewrite Hzlen.
        rewrite <- H9.
        lia.
      + rewrite Hzlen.
        exact H10.
    - intros _.
      reflexivity. }
  entailer!.
Qed.

Lemma proof_of_p061_correct_bracketing_return_wit_2 : p061_correct_bracketing_return_wit_2.
Proof.
  pre_process.
  assert (Hi : i = len) by lia.
  assert (Hzlen : Zlength l = i) by lia.
  assert (Hspec : problem_61_spec l 0).
  { unfold problem_61_spec, bool_of, paren_balanced.
    split.
    - discriminate.
    - intros Hbal.
      destruct Hbal as [Hbal _].
      rewrite Hzlen in Hbal.
      rewrite <- H9 in Hbal.
      lia. }
  entailer!.
Qed.

Lemma proof_of_p061_correct_bracketing_return_wit_3 : p061_correct_bracketing_return_wit_3.
Proof.
  pre_process.
  assert (Hi_len : 0 <= i < Zlength l).
  { rewrite H5. lia. }
  assert (Hi41 : Znth i l 0 = 41).
  { pose proof (@app_Znth1 Z 0 l (cons 0 nil) i Hi_len) as Happ.
    rewrite <- Happ.
    exact H0. }
  assert (Hspec : problem_61_spec l 0).
  { unfold problem_61_spec, bool_of, paren_balanced.
    split.
    - discriminate.
    - intros Hbal.
      destruct Hbal as [_ Hnonneg].
      assert (Hstep : paren_level_upto (i + 1) l = level - 1).
      { rewrite H11.
        unfold paren_level_upto.
        rewrite Z2Nat.inj_add by lia.
        rewrite Nat.add_1_r.
        simpl.
        replace (Z.of_nat (Z.to_nat i)) with i by lia.
        unfold paren_delta.
        replace (Znth i l 0) with 41 by now symmetry.
        simpl.
        lia. }
      assert (Hzlen : Zlength l = len) by exact H5.
      specialize (Hnonneg i).
      rewrite Hzlen in Hnonneg.
      rewrite Hstep in Hnonneg.
      lia. }
  entailer!.
Qed.
