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
From SimpleC.EE.CAV.verify_20260609_0913283729_p061_correct_bracketing Require Import p061_correct_bracketing_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p061_correct_bracketing.
Local Open Scope sac.

Lemma proof_of_p061_correct_bracketing_entail_wit_1 : p061_correct_bracketing_entail_wit_1.
Proof.
  pre_process.
  split_pures.
  subst retval.
  entailer!.
  unfold paren_nonnegative_prefix.
  intros k Hk.
  lia.
Qed.

Axiom proof_of_p061_correct_bracketing_entail_wit_2_1 : p061_correct_bracketing_entail_wit_2_1.
Axiom proof_of_p061_correct_bracketing_entail_wit_2_2 : p061_correct_bracketing_entail_wit_2_2.
Axiom proof_of_p061_correct_bracketing_entail_wit_2_3 : p061_correct_bracketing_entail_wit_2_3.
Axiom proof_of_p061_correct_bracketing_return_wit_1 : p061_correct_bracketing_return_wit_1.
Axiom proof_of_p061_correct_bracketing_return_wit_2 : p061_correct_bracketing_return_wit_2.
Axiom proof_of_p061_correct_bracketing_return_wit_3 : p061_correct_bracketing_return_wit_3.

Lemma proof_of_p061_correct_bracketing_safety_wit_4 : p061_correct_bracketing_safety_wit_4.
Proof.
  pre_process.
  split_pures.
  prop_apply (store_int_range (&("level")) level).
  prop_apply (store_int_range (&("n")) len).
  entailer!.
  assert (Hpl : forall n, paren_level_upto_nat n l <= Z.of_nat n).
  { induction n; simpl.
    - lia.
    - unfold paren_delta.
      destruct (Z.eqb (Znth (Z.of_nat n) l 0) 40);
      destruct (Z.eqb (Znth (Z.of_nat n) l 0) 41);
      lia.
  }
  assert (Hle_i : level <= i).
  { subst level.
    unfold paren_level_upto.
    eapply Z.le_trans with (m := Z.of_nat (Z.to_nat i)).
    - apply Hpl.
    - rewrite Z2Nat.id by lia.
      lia.
  }
  change (Int.max_signed) with 2147483647 in *.
  change (Int.min_signed) with (-2147483648) in *.
  assert (Hlenmax : len <= 2147483647) by lia.
  assert (Hi1 : i + 1 <= len) by lia.
  assert (Hl1 : level + 1 <= i + 1) by lia.
  eapply Z.le_trans.
  2: exact Hlenmax.
  eapply Z.le_trans.
  2: exact Hi1.
  exact Hl1.
  entailer!.
Qed.
