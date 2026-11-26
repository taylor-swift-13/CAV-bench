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
From SimpleC.EE.CAV.proof_20260622_2111459378_p005_intersperse Require Import p005_intersperse_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p005_intersperse.
Local Open Scope sac.

Lemma proof_of_p005_intersperse_entail_wit_1 : p005_intersperse_entail_wit_1.
Proof.
  pre_process.
  assert (Hlenpos : 0 < Z.of_nat (length l)) by (rewrite <- Zlength_correct, H2; lia).
  rewrite (intersperse_list_sublist_one l delimeter_pre Hlenpos).
  replace (0 + 1) with 1 by lia.
  sep_apply (IntArray.seg_single out_pre 0 (Znth 0 l 0)).
  replace (0 + 1) with 1 by lia.
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; try exact H0; try exact H1; try exact H2.
Qed.

Lemma proof_of_p005_intersperse_entail_wit_2 : p005_intersperse_entail_wit_2.
Proof.
  pre_process.
  rewrite (intersperse_list_sublist_snoc l i delimeter_pre).
  2: { rewrite <- Zlength_correct. rewrite H2. lia. }
  rewrite <- app_assoc.
  change ((delimeter_pre :: nil) ++ Znth i l 0 :: nil) with
    (delimeter_pre :: Znth i l 0 :: nil).
  split_pure_spatial.
  - cancel.
  - split_pures; dump_pre_spatial; try lia; try exact H0; try exact H1; try exact H2.
Qed.

Lemma proof_of_p005_intersperse_return_wit_1 : p005_intersperse_return_wit_1.
Proof.
  pre_process.
  Exists (intersperse_list l delimeter_pre).
  assert (Hi : i = numbers_size_pre) by lia.
  assert (Hk : k = 2 * numbers_size_pre - 1) by lia.
  subst i k.
  rewrite (sublist_self l numbers_size_pre) by exact (eq_sym H2).
  rewrite IntArray.undef_seg_empty.
  sep_apply (IntArray.seg_to_full out_pre 0 (2 * numbers_size_pre - 1)
    (intersperse_list l delimeter_pre)).
  replace (out_pre + 0 * sizeof ( INT )) with out_pre by lia.
  rewrite Z.sub_0_r.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial.
      assert (Hne : l <> nil).
      {
        intro Hl.
        rewrite Hl in H2.
        rewrite Zlength_nil in H2.
        lia.
      }
      rewrite intersperse_list_length by exact Hne.
      lia.
Qed.
