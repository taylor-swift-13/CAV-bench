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
From SimpleC.EE.CAV.verify_20260609_0054596722_p011_string_xor Require Import p011_string_xor_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Local Open Scope sac.
Lemma proof_of_p011_string_xor_entail_wit_1_1 : p011_string_xor_entail_wit_1_1.
Proof.
  pre_process.
  destruct (Z_lt_ge_dec nb na) as [Hlt | Hge].
  - left.
    entailer!.
    Exists l.
    entailer!.
    lia.
  - right.
    entailer!.
    Exists l.
    entailer!.
    lia.
Qed.

Lemma proof_of_p011_string_xor_entail_wit_1_2 : p011_string_xor_entail_wit_1_2.
Proof.
  pre_process.
  right.
  entailer!.
  Exists l.
  entailer!.
  lia.
Qed.

Lemma proof_of_p011_string_xor_return_wit_1 : p011_string_xor_return_wit_1.
Proof.
  pre_process.
  Exists (sublist 0 na (replace_Znth na 0 out_l_2)) na.
  entailer!.
  - rewrite sublist_split with (mid := na) (hi := na + 1) (l := replace_Znth na 0 out_l_2); try lia.
    rewrite sublist_single; try lia.
    rewrite Znth_replace_Znth_Same by lia.
    reflexivity.
Qed.

Lemma proof_of_p011_string_xor_return_wit_2 : p011_string_xor_return_wit_2.
Proof.
  pre_process.
  Exists (sublist 0 nb (replace_Znth nb 0 out_l_2)) nb.
  entailer!.
  - rewrite sublist_split with (mid := nb) (hi := nb + 1) (l := replace_Znth nb 0 out_l_2); try lia.
    rewrite sublist_single; try lia.
    rewrite Znth_replace_Znth_Same by lia.
    reflexivity.
Qed.
