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
From SimpleC.EE.CAV.verify_20260627_22491214289_p156_int_to_mini_romank Require Import p156_int_to_mini_romank_goal p156_int_to_mini_romank_lib.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p156_int_to_mini_romank.
Local Open Scope sac.

Lemma debug_wit2 : append_roman_digit_return_wit_2.
Proof.
  pre_process.
  Exists (cons five_pre (cons one_pre (cons one_pre (cons one_pre nil)))).
  split_pure_spatial.
  - replace (pos_pre + 1 + 1 + 1 + 1) with (pos_pre + 4) by lia.
    sep_apply_l_atomic (char_array_full_app_assoc_l out_pre (pos_pre + 4) ((prefix ++ five_pre :: nil) ++ one_pre :: nil) (cons one_pre nil) (cons one_pre nil)).
    sep_apply_l_atomic (char_array_full_app_assoc_l out_pre (pos_pre + 4) (prefix ++ five_pre :: nil) (cons one_pre nil) (cons one_pre (cons one_pre nil))).
    sep_apply_l_atomic (char_array_full_app_assoc_l out_pre (pos_pre + 4) prefix (cons five_pre nil) (cons one_pre (cons one_pre (cons one_pre nil)))).
    simpl.
    replace (CharArray.undef_seg out_pre (pos_pre + 3 + 1) cap) with (CharArray.undef_seg out_pre (pos_pre + 4) cap).
    + cancel.
    + f_equal. lia.
  - split_pures.
    + dump_pre_spatial. unfold roman_digit, roman_digit_list. assert (digit_pre = 8) by lia. subst. reflexivity.
    + dump_pre_spatial; lia.
    + dump_pre_spatial; lia.
    + dump_pre_spatial. repeat rewrite Zlength_cons. rewrite Zlength_nil. lia.
Qed.
