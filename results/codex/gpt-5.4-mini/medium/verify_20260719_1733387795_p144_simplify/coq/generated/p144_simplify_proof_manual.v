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
Require Import p144_simplify_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list_scope.
Import naive_C_Rules.
Local Open Scope sac.

Lemma proof_of_p144_simplify_safety_wit_7 : p144_simplify_safety_wit_7.
Proof.
  pre_process.
  sep_apply_l_atomic (CharArray.full_split_to_missing_i x_pre i (lenx + 1)
    (app (lx) ((cons (0) (nil)))) 0).
  - dump_pre_spatial.
    lia.
  - prop_apply (store_char_range (x_pre + i * sizeof (CHAR))
      (Znth i (app (lx) ((cons (0) (nil)))) 0)).
    Intros_p Hchar.
    replace Byte.max_signed with 127 in Hchar by reflexivity.
    replace Byte.min_signed with (-128) in Hchar by reflexivity.
    assert (Hz : -128 <= Znth i (app (lx) ((cons (0) (nil)))) 0 <= 127) by exact Hchar.
    split_pures.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      lia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_8 : p144_simplify_safety_wit_8.
Proof.
  pre_process.
  sep_apply_l_atomic (CharArray.full_split_to_missing_i x_pre i (lenx + 1)
    (app (lx) ((cons (0) (nil)))) 0).
  - dump_pre_spatial.
    lia.
  - prop_apply (store_char_range (x_pre + i * sizeof (CHAR))
      (Znth i (app (lx) ((cons (0) (nil)))) 0)).
    Intros_p Hchar.
    replace Byte.max_signed with 127 in Hchar by reflexivity.
    replace Byte.min_signed with (-128) in Hchar by reflexivity.
    assert (Hz : -128 <= Znth i (app (lx) ((cons (0) (nil)))) 0 <= 127) by exact Hchar.
    split_pures.
    + dump_pre_spatial.
      lia.
    + dump_pre_spatial.
      lia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_12 : p144_simplify_safety_wit_12.
Proof.
  pre_process.
  sep_apply_l_atomic (CharArray.full_split_to_missing_i x_pre i (lenx + 1)
    (app (lx) ((cons (0) (nil)))) 0).
  - dump_pre_spatial.
    lia.
  - split_pures.
    + lia.
    + lia.
Qed.

Lemma proof_of_p144_simplify_safety_wit_13 : p144_simplify_safety_wit_13.
Proof.
  pre_process.
  sep_apply_l_atomic (CharArray.full_split_to_missing_i x_pre i (lenx + 1)
    (app (lx) ((cons (0) (nil)))) 0).
  - dump_pre_spatial.
    lia.
  - split_pures.
    + lia.
    + lia.
Qed.
