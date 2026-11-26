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
From SimpleC.EE.CAV.verify_20260615_14552017930_p051_remove_vowels Require Import p051_remove_vowels_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p051_remove_vowels.
Local Open Scope sac.

Lemma proof_of_p051_remove_vowels_entail_wit_1 : p051_remove_vowels_entail_wit_1.
Proof.
  pre_process.
  subst retval_2.
  Exists (@nil Z).
  sep_apply_l_atomic (CharArray.undef_full_to_undef_seg retval (len + 1)).
  unfold remove_vowels_prefix.
  simpl.
  rewrite (CharArray.full_empty retval 0).
  split_pure_spatial.
  - cancel (CharArray.undef_seg retval 0 (len + 1)).
    cancel ((( &( "n" ))) # Int |-> len).
    cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try lia; try assumption.
  all: try lia; try reflexivity.
Qed.

Lemma proof_of_p051_remove_vowels_entail_wit_2_1 : p051_remove_vowels_entail_wit_2_1.
Proof.
  pre_process.
  Exists out_l_2.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out j out_l_2).
    cancel (CharArray.undef_seg out j (len + 1)).
  - split_pures; dump_pre_spatial; try lia; try assumption.
    assert (Happ : forall a b, remove_vowels_list (app a b) = app (remove_vowels_list a) (remove_vowels_list b)).
    {
      induction a; intros; simpl.
      - reflexivity.
      - rewrite IHa. destruct (is_vowel a); reflexivity.
    }
    match goal with
    | Hpref : out_l_2 = remove_vowels_prefix i l |- _ => rewrite Hpref
    end.
    unfold remove_vowels_prefix.
    change (firstn (Z.to_nat (i + 1)) l) with (sublist 0 (i + 1) l).
    change (firstn (Z.to_nat i) l) with (sublist 0 i l).
    rewrite (sublist_split 0 (i + 1) i l) by lia.
    rewrite (sublist_single i l 0) by lia.
    rewrite Happ. simpl.
    assert (Hnth : Znth i l 0 = Znth i (app l (cons 0 nil)) 0).
    {
      symmetry.
      rewrite app_Znth1 by lia.
      reflexivity.
    }
    rewrite Hnth.
    repeat match goal with
    | H : Znth i (app l (cons 0 nil)) 0 = _ |- _ => rewrite H
    end.
    simpl.
    reflexivity.
Qed.
