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
From SimpleC.EE.CAV.verify_20260617_14495124242_p140_fix_spaces Require Import p140_fix_spaces_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p140_fix_spaces.
Local Open Scope sac.

Lemma proof_of_p140_fix_spaces_entail_wit_1 : p140_fix_spaces_entail_wit_1.
Proof.
  pre_process.
  subst retval_2.
  sep_apply_l_atomic (CharArray.undef_full_to_undef_seg retval (len + 1)).
  unfold fix_spaces_prefix, fix_spaces_state.
  simpl.
  rewrite (CharArray.full_empty retval 0).
  split_pure_spatial.
  - cancel (CharArray.undef_seg retval 0 (len + 1)).
    cancel (CharArray.full text_pre (len + 1) (app l (cons 0 nil))).
    cancel (((&( "n"))) # Int |-> len).
  - entailer!.
    + unfold ascii_range.
      intros i [Hi1 Hi2].
      rewrite Zlength_nil in Hi2.
      lia.
Qed.

Lemma proof_of_p140_fix_spaces_entail_wit_2_1 : p140_fix_spaces_entail_wit_2_1.
Proof.
  pre_process.
  entailer!.
  Show.
Qed.

Lemma proof_of_p140_fix_spaces_entail_wit_2_2 : p140_fix_spaces_entail_wit_2_2.
Proof.
  pre_process.
  entailer!.
Qed.

Lemma proof_of_p140_fix_spaces_entail_wit_2_3 : p140_fix_spaces_entail_wit_2_3.
Proof.
  pre_process.
  entailer!.
Qed.

Lemma proof_of_p140_fix_spaces_entail_wit_2_4 : p140_fix_spaces_entail_wit_2_4.
Proof.
  pre_process.
  entailer!.
Qed.

Lemma proof_of_p140_fix_spaces_entail_wit_2_5 : p140_fix_spaces_entail_wit_2_5.
Proof.
  pre_process.
  entailer!.
Qed.
