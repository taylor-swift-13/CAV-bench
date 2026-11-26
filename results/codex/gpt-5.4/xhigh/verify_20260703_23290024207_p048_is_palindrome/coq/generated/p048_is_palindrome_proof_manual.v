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
From SimpleC.EE.CAV.verify_20260703_23290024207_p048_is_palindrome Require Import p048_is_palindrome_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p048_is_palindrome.
Local Open Scope sac.

Lemma proof_of_p048_is_palindrome_entail_wit_2 : p048_is_palindrome_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (n + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z.eq_dec k i) as [-> | Hneq].
      * rewrite app_Znth1 in H by lia.
        rewrite app_Znth1 in H by lia.
        rewrite <- H10.
        exact H.
      * match goal with
        | Hprev : forall t : Z, 0 <= t < i -> _ |- _ =>
            apply Hprev; lia
        end.
Qed. 

Lemma proof_of_p048_is_palindrome_return_wit_1 : p048_is_palindrome_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (n + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial.
      unfold problem_48_spec, bool_of, palindrome.
      rewrite Z.eqb_refl.
      split.
      * intros _ k Hk Hmid.
        assert (k < i) by lia.
        rewrite H2.
        apply H10.
        lia.
      * intros _.
        reflexivity.
Qed. 

Lemma proof_of_p048_is_palindrome_return_wit_2 : p048_is_palindrome_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (n + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial.
      unfold problem_48_spec, bool_of, palindrome.
      simpl.
      split.
      * intros Hfalse.
        discriminate Hfalse.
      * intros Hpal.
        rewrite app_Znth1 in H by lia.
        rewrite app_Znth1 in H by lia.
        specialize (Hpal i).
        assert (Hi_range : 0 <= i < Zlength l) by lia.
        assert (Hi_mid : i < Zlength l - 1 - i) by lia.
        specialize (Hpal Hi_range Hi_mid).
        rewrite H3 in Hpal.
        rewrite <- H10 in Hpal.
        contradiction.
Qed. 

Lemma proof_of_p048_is_palindrome_return_wit_3 : p048_is_palindrome_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (n + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H7.
    + dump_pre_spatial.
      unfold problem_48_spec, bool_of, palindrome.
      rewrite Z.eqb_refl.
      split.
      * intros _ k Hk _.
        lia.
      * intros _.
        reflexivity.
Qed. 
