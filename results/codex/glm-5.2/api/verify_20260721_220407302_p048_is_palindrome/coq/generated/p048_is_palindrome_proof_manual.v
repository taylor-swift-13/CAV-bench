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
From SimpleC.EE.CAV.verify_20260721_220407302_p048_is_palindrome Require Import p048_is_palindrome_goal.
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
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial.
      intros k_2 [Hk1 Hk2].
      destruct (Z.eq_dec k_2 i) as [Heq | Hneq].
      * subst k_2.
        assert (Hi_app : Znth i (l ++ 0 :: nil) 0 = Znth i l 0)
          by (apply app_Znth1; split; [exact H2 | lia]).
        assert (Hj_app : Znth j (l ++ 0 :: nil) 0 = Znth j l 0)
          by (apply app_Znth1; split; [exact H3 | lia]).
        rewrite Hi_app in H.
        rewrite Hj_app in H.
        assert (Hj_eq : j = n - 1 - i) by lia.
        rewrite Hj_eq in H.
        exact H.
      * apply (H6 k_2).
        split; [exact Hk1 | lia].
Qed.

Lemma proof_of_p048_is_palindrome_return_wit_1 : p048_is_palindrome_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial.
      unfold problem_48_spec, bool_of.
      split.
      * intros _.
        unfold palindrome.
        intros k [Hk1 Hk2] Hk3.
        rewrite H0.
        apply (H5 k).
        split; [exact Hk1 | lia].
      * intros _. reflexivity.
Qed.

Lemma proof_of_p048_is_palindrome_return_wit_2 : p048_is_palindrome_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial.
      unfold problem_48_spec, bool_of.
      assert (Hbf : Z.eqb 0 1 = false) by reflexivity.
      rewrite Hbf.
      split.
      * intros Habsurd. discriminate.
      * intros Hpalin.
        assert (Hi_app : Znth i (l ++ 0 :: nil) 0 = Znth i l 0)
          by (apply app_Znth1; split; [exact H2 | lia]).
        assert (Hj_app : Znth j (l ++ 0 :: nil) 0 = Znth j l 0)
          by (apply app_Znth1; split; [exact H3 | lia]).
        assert (Hj_eq : j = Zlength l - 1 - i) by lia.
        assert (Hi_palin : Znth i l 0 = Znth (Zlength l - 1 - i) l 0).
        { apply (Hpalin i). split; [exact H2 | lia]. lia. }
        exfalso.
        apply H.
        rewrite Hi_app.
        rewrite Hj_app.
        rewrite Hj_eq.
        exact Hi_palin.
Qed.

Lemma proof_of_p048_is_palindrome_return_wit_3 : p048_is_palindrome_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial.
      unfold problem_48_spec, bool_of.
      split.
      * intros _.
        unfold palindrome.
        intros k [Hk1 Hk2] Hk3.
        lia.
      * intros _. reflexivity.
Qed.
