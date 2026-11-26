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
From SimpleC.EE.CAV.verify_20260609_07161832115_p048_is_palindrome Require Import p048_is_palindrome_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal char_array_strategy_proof.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p048_is_palindrome.
Local Open Scope sac.

Lemma proof_of_p048_is_palindrome_entail_wit_2 : p048_is_palindrome_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - reflexivity.
  - split_pures; dump_pre_spatial.
    + lia.
    + lia.
    + lia.
    + lia.
    + lia.
    + intros k [Hk0 Hkn].
      apply H6; lia.
    + intros k [Hk0 Hki].
      destruct (Z_lt_ge_dec k i) as [Hlt | Hge].
      * apply H7; lia.
      * assert (k = i) by lia.
        subst k.
        assert (Hlen : n <= Zlength l).
        { destruct (Z_lt_ge_dec (Zlength l) n) as [Hlt_len | Hge_len].
          - exfalso.
            assert (Hrange : 0 <= Zlength l < n).
            { split; [apply Zlength_nonneg | exact Hlt_len]. }
            pose proof (H6 (Zlength l) Hrange) as Hnz.
            unfold Znth in Hnz.
            assert (Hnat : Z.to_nat (Zlength l) = length l).
            { rewrite Zlength_correct.
              rewrite Nat2Z.id.
              reflexivity. }
            assert (Hnat_le : (length l <= Z.to_nat (Zlength l))%nat) by (rewrite Hnat; lia).
            rewrite nth_overflow in Hnz by exact Hnat_le.
            contradiction.
          - lia.
        }
        assert (Hi_len : i < Zlength l) by lia.
        assert (Hj_len : j < Zlength l) by lia.
        pose proof H as Hij_eq.
        rewrite app_Znth1 in Hij_eq by lia.
        rewrite app_Znth1 in Hij_eq by lia.
        replace (n - 1 - i) with j by lia.
        exact Hij_eq.
Qed.

Lemma proof_of_p048_is_palindrome_return_wit_1 : p048_is_palindrome_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + intros k [Hk0 Hkn].
      apply H1; lia.
    + split.
      * intro _.
        unfold p048_is_palindrome.problem_48_spec, p048_is_palindrome.bool_of, p048_is_palindrome.palindrome.
        intros k [Hk0 Hkn] Hlt.
        assert (k < i) by lia.
        apply H5; lia.
      * intro _.
        exact I.
Qed.

Lemma proof_of_p048_is_palindrome_return_wit_2 : p048_is_palindrome_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + intros k [Hk0 Hkn].
      apply H1; lia.
    + split.
      * intro _.
        exact I.
      * intro Hpal.
        unfold p048_is_palindrome.problem_48_spec, p048_is_palindrome.bool_of, p048_is_palindrome.palindrome in Hpal.
        specialize (Hpal i).
        assert (0 <= i < n) by lia.
        assert (i < n - 1 - i) by lia.
        specialize (Hpal H8 H9).
        assert (n - 1 - i = j) by lia.
        rewrite H10 in Hpal.
        contradiction.
Qed.

Lemma proof_of_p048_is_palindrome_return_wit_3 : p048_is_palindrome_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel.
  - split_pures.
    + intros k [Hk0 Hkn].
      apply H1; lia.
    + split.
      * intro _.
        unfold p048_is_palindrome.problem_48_spec, p048_is_palindrome.bool_of, p048_is_palindrome.palindrome.
        split; intro Hpal.
        -- intros k [Hk0 Hkn] Hlt.
           lia.
        -- exact I.
      * intro _.
        exact I.
Qed.
