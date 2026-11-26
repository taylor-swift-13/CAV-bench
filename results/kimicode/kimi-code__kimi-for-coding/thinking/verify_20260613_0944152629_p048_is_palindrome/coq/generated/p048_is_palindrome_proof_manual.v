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
From SimpleC.EE.CAV.verify_20260613_0944152629_p048_is_palindrome Require Import p048_is_palindrome_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p048_is_palindrome.
Local Open Scope sac.

Lemma proof_of_p048_is_palindrome_return_wit_3 : p048_is_palindrome_return_wit_3.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (n + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try lia.
    all: try solve [intros k Hk; apply H1; lia].
    all: try solve [unfold problem_48_spec, palindrome, bool_of;
                    assert (Heq : (1 =? 1)%Z = true) by reflexivity;
                    rewrite Heq;
                    split;
                    [ intros _ k Hk1 Hk2;
                      rewrite H4 in Hk1;
                      assert (n = 0) by lia;
                      lia
                    | intros _; auto ]].
Qed.

Lemma proof_of_p048_is_palindrome_entail_wit_2 : p048_is_palindrome_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (n + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try lia.
    all: try (intros; try lia; try (apply H10; lia); try assumption; try (apply H15; lia)).
    assert (Hk : k_3 < i \/ k_3 = i) by lia.
    destruct Hk as [Hlt | Heq].
    + apply H7; lia.
    + subst k_3.
      rewrite app_Znth1 in H by lia.
      rewrite app_Znth1 in H by lia.
      replace (n - 1 - i) with j by lia.
      rewrite H.
      reflexivity.
Qed.

Lemma proof_of_p048_is_palindrome_return_wit_1 : p048_is_palindrome_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (n + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try lia.
    all: try solve [intros k Hk; apply H9; lia].
    all: try solve [unfold problem_48_spec, palindrome, bool_of;
                    assert (Heq : (1 =? 1)%Z = true) by reflexivity;
                    rewrite Heq;
                    split;
                    [ intros _ k Hk1 Hk2;
                      rewrite H12;
                      assert (k < i) by lia;
                      apply H6; lia
                    | intros _; auto ]].
Qed.

Lemma proof_of_p048_is_palindrome_return_wit_2 : p048_is_palindrome_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full text_pre (n + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try lia.
    all: try solve [intros k Hk; apply H10; lia].
    all: try solve [unfold problem_48_spec, palindrome, bool_of;
                    split;
                    [ intros Hf; discriminate Hf
                    | intros Hp;
                      assert (Heq : Znth i l 0 = Znth (Zlength l - 1 - i) l 0)
                        by (apply Hp; lia);
                      rewrite H13 in Heq;
                      rewrite app_Znth1 in H by lia;
                      rewrite app_Znth1 in H by lia;
                      replace (Znth j l 0) with (Znth (n - 1 - i) l 0) in H
                        by (replace j with (n - 1 - i) by lia; reflexivity);
                      contradiction ]].
Qed.
