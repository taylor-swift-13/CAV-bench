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
From SimpleC.EE.CAV.verify_20260615_11215817340_p034_unique Require Import p034_unique_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p034_unique.
Local Open Scope sac.

Lemma proof_of_contains_entail_wit_2 : contains_entail_wit_2.
Proof.
  pre_process.
  entailer!.
  intros k Hk.
  destruct (Z.eq_dec k i) as [-> | Hneq].
  - replace (i - 0) with i in H by lia; exact H.
  - apply H6; lia.
Qed.

Lemma proof_of_contains_return_wit_1 : contains_return_wit_1.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - dump_pre_spatial.
    right.
    split; [reflexivity |].
    split; [|reflexivity].
    unfold list_not_contains, list_contains.
    intros Hin.
    apply In_nth with (d := 0) in Hin.
    destruct Hin as [n [Hn Hnth]].
    assert (i = n_pre) by lia.
    subst i.
    assert (0 <= Z.of_nat n < n_pre) by (rewrite <- H3 in *; lia).
    specialize (H6 (Z.of_nat n) H0).
    unfold Znth in H6.
    rewrite <- Hnth in H6.
    contradiction.
Qed.

Lemma proof_of_contains_return_wit_2 : contains_return_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.seg a_pre 0 n_pre l).
  - dump_pre_spatial.
    left.
    split; [discriminate |].
    split; [|reflexivity].
    unfold list_contains.
    replace (i - 0) with i in H by lia.
    rewrite <- H in *.
    apply nth_In with (n := Z.to_nat i) (l := l) (d := 0).
    rewrite <- H3.
    lia.
Qed.
