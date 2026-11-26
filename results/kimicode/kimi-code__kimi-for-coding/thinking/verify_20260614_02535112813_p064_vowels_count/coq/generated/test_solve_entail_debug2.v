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
From SimpleC.EE.CAV.verify_20260614_02535112813_p064_vowels_count Require Import p064_vowels_count_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p064_vowels_count.
Local Open Scope sac.

Lemma Znth_app_l :
  forall (l : list Z) (i : Z),
    0 <= i < Zlength l ->
    Znth i (l ++ 0 :: nil) 0 = Znth i l 0.
Proof.
  intros l i Hi.
  rewrite app_Znth1; try auto; try lia.
Qed.

Lemma count_regular_vowels_upto_S :
  forall (i : Z) (l : list Z),
    0 <= i < Zlength l ->
    count_regular_vowels_upto (i + 1) l =
    count_regular_vowels_upto i l + (if is_regular_vowel (Znth i l 0) then 1 else 0).
Admitted.

Ltac dbg :=
  pre_process;
  match goal with
  | Hlen : Zlength ?l = ?len |- _ =>
      rewrite Hlen in *;
      rewrite Znth_app_l in * by lia
  end;
  split_pure_spatial;
  [ cancel
  | split_pures;
    try (match goal with
         | Hc : ?c = count_regular_vowels_upto ?i ?l |- _ =>
             rewrite Hc;
             rewrite count_regular_vowels_upto_S by lia;
             match goal with
             | H0 : Znth i l 0 = _ |- _ => idtac "H matched"; rewrite H0
             | _ => idtac "H not matched"
             end;
             simpl; try lia; idtac "end block"
         end);
    try assumption; try lia; try reflexivity ].

Lemma test : p064_vowels_count_entail_wit_2_1.
Proof. dbg. Admitted.
