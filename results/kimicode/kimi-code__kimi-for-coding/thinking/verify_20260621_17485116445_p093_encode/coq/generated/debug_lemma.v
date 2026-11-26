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
From SimpleC.EE.CAV.verify_20260621_17485116445_p093_encode Require Import p093_encode_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p093_encode.
Require Import string_bridge.
Local Open Scope sac.

Lemma p093_Zlength_l : forall (len: Z) (l: list Z) (message: Z),
  CharArray.full message (len + 1) (app l (cons 0 nil)) |-- “ Zlength l = len ”.
Proof.
  intros.
  prop_apply (CharArray.full_Zlength message (len + 1) (app l (cons 0 nil))).
  Intros.
  rewrite Zlength_app in H.
  rewrite Zlength_cons in H.
  rewrite Zlength_nil in H.
  entailer!.
Qed.
