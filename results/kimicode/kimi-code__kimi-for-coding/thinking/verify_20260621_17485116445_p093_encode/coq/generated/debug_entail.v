Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Lia.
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

Lemma p093_Znth_app_l_gen : forall (i: Z) (l: list Z) (e d: Z),
  0 <= i -> i < Zlength l -> Znth i (app l (cons e nil)) d = Znth i l d.
Proof.
  intros. unfold Znth.
  assert (Z.to_nat i < length l)%nat by (rewrite Zlength_correct in H0; lia).
  rewrite app_nth1; auto; reflexivity.
Qed.

Lemma p093_Znth_app_last : forall (i: Z) (l: list Z) (e d: Z),
  i = Zlength l -> Znth i (app l (cons e nil)) d = e.
Proof.
  intros. unfold Znth. subst.
  replace (Z.to_nat (Zlength l)) with (length l) by (rewrite Zlength_correct; lia).
  rewrite app_nth2; [|auto with arith].
  replace (length l - length l)%nat with 0%nat by lia.
  simpl. reflexivity.
Qed.

Lemma proof_of_p093_encode_entail_wit_2_1 : p093_encode_entail_wit_2_1.
Proof.
  unfold p093_encode_entail_wit_2_1. intros.
  Exists (app prefix_2 (cons ((Znth i (app l (cons 0 nil)) 0) - 32) nil)).
  pre_process_default.
  entailer!.
  - intros k Hk. assert (k < i \/ k = i) by lia. destruct H.
    + rewrite (p093_Znth_app_l_gen k prefix_2 _ 0);
        [apply H20; lia | lia | rewrite H19; assumption].
    + subst. rewrite p093_Znth_app_last.
      * apply H20; lia.
      * rewrite H19. reflexivity.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
Qed.
