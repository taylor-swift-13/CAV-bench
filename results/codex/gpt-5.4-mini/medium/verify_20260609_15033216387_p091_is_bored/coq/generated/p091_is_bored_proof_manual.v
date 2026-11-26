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
From SimpleC.EE.CAV.verify_20260609_15033216387_p091_is_bored Require Import p091_is_bored_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge p091_is_bored.
Local Open Scope sac.

Lemma proof_of_p091_is_bored_entail_wit_1 : p091_is_bored_entail_wit_1.
Proof.
  pre_process.
  split_pures.
  rewrite H.
  entailer!.
Qed.

Lemma proof_of_p091_is_bored_return_wit_1 : p091_is_bored_return_wit_1.
Proof.
  pre_process.
  split_pures.
  assert (Happ :
            forall (l1 l2 : list Z) (st : Z * Z * Z),
              bored_state_list (l1 ++ l2) st =
              bored_state_list l2 (bored_state_list l1 st)).
  {
    intros l1.
    induction l1 as [|a l1 IH]; intros l2 st; simpl.
    - reflexivity.
    - rewrite IH. reflexivity.
  }
  assert (Hprefix :
            forall n l,
              (n <= length l)%nat ->
              bored_state_after_nat n l = bored_state_list (List.firstn n l) (0, 1, 0)).
  {
    induction n as [|n IH]; intros l0 Hlen; simpl.
    - reflexivity.
    - destruct l0 as [|a l']; simpl in *; try lia.
      assert (Hlen' : (n <= length l')%nat) by lia.
      assert (Hlen'' : (n <= length (a :: l'))%nat).
      { simpl; lia. }
      specialize (IH (a :: l') Hlen'').
      simpl in IH.
      rewrite IH.
      assert (Hfirst :
                List.firstn (S n) (a :: l') =
                (List.firstn n (a :: l') ++ (List.nth n (a :: l') 0 :: nil)%list)%list).
      {
        assert (Hlt : (n < length (a :: l'))%nat) by lia.
        pose proof (firstn_skipSn 0 n (a :: l') Hlt) as Hdecomp.
        rewrite Hdecomp.
        rewrite List.firstn_app.
        rewrite List.firstn_all2 by lia.
        simpl.
        rewrite app_nil_r.
        reflexivity.
      }
      rewrite Hfirst.
      rewrite <- Happ.
      reflexivity.
  }
  assert (Hspec : problem_91_spec l sum).
  {
    unfold problem_91_spec.
    rewrite H10.
    subst i.
    unfold bored_sum_prefix.
    rewrite Z2Nat.id by lia.
    pose proof (Hprefix (Z.to_nat len) l) as H.
    assert ((Z.to_nat len <= length l)%nat) by (rewrite H4, Zlength_correct; lia).
    specialize (H H0).
    simpl in H.
    rewrite H.
    reflexivity.
  }
  rewrite Hspec.
  entailer!.
Qed.
