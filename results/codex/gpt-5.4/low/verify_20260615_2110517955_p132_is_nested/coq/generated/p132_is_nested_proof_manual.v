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
From SimpleC.EE.CAV.verify_20260615_2110517955_p132_is_nested Require Import p132_is_nested_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p132_is_nested.
Local Open Scope sac.

Lemma proof_of_p132_is_nested_entail_wit_1 : p132_is_nested_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  entailer!.
Qed.

Lemma proof_of_p132_is_nested_entail_wit_2_1 : p132_is_nested_entail_wit_2_1.
Proof.
  pre_process.
  entailer!.
  assert (Happ : forall (st : Z) (prefix : list Z) (x : Z),
      subseq_state_list st (prefix ++ x :: nil) =
      subseq_step (subseq_state_list st prefix) x).
  {
    intros st prefix.
    revert st.
    induction prefix as [|a prefix IH]; intros st x; simpl.
    - reflexivity.
    - rewrite IH. reflexivity.
  }
  assert (Hstep :
    subseq_state_prefix (i + 1) l =
    subseq_step (subseq_state_prefix i l) (Znth i (l ++ 0 :: nil) 0)).
  {
    unfold subseq_state_prefix in *.
    replace (Z.to_nat (i + 1)) with (Z.to_nat i + 1)%nat by lia.
    assert (Hi : (0 <= Z.to_nat i < length l)%nat).
    { rewrite Zlength_correct in H2. lia. }
    pose proof (sublist_one_ele' 0 (Z.to_nat i) l Hi) as Hprefix.
    unfold Nsublist in Hprefix.
    simpl in Hprefix.
    rewrite Hprefix.
    rewrite Happ.
    change (nth (Z.to_nat i) l 0) with (Znth i l 0).
    rewrite <- (@app_Znth1 Z 0 l (0 :: nil) i) by (rewrite H2; lia).
    reflexivity.
  }
  rewrite Hstep.
  assert (Hprefix0 : subseq_state_prefix i l = 0).
  { rewrite <- H0. symmetry. exact H7. }
  rewrite Hprefix0.
  unfold subseq_step.
  rewrite Z.eqb_refl.
  rewrite H.
  reflexivity.
Qed.
