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
From SimpleC.EE.CAV.proof_20260624_1146229869_p067_fruit_distribution Require Import p067_fruit_distribution_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p067_fruit_distribution.
Local Open Scope sac.

Lemma proof_of_p067_fruit_distribution_safety_wit_12 : p067_fruit_distribution_safety_wit_12.
Proof.
  pre_process.
  entailer!.
  assert (Hcur_safe : 0 <= cur <= 214748363).
  {
    destruct H7 as [_ Hsafe_digit].
    pose proof (Hsafe_digit i) as Hdigit_i.
    assert (Hi_range : 0 <= i < Zlength l) by (rewrite H4; lia).
    specialize (Hdigit_i Hi_range).
    assert (Hznth : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
    { rewrite app_Znth1 by (rewrite H4; lia). reflexivity. }
    assert (His_digit : is_digit (Znth i l 0)).
    { unfold is_digit. rewrite <- Hznth. lia. }
    destruct (Hdigit_i His_digit) as [Hneg | Hbound]; try lia.
    rewrite H14. exact Hbound.
  }
  lia.
Qed.

Lemma proof_of_p067_fruit_distribution_safety_wit_14 : p067_fruit_distribution_safety_wit_14.
Proof.
  pre_process.
  entailer!.
  assert (0 <= cur <= 214748363).
  {
    destruct H7 as [_ Hsafe_digit].
    pose proof (Hsafe_digit i) as Hdigit_i.
    assert (Hi_range : 0 <= i < Zlength l) by (rewrite H4; lia).
    specialize (Hdigit_i Hi_range).
    assert (Hznth : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
    { rewrite app_Znth1 by (rewrite H4; lia). reflexivity. }
    assert (His_digit : is_digit (Znth i l 0)).
    { unfold is_digit. rewrite <- Hznth. lia. }
    destruct (Hdigit_i His_digit) as [Hneg | Hbound]; try lia.
    rewrite H14. exact Hbound.
  }
  lia.
Qed.

Lemma proof_of_p067_fruit_distribution_safety_wit_74 : p067_fruit_distribution_safety_wit_74.
Proof. Admitted.

Lemma proof_of_p067_fruit_distribution_safety_wit_75 : p067_fruit_distribution_safety_wit_75.
Proof. Admitted.

Lemma proof_of_p067_fruit_distribution_safety_wit_76 : p067_fruit_distribution_safety_wit_76.
Proof. Admitted.

Lemma proof_of_p067_fruit_distribution_safety_wit_77 : p067_fruit_distribution_safety_wit_77.
Proof. Admitted.

Lemma proof_of_p067_fruit_distribution_entail_wit_1 : p067_fruit_distribution_entail_wit_1.
Proof. Admitted.

Lemma proof_of_p067_fruit_distribution_entail_wit_2_1 : p067_fruit_distribution_entail_wit_2_1.
Proof. Admitted. 

Lemma proof_of_p067_fruit_distribution_entail_wit_2_2 : p067_fruit_distribution_entail_wit_2_2.
Proof. Admitted. 

Lemma proof_of_p067_fruit_distribution_entail_wit_2_3 : p067_fruit_distribution_entail_wit_2_3.
Proof. Admitted. 

Lemma proof_of_p067_fruit_distribution_entail_wit_2_4 : p067_fruit_distribution_entail_wit_2_4.
Proof. Admitted. 

Lemma proof_of_p067_fruit_distribution_entail_wit_2_5 : p067_fruit_distribution_entail_wit_2_5.
Proof. Admitted. 

Lemma proof_of_p067_fruit_distribution_entail_wit_2_6 : p067_fruit_distribution_entail_wit_2_6.
Proof. Admitted. 

Lemma proof_of_p067_fruit_distribution_entail_wit_2_7 : p067_fruit_distribution_entail_wit_2_7.
Proof. Admitted. 

Lemma proof_of_p067_fruit_distribution_entail_wit_2_8 : p067_fruit_distribution_entail_wit_2_8.
Proof. Admitted. 

Lemma proof_of_p067_fruit_distribution_entail_wit_2_9 : p067_fruit_distribution_entail_wit_2_9.
Proof. Admitted.

Lemma proof_of_p067_fruit_distribution_entail_wit_2_10 : p067_fruit_distribution_entail_wit_2_10.
Proof. Admitted.

Lemma proof_of_p067_fruit_distribution_return_wit_1 : p067_fruit_distribution_return_wit_1.
Proof. Admitted. 

Lemma proof_of_p067_fruit_distribution_return_wit_2 : p067_fruit_distribution_return_wit_2.
Proof. Admitted. 

Lemma proof_of_p067_fruit_distribution_return_wit_3 : p067_fruit_distribution_return_wit_3.
Proof. Admitted. 

Lemma proof_of_p067_fruit_distribution_return_wit_4 : p067_fruit_distribution_return_wit_4.
Proof. Admitted. 

Lemma proof_of_p067_fruit_distribution_return_wit_5 : p067_fruit_distribution_return_wit_5.
Proof. Admitted. 

Lemma proof_of_p067_fruit_distribution_return_wit_6 : p067_fruit_distribution_return_wit_6.
Proof. Admitted. 

Lemma proof_of_p067_fruit_distribution_return_wit_7 : p067_fruit_distribution_return_wit_7.
Proof. Admitted. 

Lemma proof_of_p067_fruit_distribution_return_wit_8 : p067_fruit_distribution_return_wit_8.
Proof. Admitted. 
