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
From SimpleC.EE.CAV.verify_20260614_1414084024_p139_special_factorial Require Import p139_special_factorial_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p139_special_factorial.
Local Open Scope sac.

Lemma proof_of_p139_special_factorial_safety_wit_1 : p139_special_factorial_safety_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p139_special_factorial_safety_wit_2 : p139_special_factorial_safety_wit_2.
Proof.
  pre_process.
Qed.

Lemma proof_of_p139_special_factorial_safety_wit_3 : p139_special_factorial_safety_wit_3.
Proof.
  pre_process.
Qed.

Lemma proof_of_p139_special_factorial_safety_wit_4 : p139_special_factorial_safety_wit_4.
Proof.
  pre_process.
  entailer!.
  - destruct (Z_le_gt_dec i 1) as [Hi1 | Hi1].
  -   { assert (i = 1) by lia. subst i. rewrite H2. simpl. lia. }
  - {
  -   destruct (Z_le_gt_dec i 2) as [Hi2 | Hi2].
  -   { assert (i = 2) by lia. subst i. rewrite H2. simpl. lia. }
  -   {
  -     destruct (Z_le_gt_dec i 3) as [Hi3 | Hi3].
  -     { assert (i = 3) by lia. subst i. rewrite H2. simpl. lia. }
  -     {
  -       destruct (Z_le_gt_dec i 4) as [Hi4 | Hi4].
  -       { assert (i = 4) by lia. subst i. rewrite H2. simpl. lia. }
  -       {
  -         destruct (Z_le_gt_dec i 5) as [Hi5 | Hi5].
  -         { assert (i = 5) by lia. subst i. rewrite H2. simpl. lia. }
  -         {
  -           destruct (Z_le_gt_dec i 6) as [Hi6 | Hi6].
  -           { assert (i = 6) by lia. subst i. rewrite H2. simpl. lia. }
  -           {
  -             destruct (Z_le_gt_dec i 7) as [Hi7 | Hi7].
  -             { assert (i = 7) by lia. subst i. rewrite H2. simpl. lia. }
  -             {
  -               destruct (Z_le_gt_dec i 8) as [Hi8 | Hi8].
  -               { assert (i = 8) by lia. subst i. rewrite H2. simpl. lia. }
  -               {
  -                 assert (i = 9) by lia. subst i. rewrite H2. simpl. lia.
  -               }
  -             }
  -           }
  -         }
  -       }
  -     }
  -   }
  - }
  - destruct (Z_le_gt_dec i 1) as [Hi1 | Hi1].
  -   { assert (i = 1) by lia. subst i. rewrite H2. simpl. lia. }
  - {
  -   destruct (Z_le_gt_dec i 2) as [Hi2 | Hi2].
  -   { assert (i = 2) by lia. subst i. rewrite H2. simpl. lia. }
  -   {
  -     destruct (Z_le_gt_dec i 3) as [Hi3 | Hi3].
  -     { assert (i = 3) by lia. subst i. rewrite H2. simpl. lia. }
  -     {
  -       destruct (Z_le_gt_dec i 4) as [Hi4 | Hi4].
  -       { assert (i = 4) by lia. subst i. rewrite H2. simpl. lia. }
  -       {
  -         destruct (Z_le_gt_dec i 5) as [Hi5 | Hi5].
  -         { assert (i = 5) by lia. subst i. rewrite H2. simpl. lia. }
  -         {
  -           destruct (Z_le_gt_dec i 6) as [Hi6 | Hi6].
  -           { assert (i = 6) by lia. subst i. rewrite H2. simpl. lia. }
  -           {
  -             destruct (Z_le_gt_dec i 7) as [Hi7 | Hi7].
  -             { assert (i = 7) by lia. subst i. rewrite H2. simpl. lia. }
  -             {
  -               destruct (Z_le_gt_dec i 8) as [Hi8 | Hi8].
  -               { assert (i = 8) by lia. subst i. rewrite H2. simpl. lia. }
  -               {
  -                 assert (i = 9) by lia. subst i. rewrite H2. simpl. lia.
  -               }
  -             }
  -           }
  -         }
  -       }
  -     }
  -   }
  - }
Qed.

Lemma proof_of_p139_special_factorial_safety_wit_5 : p139_special_factorial_safety_wit_5.
Proof.
  pre_process.
  entailer!.
  - destruct (Z_le_gt_dec i 1) as [Hi1 | Hi1].
  -   { assert (i = 1) by lia. subst i. rewrite H2, H3. simpl. lia. }
  - {
  -   destruct (Z_le_gt_dec i 2) as [Hi2 | Hi2].
  -   { assert (i = 2) by lia. subst i. rewrite H2, H3. simpl. lia. }
  -   {
  -     destruct (Z_le_gt_dec i 3) as [Hi3 | Hi3].
  -     { assert (i = 3) by lia. subst i. rewrite H2, H3. simpl. lia. }
  -     {
  -       destruct (Z_le_gt_dec i 4) as [Hi4 | Hi4].
  -       { assert (i = 4) by lia. subst i. rewrite H2, H3. simpl. lia. }
  -       {
  -         destruct (Z_le_gt_dec i 5) as [Hi5 | Hi5].
  -         { assert (i = 5) by lia. subst i. rewrite H2, H3. simpl. lia. }
  -         {
  -           destruct (Z_le_gt_dec i 6) as [Hi6 | Hi6].
  -           { assert (i = 6) by lia. subst i. rewrite H2, H3. simpl. lia. }
  -           {
  -             destruct (Z_le_gt_dec i 7) as [Hi7 | Hi7].
  -             { assert (i = 7) by lia. subst i. rewrite H2, H3. simpl. lia. }
  -             {
  -               destruct (Z_le_gt_dec i 8) as [Hi8 | Hi8].
  -               { assert (i = 8) by lia. subst i. rewrite H2, H3. simpl. lia. }
  -               {
  -                 assert (i = 9) by lia. subst i. rewrite H2, H3. simpl. lia.
  -               }
  -             }
  -           }
  -         }
  -       }
  -     }
  -   }
  - }
  - destruct (Z_le_gt_dec i 1) as [Hi1 | Hi1].
  -   { assert (i = 1) by lia. subst i. rewrite H2, H3. simpl. lia. }
  - {
  -   destruct (Z_le_gt_dec i 2) as [Hi2 | Hi2].
  -   { assert (i = 2) by lia. subst i. rewrite H2, H3. simpl. lia. }
  -   {
  -     destruct (Z_le_gt_dec i 3) as [Hi3 | Hi3].
  -     { assert (i = 3) by lia. subst i. rewrite H2, H3. simpl. lia. }
  -     {
  -       destruct (Z_le_gt_dec i 4) as [Hi4 | Hi4].
  -       { assert (i = 4) by lia. subst i. rewrite H2, H3. simpl. lia. }
  -       {
  -         destruct (Z_le_gt_dec i 5) as [Hi5 | Hi5].
  -         { assert (i = 5) by lia. subst i. rewrite H2, H3. simpl. lia. }
  -         {
  -           destruct (Z_le_gt_dec i 6) as [Hi6 | Hi6].
  -           { assert (i = 6) by lia. subst i. rewrite H2, H3. simpl. lia. }
  -           {
  -             destruct (Z_le_gt_dec i 7) as [Hi7 | Hi7].
  -             { assert (i = 7) by lia. subst i. rewrite H2, H3. simpl. lia. }
  -             {
  -               destruct (Z_le_gt_dec i 8) as [Hi8 | Hi8].
  -               { assert (i = 8) by lia. subst i. rewrite H2, H3. simpl. lia. }
  -               {
  -                 assert (i = 9) by lia. subst i. rewrite H2, H3. simpl. lia.
  -               }
  -             }
  -           }
  -         }
  -       }
  -     }
  -   }
  - }
Qed.

Lemma proof_of_p139_special_factorial_safety_wit_6 : p139_special_factorial_safety_wit_6.
Proof.
  pre_process.
  entailer!.
  lia.
Qed.

Lemma proof_of_p139_special_factorial_entail_wit_1 : p139_special_factorial_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p139_special_factorial_entail_wit_2 : p139_special_factorial_entail_wit_2.
Proof.
  pre_process.
  entailer!.
  - destruct (Z_le_gt_dec i 1) as [Hi1 | Hi1].
  -   { assert (i = 1) by lia. subst i. rewrite H2, H3. simpl. lia. }
  - {
  -   destruct (Z_le_gt_dec i 2) as [Hi2 | Hi2].
  -   { assert (i = 2) by lia. subst i. rewrite H2, H3. simpl. lia. }
  -   {
  -     destruct (Z_le_gt_dec i 3) as [Hi3 | Hi3].
  -     { assert (i = 3) by lia. subst i. rewrite H2, H3. simpl. lia. }
  -     {
  -       destruct (Z_le_gt_dec i 4) as [Hi4 | Hi4].
  -       { assert (i = 4) by lia. subst i. rewrite H2, H3. simpl. lia. }
  -       {
  -         destruct (Z_le_gt_dec i 5) as [Hi5 | Hi5].
  -         { assert (i = 5) by lia. subst i. rewrite H2, H3. simpl. lia. }
  -         {
  -           destruct (Z_le_gt_dec i 6) as [Hi6 | Hi6].
  -           { assert (i = 6) by lia. subst i. rewrite H2, H3. simpl. lia. }
  -           {
  -             destruct (Z_le_gt_dec i 7) as [Hi7 | Hi7].
  -             { assert (i = 7) by lia. subst i. rewrite H2, H3. simpl. lia. }
  -             {
  -               destruct (Z_le_gt_dec i 8) as [Hi8 | Hi8].
  -               { assert (i = 8) by lia. subst i. rewrite H2, H3. simpl. lia. }
  -               {
  -                 assert (i = 9) by lia. subst i. rewrite H2, H3. simpl. lia.
  -               }
  -             }
  -           }
  -         }
  -       }
  -     }
  -   }
  - }
  - destruct (Z_le_gt_dec i 1) as [Hi1 | Hi1].
  -   { assert (i = 1) by lia. subst i. rewrite H2, H3. simpl. lia. }
  - {
  -   destruct (Z_le_gt_dec i 2) as [Hi2 | Hi2].
  -   { assert (i = 2) by lia. subst i. rewrite H2, H3. simpl. lia. }
  -   {
  -     destruct (Z_le_gt_dec i 3) as [Hi3 | Hi3].
  -     { assert (i = 3) by lia. subst i. rewrite H2, H3. simpl. lia. }
  -     {
  -       destruct (Z_le_gt_dec i 4) as [Hi4 | Hi4].
  -       { assert (i = 4) by lia. subst i. rewrite H2, H3. simpl. lia. }
  -       {
  -         destruct (Z_le_gt_dec i 5) as [Hi5 | Hi5].
  -         { assert (i = 5) by lia. subst i. rewrite H2, H3. simpl. lia. }
  -         {
  -           destruct (Z_le_gt_dec i 6) as [Hi6 | Hi6].
  -           { assert (i = 6) by lia. subst i. rewrite H2, H3. simpl. lia. }
  -           {
  -             destruct (Z_le_gt_dec i 7) as [Hi7 | Hi7].
  -             { assert (i = 7) by lia. subst i. rewrite H2, H3. simpl. lia. }
  -             {
  -               destruct (Z_le_gt_dec i 8) as [Hi8 | Hi8].
  -               { assert (i = 8) by lia. subst i. rewrite H2, H3. simpl. lia. }
  -               {
  -                 assert (i = 9) by lia. subst i. rewrite H2, H3. simpl. lia.
  -               }
  -             }
  -           }
  -         }
  -       }
  -     }
  -   }
  - }
Qed.

Lemma proof_of_p139_special_factorial_return_wit_1 : p139_special_factorial_return_wit_1.
Proof.
  pre_process.
  assert (i = n_pre + 1) by lia.
  subst i.
  unfold problem_139_spec.
  rewrite H3.
  simpl.
  reflexivity.
Qed.
