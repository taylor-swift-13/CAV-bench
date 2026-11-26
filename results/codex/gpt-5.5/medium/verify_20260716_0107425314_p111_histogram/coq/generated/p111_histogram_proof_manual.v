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
From SimpleC.EE.CAV.verify_20260716_0107425314_p111_histogram Require Import p111_histogram_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p111_histogram.
Local Open Scope sac.

Lemma proof_of_histogram_safety_wit_15 : histogram_safety_wit_15.
Proof.
  left.
  unfold histogram_safety_wit_15_split_goal_1.
  intros.
  pre_process.
  destruct PreH17 as [_ [_ Hcount_bound]].
  pose proof (Hcount_bound (Znth i (c_string input) 0)) as Hbound.
  assert (0 <= Znth i (c_string input) 0 < 256) by lia.
  specialize (Hbound H).
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_histogram_entail_wit_1 : histogram_entail_wit_1.
Proof.
  right.
  intros.
  pre_process.
Qed.

Lemma proof_of_histogram_entail_wit_2 : histogram_entail_wit_2.
Proof.
  right; intros; aggressive_pre_process.
  - pose proof PreH13 as Hlen.
    pose proof PreH14 as Hzero.
    dump_pre_spatial.
    split.
    + destruct (Z.eq_dec i 0) as [Hi | Hi].
      * subst.
        destruct count_prefix_2 as [| a tl].
        -- simpl. reflexivity.
        -- rewrite Zlength_cons in Hlen.
           rewrite Zlength_correct in Hi. simpl in Hi. lia.
      * destruct count_prefix_2 as [| a tl].
        -- rewrite Zlength_nil in Hlen. lia.
        -- assert (Hrange0 : 0 <= 0 < i) by lia.
           specialize (Hzero 0 Hrange0).
           simpl in Hzero. simpl. exact Hzero.
    + replace (i + 1 - 1) with i by lia.
      change (Znth i (count_prefix_2 ++ 0 :: nil) 0 = 0).
      rewrite app_Znth2 by (rewrite Hlen; lia).
      replace (i - Zlength count_prefix_2) with 0 by lia.
      simpl. reflexivity.
  - dump_pre_spatial.
    rewrite Zlength_app, Zlength_cons, Zlength_nil.
    lia.
Qed.

Lemma proof_of_histogram_entail_wit_3 : histogram_entail_wit_3.
Proof. Admitted.

Lemma proof_of_histogram_entail_wit_4 : histogram_entail_wit_4.
Proof. Admitted.

Lemma proof_of_histogram_entail_wit_5_1 : histogram_entail_wit_5_1.
Proof. Admitted.

Lemma proof_of_histogram_entail_wit_5_2 : histogram_entail_wit_5_2.
Proof. Admitted.

Lemma proof_of_histogram_entail_wit_5_3 : histogram_entail_wit_5_3.
Proof. Admitted.

Lemma proof_of_histogram_entail_wit_5_4 : histogram_entail_wit_5_4.
Proof. Admitted.

Lemma proof_of_histogram_entail_wit_5_5 : histogram_entail_wit_5_5.
Proof. Admitted.

Lemma proof_of_histogram_entail_wit_6 : histogram_entail_wit_6.
Proof. Admitted.

Lemma proof_of_histogram_entail_wit_7 : histogram_entail_wit_7.
Proof. Admitted.

Lemma proof_of_histogram_entail_wit_8_1 : histogram_entail_wit_8_1.
Proof. Admitted.

Lemma proof_of_histogram_entail_wit_8_2 : histogram_entail_wit_8_2.
Proof. Admitted.

Lemma proof_of_histogram_entail_wit_8_3 : histogram_entail_wit_8_3.
Proof. Admitted.

Lemma proof_of_histogram_entail_wit_9 : histogram_entail_wit_9.
Proof. Admitted.
