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
From SimpleC.EE.CAV.verify_20260622_03212232730_p116_sort_array Require Import p116_sort_array_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p116_sort_array.
Local Open Scope sac.

Lemma replace_Znth_sublist {A : Type} (d x : A) (xs : list A) (n : Z) :
  0 <= n < Zlength xs ->
  replace_Znth n x xs = sublist 0 n xs ++ x :: sublist (n + 1) (Zlength xs) xs.
Proof.
  intros Hn.
  apply (proj2 (list_eq_ext _ _ d)).
  split.
  - rewrite Zlength_replace_Znth.
    rewrite Zlength_app, Zlength_cons.
    rewrite Zlength_sublist0 by lia.
    rewrite Zlength_sublist by lia.
    lia.
  - intros i Hi.
    rewrite Zlength_replace_Znth in Hi.
    destruct (Z_lt_ge_dec i n) as [Hin | Hin].
    + rewrite Znth_replace_Znth_Diff by lia.
      rewrite app_Znth1 by (rewrite Zlength_sublist0 by lia; lia).
      rewrite Znth_sublist0 by lia. reflexivity.
    + destruct (Z.eq_dec i n) as [Heq | Hneq].
      * subst i.
        rewrite Znth_replace_Znth_Same by lia.
        rewrite app_Znth2 by (rewrite Zlength_sublist0 by lia; lia).
        rewrite Zlength_sublist0 by lia.
        replace (n - n) with 0 by lia.
        rewrite Znth0_cons. reflexivity.
      * assert (n < i) by lia.
        rewrite Znth_replace_Znth_Diff by lia.
        rewrite app_Znth2 by (rewrite Zlength_sublist0 by lia; lia).
        rewrite Zlength_sublist0 by lia.
        rewrite Znth_cons by lia.
        replace (i - n - 1) with (i - (n + 1)) by lia.
        rewrite Znth_sublist by lia.
        replace (i - (n + 1) + (n + 1)) with i by lia.
        reflexivity.
Qed.

Lemma sort_copy_prefix_nil (input : list Z) :
  sort_copy_prefix_116 0 input nil.
Proof.
  unfold sort_copy_prefix_116. split.
  - split; [lia | apply Zlength_nonneg].
  - split; [rewrite Zlength_nil; reflexivity | rewrite Zsublist_nil by lia; reflexivity].
Qed.

Lemma sort_copy_prefix_step (i : Z) (input output : list Z) (cur : list Z) :
  sort_copy_prefix_116 i input output ->
  (0 <= i < Zlength input)%Z ->
  Zlength cur = Zlength input ->
  sublist 0 i cur = output ->
  sort_copy_prefix_116 (i + 1) input (sublist 0 (i + 1) (replace_Znth i (Znth i input 0) cur)).
Proof.
  unfold sort_copy_prefix_116. intros [Hi [Hlen Hout]] Hi_range Hcurlen Hprefix.
  repeat split.
  - lia.
  - lia.
  - rewrite Zlength_sublist by (rewrite Zlength_replace_Znth; lia). lia.
  - apply (proj2 (list_eq_ext _ _ 0)). split.
    + rewrite Zlength_sublist by (rewrite Zlength_replace_Znth; lia).
      rewrite Zlength_sublist by lia. reflexivity.
    + intros k Hk.
      rewrite Zlength_sublist in Hk by (rewrite Zlength_replace_Znth; lia).
      rewrite (Znth_sublist 0 0 k (i + 1) (replace_Znth i (Znth i input 0) cur)) by lia.
      rewrite (Znth_sublist 0 0 k (i + 1) input) by lia.
      replace (k + 0) with k by lia.
      destruct (Z.eq_dec k i) as [Hki | Hki].
      * rewrite Hki. rewrite Znth_replace_Znth_Same by (rewrite Hcurlen; lia). reflexivity.
      * assert (Hki' : k < i) by lia.
        rewrite Znth_replace_Znth_Diff
          by (try (rewrite Hcurlen; lia); exact (not_eq_sym Hki)).
        rewrite <- (Znth_sublist0 0 k i cur) by lia.
        rewrite <- (Znth_sublist0 0 k i input) by lia.
        rewrite Hprefix, Hout. reflexivity.
Qed.

Lemma sort_score_prefix_nil (input : list Z) :
  sort_score_prefix_116 0 input nil.
Proof.
  unfold sort_score_prefix_116. split.
  - split; [lia | apply Zlength_nonneg].
  - split; [rewrite Zlength_nil; reflexivity | rewrite Zsublist_nil by lia; reflexivity].
Qed.

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof. pre_process. Qed. 

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof. pre_process. Qed. 

Lemma proof_of_p116_sort_array_safety_wit_14 : p116_sort_array_safety_wit_14.
Proof.
  pre_process.
  unfold bit_count_state_116 in *.
  destruct H7 as [Hx [Hn [Hb [fuel [Hfuel Hbc]]]]].
  entailer!.
  all: assert (Hrem: 0 <= Z.rem n 2 < 2) by (apply Z.rem_bound_pos_pos; lia); lia.
Qed. 

Lemma proof_of_p116_sort_array_entail_wit_1 : p116_sort_array_entail_wit_1.
Proof.
  pre_process.
  exists nil, l.
  entailer!.
  - apply sort_copy_prefix_nil.
  - rewrite Zsublist_nil; auto; lia.
Qed. 

Lemma proof_of_p116_sort_array_entail_wit_2 : p116_sort_array_entail_wit_2.
Proof.
  pre_process.
  exists (sublist 0 (i + 1) (replace_Znth i (Znth i input_l 0) cur_l_2)),
         (replace_Znth i (Znth i input_l 0) cur_l_2).
  entailer!.
  - apply sort_copy_prefix_step; auto; lia.
  - rewrite Zlength_replace_Znth; lia.
Qed. 

Lemma proof_of_p116_sort_array_entail_wit_3 : p116_sort_array_entail_wit_3.
Proof.
  pre_process.
  exists cur_l.
  entailer!.
  - assert (Hi: i = arr_size_pre) by lia.
    rewrite Hi in H3. rewrite H3 in H4.
    unfold sort_copy_prefix_116 in H4. destruct H4 as [_ [_ Hcopy]].
    rewrite sublist_self in Hcopy; try lia. rewrite <- Hcopy.
    rewrite sublist_self; try lia. reflexivity.
  - assert (Hi: i = arr_size_pre) by lia.
    rewrite Hi in H3. rewrite H3.
    rewrite sublist_self; try lia. reflexivity.
Qed. 

Lemma proof_of_p116_sort_array_entail_wit_4 : p116_sort_array_entail_wit_4.
Proof.
  pre_process.
  exists nil, l, input_l.
  entailer!.
  - apply sort_score_prefix_nil.
  - rewrite Zsublist_nil; auto; lia.
Qed. 
