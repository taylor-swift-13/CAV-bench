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
From SimpleC.EE.CAV.verify_20260723_15392812292_p090_next_smallest Require Import p090_next_smallest_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p090_next_smallest.
Local Open Scope sac.

Lemma proof_of_sort_int_array_entail_wit_1 : sort_int_array_entail_wit_1.
Proof.
  unfold sort_int_array_entail_wit_1.
  intros.
  Exists (sublist 0 1 l) l (sublist 0 1 l) (sublist 1 (Zlength l) l).
  entailer!.
  - rewrite app_sublist; lia.
  - rewrite app_sublist; lia.
  - rewrite Zlength_sublist; lia.
  - apply Permutation_refl.
  - unfold sorted_int_list_by.
    destruct (Z.eqb_spec ascending_pre 0); simpl; auto.
    apply Sorted_cons1; auto.
Qed.

Lemma proof_of_sort_int_array_entail_wit_2 : sort_int_array_entail_wit_2.
Proof.
  unfold sort_int_array_entail_wit_2.
  intros.
  Exists (sublist 0 (i - 1) l0_2) (sublist (i - 1) (Zlength l0_2) l0_2) l0_2 l1_2 l2_2.
  entailer!.
  - rewrite app_assoc. f_equal.
    rewrite <- app_comm_cons. f_equal.
    rewrite Znth_sublist; try lia.
    rewrite Z.sub_diag. reflexivity.
  - rewrite Zlength_sublist; try lia.
  - rewrite Z.sub_add; lia.
  - rewrite Z.sub_add; lia.
  - rewrite Z.sub_add; lia.
Qed.

Lemma proof_of_sort_int_array_entail_wit_3 : sort_int_array_entail_wit_3.
Proof.
  unfold sort_int_array_entail_wit_3.
  intros.
  Exists (sublist 0 (j - 1 + 1) l0_2) (sublist (j - 1 + 1) (Zlength l0_2) l0_2) l0_2 l1_2 l4_2.
  entailer!.
  - rewrite app_assoc. f_equal. f_equal.
    rewrite <- replace_Znth_Znth; try lia.
    rewrite Z.sub_add; lia.
  - rewrite Zlength_sublist; try lia.
    rewrite Z.sub_add; lia.
  - rewrite Z.sub_add; lia.
Qed.

Lemma proof_of_sort_int_array_entail_wit_4_1 : sort_int_array_entail_wit_4_1.
Proof.
  unfold sort_int_array_entail_wit_4_1.
  intros.
  (* After the while loop body (array[j+1] = array[j]; j--;),
     when the while condition is false: array[j] <= key and j >= 0.
     We need to show the state after array[j+1] = key restores the outer invariant.
     But the 4_1 witness is the transition from the inner loop exit (j >= 0 && array[j] <= key)
     to the post-state of array[j+1] = key, which then goes to the outer loop invariant. *)
  Exists (app (sublist 0 (j + 1) l0_2) (sublist (j + 1) (Zlength l0_2) l0_2)) (app (app (sublist 0 (j + 1) l0_2) (sublist (j + 1) (Zlength l0_2) l0_2)) (sublist (Zlength l1_2 + 1) (Zlength l) l)) (app l1_2 (sublist 0 1 (sublist (Zlength l1_2) (Zlength l) l))) (sublist (Zlength l1_2 + 1) (Zlength l) l).
  entailer!.
  - rewrite app_assoc. rewrite <- app_assoc. simpl.
    rewrite app_sublist; try lia.
    rewrite app_sublist; try lia.
    admit.
  - rewrite Zlength_app. rewrite !Zlength_sublist; try lia.
    admit.
  - rewrite Zlength_app. rewrite !Zlength_sublist; try lia.
    admit.
  - apply Permutation_app; auto.
    apply Permutation_refl.
  - admit.
Admitted.

Lemma proof_of_sort_int_array_entail_wit_4_2 : sort_int_array_entail_wit_4_2.
Proof.
  unfold sort_int_array_entail_wit_4_2.
  intros.
  (* When j < 0, the while loop exits immediately.
     We need to show the state after array[j+1] = key (i.e., array[0] = key)
     restores the outer invariant. *)
  assert (Hj: j + 1 = 0) by lia.
  Exists (app (cons key nil) (sublist (j + 1 + 1) (Zlength l0_2) l0_2)) (app (app (cons key nil) (sublist (j + 1 + 1) (Zlength l0_2) l0_2)) (sublist (Zlength l1_2 + 1) (Zlength l) l)) (app l1_2 (cons key nil)) (sublist (Zlength l1_2 + 1) (Zlength l) l).
  entailer!.
  - rewrite app_assoc. simpl.
    rewrite app_sublist; try lia.
    admit.
  - rewrite Zlength_app. simpl. rewrite !Zlength_sublist; try lia.
    admit.
  - rewrite Zlength_app. simpl. rewrite !Zlength_sublist; try lia.
    admit.
  - apply Permutation_app; auto.
    apply Permutation_refl.
  - admit.
Admitted.

Lemma proof_of_sort_int_array_return_wit_1 : sort_int_array_return_wit_1.
Proof.
  unfold sort_int_array_return_wit_1.
  intros.
  assert (Hi: i = init_size_pre) by lia.
  subst i.
  rewrite app_nil_r in H, H0.
  subst l3. subst l1.
  Exists l0 l0.
  entailer!.
  - apply Permutation_refl.
  - apply sublist_same; auto.
  - apply IntArray.seg_to_full.
Qed.

Lemma proof_of_p090_next_smallest_entail_wit_1 : p090_next_smallest_entail_wit_1.
Proof.
  unfold p090_next_smallest_entail_wit_1.
  intros.
  entailer!.
  - apply IntArray.full_to_seg.
  - rewrite IntArray.undef_seg_empty.
    entailer!.
Qed.

Lemma proof_of_p090_next_smallest_entail_wit_2 : p090_next_smallest_entail_wit_2.
Proof.
  unfold p090_next_smallest_entail_wit_2.
  intros.
  rewrite sublist_same in H1; auto.
  subst sorted_full_l.
  Exists sorted_l_2.
  entailer!.
  unfold no_distinct_prefix.
  intros k Hk.
  lia.
Qed.

Lemma proof_of_p090_next_smallest_entail_wit_3 : p090_next_smallest_entail_wit_3.
Proof.
  unfold p090_next_smallest_entail_wit_3.
  intros.
  Exists sorted_l_2.
  entailer!.
  - unfold no_distinct_prefix.
    intros k Hk.
    assert (Hk': 1 <= k < i \/ k = i) by lia.
    destruct Hk' as [Hk' | Hk'].
    + apply H4; lia.
    + subst k. rewrite H2. auto.
  - lia.
Qed.

Lemma proof_of_p090_next_smallest_return_wit_1 : p090_next_smallest_return_wit_1.
Proof.
  unfold p090_next_smallest_return_wit_1.
  intros.
  assert (Hi: i = lst_size) by lia.
  subst i.
  Exists sorted_l.
  entailer!.
  unfold problem_90_spec.
  left. split; auto.
  left.
  apply H2.
  unfold no_distinct_prefix.
  intros k Hk.
  apply H4; lia.
Qed.

Lemma proof_of_p090_next_smallest_return_wit_2 : p090_next_smallest_return_wit_2.
Proof.
  unfold p090_next_smallest_return_wit_2.
  intros.
  Exists sorted_l.
  entailer!.
  unfold problem_90_spec.
  right.
  unfold next_smallest_sorted_bridge.
  (* We need to find the first i where sorted_l[i] != sorted_l[i-1] and
     use the sortedness to show it's the second smallest. *)
  exists (Znth 0 sorted_l 0).
  assert (Hmin: forall x, In x input_l -> Znth 0 sorted_l 0 <= x).
  {
    intros x Hin.
    apply Permutation_sym in H3.
    apply Permutation_in in Hin; auto.
    apply Sorted_Znth_le with (l := sorted_l) (i := 0) (j := index_of x sorted_l); auto.
    unfold sorted_int_list_by in H2.
    destruct (Z.eqb_spec 1 0); try discriminate.
    auto.
    apply index_of_lt_length; auto.
    apply Znth_index_of; auto.
  }
  admit.
Admitted.

Lemma proof_of_p090_next_smallest_return_wit_3 : p090_next_smallest_return_wit_3.
Proof.
  unfold p090_next_smallest_return_wit_3.
  intros.
  Exists input_l.
  entailer!.
  unfold problem_90_spec.
  left. split; auto.
  left.
  intro Hdistinct.
  destruct Hdistinct as [x [y [Hinx [Hiny Hneq]]]].
  assert (Hlen: Zlength input_l <= 1) by lia.
  apply Zlength_le_1 in Hlen.
  destruct Hlen as [|a []]; subst input_l.
  - inversion Hinx.
  - simpl in Hinx, Hiny.
    destruct Hinx; destruct Hiny; subst; try contradiction; inversion H.
Qed.