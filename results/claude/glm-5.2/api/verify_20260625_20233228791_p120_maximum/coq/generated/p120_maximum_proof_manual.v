Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
Require Import Coq.Sorting.Sorted.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260625_20233228791_p120_maximum Require Import p120_maximum_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p120_maximum.
Local Open Scope sac.

Lemma sorted_firstn : forall (n : nat) (l : list Z),
  Sorted Z.le l -> Sorted Z.le (firstn n l).
Proof.
  induction n; intros l Hl.
  - simpl. constructor.
  - destruct l.
    + rewrite firstn_nil. constructor.
    + simpl. inversion Hl; subst.
      destruct l.
      * rewrite firstn_nil. constructor; [apply Sorted_nil | constructor].
      * simpl. constructor.
        -- eapply IHn; eassumption.
        -- inversion H2; subst.
           destruct n.
           ++ simpl. constructor.
           ++ simpl. constructor; assumption.
Qed.

Lemma sorted_skipn : forall (l : list Z),
  Sorted Z.le l -> forall n, Sorted Z.le (skipn n l).
Proof.
  intros l Hl. induction Hl; intros n.
  - rewrite skipn_nil. apply Sorted_nil.
  - destruct n.
    + simpl. constructor; assumption.
    + simpl. apply IHHl.
Qed.

Lemma sorted_sublist : forall (l : list Z) (a b : Z),
  Sorted Z.le l -> 0 <= a -> a <= b -> b <= Zlength l ->
  Sorted Z.le (sublist a b l).
Proof.
  intros l a b Hsorted Ha Hab Hb.
  unfold sublist. apply sorted_skipn. apply sorted_firstn. exact Hsorted.
Qed.

Lemma in_to_Znth : forall (l : list Z) (x : Z),
  In x l -> exists i, 0 <= i < Zlength l /\ Znth i l 0 = x.
Proof.
  intros l x. induction l as [|a l' IH]; simpl.
  - inversion 1.
  - intros [Hxa | Hx'].
    + subst x. exists 0. split.
      * rewrite Zlength_cons. pose proof (Zlength_nonneg l'). lia.
      * simpl. reflexivity.
    + destruct (IH Hx') as [i [Hi1 Hi2]].
      exists (i + 1). split.
      * rewrite Zlength_cons. pose proof (Zlength_nonneg l'). lia.
      * rewrite (Znth_cons 0 (i + 1) a l') by lia. replace ((i + 1) - 1) with i by lia. rewrite Hi2. reflexivity.
Qed.

Lemma sorted_Znth_le : forall (l : list Z) (d : Z),
  Sorted Z.le l -> forall i j,
    0 <= i -> i <= j -> j < Zlength l -> Znth i l d <= Znth j l d.
Proof.
  intros l d Hl. induction Hl as [| a l' Hsorted IH Hhdrel]; intros i j Hi Hij Hj.
  - cbn in Hj. lia.
  - destruct (Z.eq_dec i 0) as [Hzi | Hzi].
    + subst i. destruct (Z.eq_dec j 0) as [Hzj | Hzj].
      * subst j. rewrite (Znth0_cons d a l'). lia.
      * rewrite (Znth0_cons d a l').
        rewrite (Znth_cons d j a l') by lia.
        assert (Hj1 : 0 <= j - 1) by lia.
        assert (Hj2 : j - 1 < Zlength l').
        { rewrite Zlength_cons in Hj. lia. }
        destruct l' as [|b l''].
        -- cbn in Hj. lia.
        -- assert (Hab : a <= b) by (apply HdRel_inv with (l := l''); exact Hhdrel).
           assert (Hle : Znth 0 (b :: l'') d <= Znth (j - 1) (b :: l'') d).
           { apply IH; [lia | lia | lia]. }
           rewrite (Znth0_cons d b l'') in Hle.
           lia.
    + assert (Hj1 : 0 <= i - 1) by lia.
      assert (Hj2 : i - 1 <= j - 1) by lia.
      assert (Hj3 : j - 1 < Zlength l').
      { rewrite Zlength_cons in Hj. lia. }
      specialize (IH (i - 1) (j - 1) Hj1 Hj2 Hj3).
      destruct (Z.eq_dec j 0) as [Hzj | Hzj].
      * exfalso. lia.
      * rewrite (Znth_cons d i a l') by lia.
        rewrite (Znth_cons d j a l') by lia.
        exact IH.
Qed.

Lemma proof_of_p120_maximum_entail_wit_1 : p120_maximum_entail_wit_1.
Proof.
  pre_process. Exists retval_2. split_pure_spatial.
  - cancel (IntArray.undef_full retval_2 0).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval_2).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
    cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity.
Qed.

Lemma proof_of_p120_maximum_entail_wit_2 : p120_maximum_entail_wit_2.
Proof.
  pre_process. Exists (sublist 0 0 input_l).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 arr_size_pre).
  change (sublist 0 0 input_l) with (@nil Z).
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - cancel (IntArray.undef_seg retval_2 0 arr_size_pre).
    cancel (IntArray.full arr_pre arr_size_pre input_l).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> 0).
    cancel ((&((retval) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
  - split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity.
Qed.

Lemma proof_of_p120_maximum_entail_wit_3 : p120_maximum_entail_wit_3.
Proof.
  pre_process. Exists (sublist 0 (i + 1) input_l).
  replace (sublist 0 (i + 1) input_l) with (sublist 0 i input_l ++ (Znth i input_l 0 :: nil)).
  2: { rewrite (sublist_split 0 (i + 1) i input_l) by lia.
       rewrite (sublist_single 0 i input_l) by lia. reflexivity. }
  subst l_tmp_2.
  split_pure_spatial.
  - cancel (IntArray.seg tmp 0 (i + 1) (sublist 0 i input_l ++ (Znth i input_l 0 :: nil))).
    cancel (IntArray.undef_seg tmp (i + 1) arr_size_pre).
    cancel (IntArray.full arr_pre arr_size_pre input_l).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> 0).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
  - split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity.
Qed.

Lemma proof_of_p120_maximum_entail_wit_4 : p120_maximum_entail_wit_4.
Proof.
  pre_process.
  assert (Hi : i = arr_size_pre) by lia. subst i.
  subst l_tmp.
  assert (Hsub : sublist 0 arr_size_pre input_l = input_l).
  { apply sublist_self. lia. }
  rewrite Hsub. split_pure_spatial.
  - cancel (IntArray.seg tmp 0 arr_size_pre input_l).
    cancel (IntArray.undef_seg tmp arr_size_pre arr_size_pre).
    cancel (IntArray.full arr_pre arr_size_pre input_l).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> 0).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
  - split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity.
Qed.

Lemma proof_of_p120_maximum_entail_wit_5 : p120_maximum_entail_wit_5.
Proof.
  pre_process. Exists sorted_l_2.
  assert (Hsorted_full : sorted_full_l = sorted_l_2).
  { assert (Hsub : sublist 0 arr_size_pre sorted_full_l = sorted_full_l) by (apply sublist_self; assumption).
    rewrite <- Hsub. assumption. }
  rewrite Hsorted_full. split_pure_spatial.
  - cancel (IntArray.full tmp arr_size_pre sorted_l_2).
    cancel (IntArray.full arr_pre arr_size_pre input_l).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> 0).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
  - split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity.
Qed.

Lemma proof_of_p120_maximum_entail_wit_7 : p120_maximum_entail_wit_7.
Proof.
  pre_process.
  Exists (sublist (arr_size_pre - k_pre) (arr_size_pre - k_pre + 0) sorted_l_2).
  Exists sorted_l_2.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg data k_pre).
  rewrite Zsublist_nil by lia.
  rewrite (IntArray.seg_empty data 0 0).
  split_pure_spatial.
  - cancel (IntArray.undef_seg data 0 k_pre).
    cancel (IntArray.full tmp arr_size_pre sorted_l_2).
    cancel (IntArray.full arr_pre arr_size_pre input_l).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
  - split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity.
Qed.

Lemma proof_of_p120_maximum_entail_wit_8 : p120_maximum_entail_wit_8.
Proof.
  pre_process.
  Exists (sublist (arr_size_pre - k_pre) (arr_size_pre - k_pre + (i + 1)) sorted_l_2).
  Exists sorted_l_2.
  replace (sublist (arr_size_pre - k_pre) (arr_size_pre - k_pre + (i + 1)) sorted_l_2)
    with (sublist (arr_size_pre - k_pre) (arr_size_pre - k_pre + i) sorted_l_2
          ++ (Znth (arr_size_pre - k_pre + i) sorted_l_2 0 :: nil)).
  2: { rewrite (sublist_split (arr_size_pre - k_pre) (arr_size_pre - k_pre + (i + 1))
                (arr_size_pre - k_pre + i) sorted_l_2) by lia.
       rewrite (sublist_single (arr_size_pre - k_pre + i) sorted_l_2) by lia. reflexivity. }
  subst l_data_2.
  split_pure_spatial.
  - cancel (IntArray.seg data 0 (i + 1)
        (sublist (arr_size_pre - k_pre) (arr_size_pre - k_pre + i) sorted_l_2
         ++ (Znth (arr_size_pre - k_pre + i) sorted_l_2 0 :: nil))).
    cancel (IntArray.undef_seg data (i + 1) k_pre).
    cancel (IntArray.full tmp arr_size_pre sorted_l_2).
    cancel (IntArray.full arr_pre arr_size_pre input_l).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
  - split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity.
Qed.

Lemma proof_of_p120_maximum_entail_wit_9 : p120_maximum_entail_wit_9.
Proof.
  pre_process. Exists sorted_l_2.
  assert (Hi : i = k_pre) by lia. subst i.
  replace (arr_size_pre - k_pre + k_pre) with arr_size_pre by lia.
  subst l_data.
  split_pure_spatial.
  - cancel (IntArray.seg data 0 k_pre (sublist (arr_size_pre - k_pre) arr_size_pre sorted_l_2)).
    rewrite IntArray.undef_seg_empty.
    sep_apply (IntArray.seg_to_full data 0 k_pre (sublist (arr_size_pre - k_pre) arr_size_pre sorted_l_2)).
    replace (data + 0 * sizeof ( INT )) with data by lia.
    replace (k_pre - 0) with k_pre by lia.
    cancel (IntArray.full data k_pre (sublist (arr_size_pre - k_pre) arr_size_pre sorted_l_2)).
    cancel (IntArray.full tmp arr_size_pre sorted_l_2).
    cancel (IntArray.full arr_pre arr_size_pre input_l).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
  - split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity.
Qed.

Lemma proof_of_p120_maximum_return_wit_1 : p120_maximum_return_wit_1.
Proof.
  pre_process.
  Exists (sublist (arr_size_pre - k_pre) arr_size_pre sorted_l).
  Exists data_2. split_pure_spatial.
  - cancel (IntArray.full data_2 k_pre (sublist (arr_size_pre - k_pre) arr_size_pre sorted_l)).
    cancel (IntArray.full arr_pre arr_size_pre input_l).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data_2).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> k_pre).
  - split_pures.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial. rewrite (Zlength_sublist (arr_size_pre - k_pre) arr_size_pre sorted_l) by lia. lia.
    + dump_pre_spatial.
      unfold problem_120_spec.
      assert (Hsorted : Sorted Z.le sorted_l).
      { unfold sorted_int_list_by in H. simpl in H. lia. }
      split.
      * rewrite (Zlength_sublist (arr_size_pre - k_pre) arr_size_pre sorted_l) by lia. lia.
      split.
      * apply sorted_sublist; try assumption; try lia; try reflexivity.
      * exists (sublist 0 (arr_size_pre - k_pre) sorted_l).
        split.
        -- assert (Hsplit : sublist 0 arr_size_pre sorted_l
                     = sublist 0 (arr_size_pre - k_pre) sorted_l
                       ++ sublist (arr_size_pre - k_pre) arr_size_pre sorted_l)
             by (apply sublist_split; lia).
           assert (Hself : sublist 0 arr_size_pre sorted_l = sorted_l)
             by (apply sublist_self; assumption).
           rewrite Hsplit in Hself. rewrite <- Hself.
           eapply Permutation_trans.
           ++ apply Permutation_app_comm.
           ++ apply Permutation_refl.
           ++ assumption.
        -- intros x y Hx Hy.
           apply (in_to_Znth _ _ Hx) as [ix [Hix Hxval]].
           apply (in_to_Znth _ _ Hy) as [iy [Hiy Hyval]].
           rewrite (Znth_sublist_lt (arr_size_pre - k_pre) arr_size_pre sorted_l ix 0) in Hxval; try lia.
           rewrite (Znth_sublist_lt 0 (arr_size_pre - k_pre) sorted_l iy 0) in Hyval; try lia.
           apply sorted_Znth_le with (d := 0) in Hsorted.
           specialize (Hsorted iy (arr_size_pre - k_pre + ix)).
           rewrite <- Hxval. rewrite <- Hyval. lia.
Qed.

Lemma proof_of_p120_maximum_return_wit_2 : p120_maximum_return_wit_2.
Proof.
  pre_process.
  Exists (@nil Z). Exists data_ptr.
  rewrite IntArray.undef_full_empty.
  rewrite (IntArray.full_empty data_ptr 0).
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data")) # Ptr |-> data_ptr).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size")) # Int |-> 0).
  - split_pures.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial; assumption.
    + dump_pre_spatial. simpl. lia.
    + dump_pre_spatial.
      unfold problem_120_spec.
      split. { simpl. lia. }
      split. { apply Sorted_nil. }
      exists input_l. split.
      - simpl. apply Permutation_refl.
      - intros x y Hx _. inversion Hx.
Qed.
