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
From SimpleC.EE.CAV.verify_20260627_0154144132_p123_get_odd_collatz Require Import p123_get_odd_collatz_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p123_get_odd_collatz.
Local Open Scope sac.
Import ListNotations.
Require Import Lia.

Definition collatz_next (n : Z) : Z :=
  if Z.even n then n / 2 else 3 * n + 1.

Opaque collatz_next.

Fixpoint collatz_aux2 (n : Z) (fuel : nat) : list Z :=
  match fuel with
  | O => nil
  | S fuel' => n :: collatz_aux2 (collatz_next n) fuel'
  end.

Lemma collatz_aux2_S :
  forall n fuel,
    collatz_aux2 n (S fuel) = n :: collatz_aux2 (collatz_next n) fuel.
Proof. intros. simpl. reflexivity. Qed.

Lemma collatz_aux2_non_nil :
  forall n fuel, (fuel > 0)%nat -> collatz_aux2 n fuel <> nil.
Proof. intros. destruct fuel; [lia | simpl; congruence]. Qed.

Lemma collatz_aux2_extend :
  forall fuel n,
    (fuel > 0)%nat ->
    collatz_aux2 n (S fuel) = collatz_aux2 n fuel ++ [collatz_next (last (collatz_aux2 n fuel) 0)].
Proof.
  induction fuel as [|fuel' IH]; intros n0 Hfuel.
  - lia.
  - destruct fuel' as [|fuel''].
    + simpl. reflexivity.
    + destruct fuel'' as [|fuel'''].
      * simpl. reflexivity.
      * rewrite collatz_aux2_S.
        rewrite (collatz_aux2_S n0 (S (S fuel'''))).
        assert (Hlast0 : forall a l, l <> nil -> last (a :: l) 0 = last l 0).
        { intros. destruct l; [contradiction | reflexivity]. }
        rewrite Hlast0 with (a := n0) (l := collatz_aux2 (collatz_next n0) (S fuel'''));
          [| apply collatz_aux2_non_nil; lia].
        f_equal.
        rewrite IH with (n := collatz_next n0); [|lia].
        simpl. reflexivity.
Qed.

Fixpoint collatz_path {original current output_l} (H : odd_collatz_prefix original current output_l) : list Z :=
  match H with
  | odd_collatz_init _ _ => [original]
  | odd_collatz_odd _ n l H' _ _ => collatz_path H' ++ [3 * n + 1]
  | odd_collatz_even _ n l H' _ _ => collatz_path H' ++ [n / 2]
  end.

Lemma collatz_path_is_aux2 :
  forall original current output_l (H : odd_collatz_prefix original current output_l),
    collatz_path H = collatz_aux2 original (length (collatz_path H)).
Proof.
  intros original current output_l H.
  induction H as [orig Hpos | orig n l H' HIH Hn1 Hnodd | orig n l H' HIH Hn1 Hneven].
  - simpl. reflexivity.
  - simpl collatz_path in *.
    rewrite app_length, Nat.add_comm; simpl.
    rewrite collatz_aux2_extend; [|lia].
    rewrite <- HIH.
    rewrite last_app. rewrite HIH. simpl.
    replace (3 * n + 1) with (collatz_next n) by (unfold collatz_next; destruct (Z.even n); lia).
    reflexivity.
  - simpl collatz_path in *.
    rewrite app_length, Nat.add_comm; simpl.
    rewrite collatz_aux2_extend; [|lia].
    rewrite <- HIH.
    rewrite last_app. rewrite HIH. simpl.
    replace (n / 2) with (collatz_next n) by (unfold collatz_next; destruct (Z.even n); lia).
    reflexivity.
Qed.

Lemma collatz_path_last :
  forall original current output_l (H : odd_collatz_prefix original current output_l),
    last (collatz_path H) 0 = current.
Proof.
  intros original current output_l H.
  induction H as [orig Hpos | orig n l H' HIH Hn1 Hnodd | orig n l H' HIH Hn1 Hneven].
  - simpl. reflexivity.
  - simpl. rewrite last_app. auto.
  - simpl. rewrite last_app. auto.
Qed.

Lemma collatz_path_no_one_before_end :
  forall original current output_l (H : odd_collatz_prefix original current output_l),
    current = 1 ->
    forall fuel, (fuel > 0)%nat -> (fuel < length (collatz_path H))%nat -> last (collatz_aux2 original fuel) 0 <> 1.
Proof.
  intros original current output_l H Hcur fuel Hfuel Hlt.
  rewrite collatz_path_is_aux2 in Hlt.
  remember (length (collatz_path H)) as len eqn:Hlen.
  revert original current output_l H Hcur Hlen Hlt.
  induction fuel as [|fuel' IH]; intros; [lia |].
  destruct H as [orig Hpos | orig n l H' Hn1 Hnodd | orig n l H' Hn1 Hneven];
    simpl in Hlen; simpl collatz_path in Hlen.
  - lia.
  - simpl. destruct fuel' as [|fuel''].
    + simpl. lia.
    + rewrite collatz_path_is_aux2 in Hlt. simpl in Hlt.
      rewrite collatz_aux2_extend; [|lia].
      rewrite last_app. simpl.
      apply IH with (H := H'); auto; lia.
  - simpl. destruct fuel' as [|fuel''].
    + simpl. lia.
    + rewrite collatz_path_is_aux2 in Hlt. simpl in Hlt.
      rewrite collatz_aux2_extend; [|lia].
      rewrite last_app. simpl.
      apply IH with (H := H'); auto; lia.
Qed.

Lemma collatz_aux_eq_aux2_no_one :
  forall n fuel,
    (forall k, (0 < k < fuel)%nat -> last (collatz_aux2 n k) 0 <> 1) ->
    collatz_aux n fuel = collatz_aux2 n fuel.
Proof.
  induction fuel as [|fuel' IH]; intros Hno.
  - simpl. reflexivity.
  - simpl. destruct (Z.eqb_spec n 1).
    + subst. exfalso. apply Hno with (k := 1%nat); [lia |].
      simpl. reflexivity.
    + f_equal. apply IH. intros k Hk.
      specialize (Hno (S k)).
      replace (last (collatz_aux2 (collatz_next n) k) 0) with (last (collatz_aux2 n (S k)) 0); auto.
      simpl. reflexivity.
Qed.

Lemma filter_last_when :
  forall (l : list Z) (a : Z),
    last l 0 = a ->
    Z.odd a = true ->
    last (filter (fun x => Z.odd x) l) 0 = a.
Proof.
  induction l; intros a' Hlast Hodd.
  - simpl in Hlast. subst. simpl. reflexivity.
  - simpl. destruct l as [|b tl].
    + simpl in Hlast. subst. rewrite Hodd. simpl. reflexivity.
    + simpl in Hlast. specialize (IHl _ Hlast Hodd).
      destruct (Z.odd a); auto; simpl; auto.
Qed.

Lemma list_decompose_last :
  forall (l : list Z),
    l <> nil ->
    exists l' a, l = l' ++ [a] /\ last l 0 = a.
Proof.
  induction l.
  - intros H. contradiction.
  - intros _. destruct l as [|b tl].
    + exists nil, a. simpl. auto.
    + destruct IHl as [l' [x [Heq Hlast]]]; [congruence |].
      exists (a :: l'), x. simpl. rewrite Heq. auto.
Qed.

Lemma collatz_path_output_relation :
  forall original current output_l (H : odd_collatz_prefix original current output_l),
    (current <> 1 ->
      output_l = 1 :: (if Z.odd current
                       then removelast (filter (fun x => Z.odd x) (collatz_path H))
                       else filter (fun x => Z.odd x) (collatz_path H))) /\
    (current = 1 ->
      output_l = 1 :: removelast (filter (fun x => Z.odd x) (collatz_path H))).
Proof.
  intros original current output_l H.
  induction H as [orig Hpos | orig n l H' HIH Hn1 Hnodd | orig n l H' HIH Hn1 Hneven].
  - simpl. destruct (Z.eqb_spec orig 1).
    + subst. simpl. repeat split; auto.
    + simpl. repeat split; auto.
      * destruct (Z.odd orig); auto.
      * destruct (Z.odd orig); auto; simpl; auto.
  - simpl collatz_path in *.
    destruct HIH as [Hodd Heven].
    repeat split.
    + intros Hcur. exfalso. lia.
    + intros Hcur. simpl in Hcur. lia.
    + intros Hcur.
      assert (Hcur' : n <> 1) by lia.
      specialize (Hodd Hcur').
      rewrite filter_app. simpl.
      replace (Z.odd (3 * n + 1)) with false.
      * rewrite Hodd. simpl. rewrite app_nil_r. reflexivity.
      * symmetry. apply Zodd_even_plus. replace (3 * n + 1) with (n + (2 * n + 1)) by lia.
        apply Zeven_plus_Zodd; [apply Zeven_2p |].
        replace (2 * n + 1) with (2 * n + 1) by lia. apply Zodd_2p_plus_1.
    + intros Hcur. exfalso. lia.
  - simpl collatz_path in *.
    destruct HIH as [Hodd Heven].
    repeat split.
    + intros Hcur.
      assert (Hcur' : n <> 1) by lia.
      specialize (Hodd Hcur').
      rewrite filter_app. simpl.
      destruct (Z.eqb_spec (n / 2) 1).
      * exfalso. lia.
      * destruct (Z.odd (n / 2)) eqn:Hodd2.
        -- rewrite Hodd. simpl. rewrite app_nil_r. reflexivity.
        -- rewrite Hodd. simpl. reflexivity.
    + intros Hcur.
      rewrite filter_app. simpl.
      destruct (Z.odd (n / 2)) eqn:Hodd2.
      * rewrite Heven; auto. simpl. rewrite app_nil_r. reflexivity.
      * rewrite Heven; auto. simpl. reflexivity.
Qed.

Lemma odd_collatz_prefix_to_spec :
  forall original output_l,
    odd_collatz_prefix original 1 output_l ->
    exists c_seq,
      collatz_list original c_seq /\
      Permutation output_l (filter (fun x => Z.odd x) c_seq).
Proof.
  intros original output_l H.
  destruct (Z.eqb_spec original 1).
  - subst. inversion H; subst. exists [1]. split.
    + exists 1%nat. simpl. auto.
    + simpl. apply Permutation_refl.
  - exists (collatz_path H).
    split.
    + exists (length (collatz_path H)).
      split.
      * apply collatz_aux_eq_aux2_no_one.
        intros k Hk. apply collatz_path_no_one_before_end; auto.
        rewrite collatz_path_is_aux2. lia.
      * apply collatz_path_last.
    + pose proof (collatz_path_output_relation _ _ _ H) as [_ H1].
      specialize (H1 eq_refl).
      set (odds := filter (fun x : Z => Z.odd x) (collatz_path H)) in *.
      assert (Hlast : last odds 0 = 1).
      { unfold odds. apply filter_last_when; auto. apply collatz_path_last. }
      assert (Hodds : odds <> nil).
      { unfold odds. destruct (collatz_path H); [discriminate H1 | simpl; congruence]. }
      destruct (list_decompose_last _ Hodds) as [odds' [a [Heq Hlasta]]].
      rewrite Hlast in Hlasta. subst a.
      rewrite Heq in H1.
      rewrite H1.
      apply Permutation_cons_append.
Qed.

Lemma proof_of_p123_get_odd_collatz_safety_wit_12 : p123_get_odd_collatz_safety_wit_12.
Proof.
  unfold p123_get_odd_collatz_safety_wit_12. intros. Intros. entailer!.
  pose proof (H2 H1) as Hsafe.
  lia.
Qed.

Lemma proof_of_p123_get_odd_collatz_safety_wit_13 : p123_get_odd_collatz_safety_wit_13.
Proof.
  unfold p123_get_odd_collatz_safety_wit_13. intros. Intros. entailer!.
  pose proof (H2 H1) as Hsafe.
  lia.
Qed.

Lemma proof_of_p123_get_odd_collatz_entail_wit_1 : p123_get_odd_collatz_entail_wit_1.
Proof.
  unfold p123_get_odd_collatz_entail_wit_1. intros. Intros. Exists [1].
  entailer!. sep_apply IntArray.seg_single. entailer!.
  - constructor. lia.
  - destruct H2 as [Hpre Hsafe]. apply Hsafe.
Qed.

Lemma proof_of_p123_get_odd_collatz_entail_wit_2 : p123_get_odd_collatz_entail_wit_2.
Proof.
  unfold p123_get_odd_collatz_entail_wit_2. intros. Intros. Exists output_l_2.
  entailer!.
  pose proof (H9 H7) as Hsafe.
  lia.
Qed.

Lemma proof_of_p123_get_odd_collatz_entail_wit_3_1 : p123_get_odd_collatz_entail_wit_3_1.
Proof.
  unfold p123_get_odd_collatz_entail_wit_3_1. intros. Intros. Exists output_l_2.
  entailer!.
  - constructor; auto. lia.
  - unfold collatz_step_safe. intros Hodd_new.
    pose proof (H9 H7) as Hsafe. destruct Hsafe as (Hb1 & Hb2 & Hlen & Heven).
    repeat split.
    + apply Heven. lia.
    + assert (0 < 3 * n + 1 < INT_MAX) by lia.
      destruct (Z.eqb_spec (n / 2) 1).
      * lia.
      * nia.
    + intros Hneq. apply Hlen. lia.
    + intros Heven2. apply Heven. lia.
Qed.

Lemma proof_of_p123_get_odd_collatz_entail_wit_3_2 : p123_get_odd_collatz_entail_wit_3_2.
Proof.
  unfold p123_get_odd_collatz_entail_wit_3_2. intros. Intros.
  Exists (output_l_2 ++ [n]) (n * 3 + 1).
  entailer!.
  - constructor; auto. lia.
  - unfold collatz_step_safe. intros Hodd_new.
    pose proof (H2 H0) as Hsafe. destruct Hsafe as (Hb1 & Hb2 & Hlen & Heven).
    repeat split.
    + lia.
    + lia.
    + intros Hneq. rewrite Zlength_app, Zlength_cons, Zlength_nil.
      assert (Zlength output_l_2 < 1024) by (apply Hlen; lia).
      lia.
    + intros Heven2. assert (Hn : n * 3 + 1 = 2 * ((n * 3 + 1) / 2)) by lia.
      nia.
Qed.

Lemma proof_of_p123_get_odd_collatz_entail_wit_4 : p123_get_odd_collatz_entail_wit_4.
Proof.
  unfold p123_get_odd_collatz_entail_wit_4. intros. Intros. Exists output_l_2.
  entailer!.
Qed.

Lemma proof_of_p123_get_odd_collatz_return_wit_1 : p123_get_odd_collatz_return_wit_1.
Proof.
  unfold p123_get_odd_collatz_return_wit_1. intros. Intros.
  Exists sorted_full_l sorted_l output_size_2 data_2.
  entailer!.
  - eapply Permutation_trans.
    + apply Permutation_sym. apply H9.
    + pose proof (odd_collatz_prefix_to_spec _ _ H17) as [c_seq [Hc Hperm]].
      apply Permutation_sym. apply Hperm.
  - destruct H8; auto.
Qed.
Lemma collatz_aux2_extend :
  forall n fuel,
    (fuel > 0)%nat ->
    collatz_aux2 n (S fuel) = collatz_aux2 n fuel ++ [collatz_next (last (collatz_aux2 n fuel) 0)].
Proof.
  intros n. revert n. induction fuel as [|fuel' IH]; intros n0 Hfuel.
  - lia.
  - destruct fuel' as [|fuel''].
    + simpl. reflexivity.
    + simpl. let T := type of IH in idtac T. admit.
Admitted.
