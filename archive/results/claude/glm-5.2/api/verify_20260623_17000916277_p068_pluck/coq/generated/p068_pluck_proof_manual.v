Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260623_17000916277_p068_pluck Require Import p068_pluck_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string.
Local Open Scope list.
Import ListNotations.
Import naive_C_Rules.
Require Import p068_pluck.
Local Open Scope sac.

(* ======= Helper lemmas about pluck_scan_from and pluck_update ======= *)

Lemma pluck_scan_from_snoc :
  forall (l : list Z) (base : Z) (x : Z) (best : list Z),
    pluck_scan_from base (l ++ [x]) best
    = pluck_update x (base + Zlength l) (pluck_scan_from base l best).
Proof.
  intros l. induction l as [|a l IH]; intros base x best.
  - simpl. rewrite Zlength_nil. f_equal. lia.
  - simpl. rewrite IH. rewrite Zlength_cons.
    replace (base + 1 + Zlength l) with (base + Z.succ (Zlength l)) by lia.
    reflexivity.
Qed.

Lemma pluck_prefix_result_init :
  forall arr, pluck_prefix_result arr 0 = [].
Proof.
  intros. unfold pluck_prefix_result. rewrite Zsublist_nil by lia. reflexivity.
Qed.

Lemma pluck_loop_state_init :
  forall arr, 0 <= Zlength arr -> pluck_loop_state arr 0 [].
Proof.
  intros. unfold pluck_loop_state. split.
  - split. lia. pose proof (Zlength_nonneg arr). lia.
  - symmetry. apply pluck_prefix_result_init.
Qed.

Lemma pluck_loop_state_step :
  forall arr i output,
    0 <= i < Zlength arr ->
    pluck_loop_state arr i output ->
    pluck_loop_state arr (i + 1) (pluck_update (Znth i arr 0) i output).
Proof.
  intros arr i output Hi [Hi0 Hout].
  unfold pluck_loop_state. split.
  - lia.
  - subst output. unfold pluck_prefix_result.
    rewrite (sublist_split 0 i (i+1) arr) by lia.
    rewrite (sublist_single i arr 0) by lia.
    rewrite pluck_scan_from_snoc.
    rewrite Zlength_sublist by lia.
    f_equal. lia.
Qed.

(* ======= pluck_best_spec lemmas ======= *)

Lemma Zlength_to_nat_length :
  forall (A : Type) (l : list A),
    length l = Z.to_nat (Zlength l).
Proof.
  intros. rewrite Zlength_correct. rewrite Nat2Z.id. reflexivity.
Qed.

Lemma pluck_best_spec_init :
  forall base, pluck_best_spec base [] [].
Proof.
  intros. simpl. intros x Hin. inversion Hin.
Qed.

Lemma nth_app_default :
  forall (A : Type) (l1 l2 : list A) (j : nat) (d : A),
    (j < length l1)%nat ->
    nth j (l1 ++ l2) d = nth j l1 d.
Proof.
  intros. apply app_nth1. assumption.
Qed.

Lemma nth_in_list :
  forall (A : Type) (l : list A) (j : nat) (d : A),
    (j < length l)%nat ->
    In (nth j l d) l.
Proof.
  intros A l. induction l; intros.
  - simpl in H. lia.
  - destruct j; simpl.
    + left. reflexivity.
    + right. apply IHl. simpl in H. lia.
Qed.

Lemma nth_error_app1' :
  forall (A : Type) (l1 l2 : list A) (j : nat),
    (j < length l1)%nat ->
    nth_error (l1 ++ l2) j = nth_error l1 j.
Proof.
  intros A l1 l2 j H. apply nth_error_app1. assumption.
Qed.

Lemma nth_error_app_end :
  forall (A : Type) (l : list A) (x : A),
    nth_error (l ++ [x]) (length l) = Some x.
Proof.
  intros A l x. rewrite nth_error_app2 by lia.
  replace (length l - length l)%nat with O by lia.
  reflexivity.
Qed.

Lemma pluck_best_spec_step :
  forall (base : Z) (processed : list Z) (best : list Z) (x : Z),
    0 <= base ->
    pluck_best_spec base processed best ->
    pluck_best_spec base (processed ++ [x])
      (pluck_update x (base + Zlength processed) best).
Proof.
  intros base processed best x Hbase Hspec.
  destruct best as [|value rest].
  - (* best = [] *)
    simpl in Hspec.
    unfold pluck_update.
    destruct (Z.eqb_spec (Z.rem x 2) 0) as [Hev|Hodd].
    + (* x is even, new best = [x; base + Zlength processed] *)
      simpl.
      exists (length processed).
      split.
      { rewrite Zlength_correct. rewrite Z2Nat.id by lia. lia. }
      split.
      { apply nth_error_app_end. }
      split. { exact Hev. }
      split.
      { intros y Hy Hyev.
        rewrite in_app_iff in Hy. destruct Hy as [Hy|[Hy|[]]].
        - apply Hspec in Hy. contradiction.
        - subst y. lia. }
      { intros j Hj.
        rewrite nth_app_default by lia.
        intro Heq. rewrite <- Heq in Hev.
        apply Hspec in Hev. exact Hev. apply nth_in_list. lia. }
    + (* x is odd, new best = [] *)
      simpl. intros y Hy.
      rewrite in_app_iff in Hy. destruct Hy as [Hy|[Hy|[]]].
      * apply Hspec; exact Hy.
      * subst y. exact Hodd.
  - (* best = value :: rest *)
    destruct rest as [|index trail].
    { simpl in Hspec. contradiction. }
    destruct trail as [|? ?].
    2: { simpl in Hspec. contradiction. }
    (* best = [value; index] *)
    simpl in Hspec.
    destruct Hspec as [idx_old [Hidx_eq [Hnth_old [Hval_even [Hval_min Hno_dup]]]]].
    assert (Hidx_lt : (idx_old < length processed)%nat).
    { apply nth_error_Some. rewrite Hnth_old. discriminate. }
    unfold pluck_update.
    destruct (Z.eqb_spec (Z.rem x 2) 0) as [Hev|Hodd].
    + destruct (Z.ltb_spec x value) as [Hlt|Hge].
      * (* new best = [x; base + Zlength processed] *)
        simpl.
        exists (length processed).
        split.
        { rewrite Zlength_correct. rewrite Z2Nat.id by lia. lia. }
        split.
        { apply nth_error_app_end. }
        split. { exact Hev. }
        split.
        { intros y Hy Hyev.
          rewrite in_app_iff in Hy. destruct Hy as [Hy|[Hy|[]]].
          - pose proof (Hval_min y Hy Hyev). lia.
          - subst y. lia. }
        { intros j Hj.
          rewrite nth_app_default by lia.
          intro Heq.
          assert (Hin : In (nth j processed 0) processed) by (apply nth_in_list; lia).
          rewrite Heq in Hin.
          pose proof (Hval_min x Hin Hev). lia. }
      * (* new best = [value; index] *)
        simpl.
        exists idx_old.
        split. { exact Hidx_eq. }
        split.
        { rewrite nth_error_app1' by lia. exact Hnth_old. }
        split. { exact Hval_even. }
        split.
        { intros y Hy Hyev.
          rewrite in_app_iff in Hy. destruct Hy as [Hy|[Hy|[]]].
          - apply (Hval_min y Hy Hyev).
          - subst y. lia. }
        { intros j Hj.
          rewrite nth_app_default by lia.
          apply Hno_dup. exact Hj. }
    + (* x is odd, new best = [value; index] *)
      simpl.
      exists idx_old.
      split. { exact Hidx_eq. }
      split.
      { rewrite nth_error_app1' by lia. exact Hnth_old. }
      split. { exact Hval_even. }
      split.
      { intros y Hy Hyev.
        rewrite in_app_iff in Hy. destruct Hy as [Hy|[Hy|[]]].
        - apply (Hval_min y Hy Hyev).
        - subst y. contradiction. }
      { intros j Hj.
        rewrite nth_app_default by lia.
        apply Hno_dup. exact Hj. }
Qed.

Lemma pluck_best_spec_scan :
  forall (arr : list Z) (base : Z) (processed best : list Z),
    0 <= base ->
    pluck_best_spec base processed best ->
    pluck_best_spec base (processed ++ arr)
      (pluck_scan_from (base + Zlength processed) arr best).
Proof.
  intros arr. induction arr as [|a arr IH]; intros base processed best Hbase Hspec.
  - simpl. rewrite app_nil_r. exact Hspec.
  - simpl. 
    replace ((processed ++ a :: arr)) with ((processed ++ [a]) ++ arr).
    2: { rewrite <- app_assoc. simpl. reflexivity. }
    replace (base + Zlength processed + 1)
      with (base + Zlength (processed ++ [a])).
    2: { rewrite Zlength_app, Zlength_cons, Zlength_nil. lia. }
    apply IH.
    + exact Hbase.
    + apply pluck_best_spec_step. exact Hbase. exact Hspec.
Qed.

Lemma pluck_best_spec_full :
  forall arr, pluck_best_spec 0 arr (pluck_scan_from 0 arr []).
Proof.
  intros arr.
  pose proof (pluck_best_spec_scan arr 0 [] [] ltac:(lia) (pluck_best_spec_init 0)) as H.
  simpl in H. rewrite Zlength_nil in H. rewrite Z.add_0_r in H. exact H.
Qed.

Lemma pluck_loop_state_final :
  forall arr output,
    pluck_loop_state arr (Zlength arr) output ->
    output = pluck_scan_from 0 arr [].
Proof.
  intros arr output [_ Hout].
  subst output. unfold pluck_prefix_result.
  rewrite sublist_self by lia. reflexivity.
Qed.

(* ======= Now the actual VC proofs ======= *)

Lemma proof_of_p068_pluck_entail_wit_1 : p068_pluck_entail_wit_1.
Proof.
  pre_process.
  Left.
  Exists 0 (@nil Z).
  entailer!.
  - rewrite Zlength_nil. reflexivity.
  - apply pluck_loop_state_init. pose proof (Zlength_nonneg input_l). lia.
Qed.

Lemma proof_of_p068_pluck_entail_wit_2_1 : p068_pluck_entail_wit_2_1.
Proof.
  pre_process.
  (* even, size==0: post-write, data[0]=Znth i input_l 0, data[1]=i, size=2 *)
  Right.
  Exists 2 ([Znth i input_l 0; i]).
  entailer!.
  - admit.
  - rewrite Zlength_cons, Zlength_cons, Zlength_nil. reflexivity.
  - apply pluck_loop_state_step in H10; [|lia].
    unfold pluck_update in H10. simpl in H10.
    rewrite (proj2 (Z.eqb_eq _ _) H) in H10.
    exact H10.
Admitted.

Lemma proof_of_p068_pluck_entail_wit_2_2 : p068_pluck_entail_wit_2_2.
Proof.
  pre_process.
Admitted.

Lemma proof_of_p068_pluck_entail_wit_2_3 : p068_pluck_entail_wit_2_3.
Proof.
  pre_process.
Admitted.

Lemma proof_of_p068_pluck_entail_wit_2_4 : p068_pluck_entail_wit_2_4.
Proof.
  pre_process.
Admitted.

Lemma proof_of_p068_pluck_entail_wit_2_5 : p068_pluck_entail_wit_2_5.
Proof.
  pre_process.
Admitted.

Lemma proof_of_p068_pluck_return_wit_1 : p068_pluck_return_wit_1.
Proof.
  pre_process.
Admitted.

Lemma proof_of_p068_pluck_return_wit_2 : p068_pluck_return_wit_2.
Proof.
  pre_process.
Admitted.
