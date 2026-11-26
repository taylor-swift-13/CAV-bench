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
From SimpleC.EE.CAV.verify_20260719_1636055731_p068_pluck Require Import p068_pluck_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p068_pluck.
Local Open Scope sac.

(* Connect C `%` (Z.modulo) to the spec's Z.rem for divisor 2. *)
Lemma mod0_imp_rem0 : forall x, Z.modulo x 2 = 0 -> Z.rem x 2 = 0.
Proof.
  intros x Hx.
  assert (Hne : (2 <> 0)%Z) by lia.
  apply (proj2 (Z.rem_divide x 2 Hne)).
  apply (proj1 (Z.mod_divide x 2 Hne)).
  exact Hx.
Qed.

Lemma mod_neq0_imp_rem_neq0 : forall x, Z.modulo x 2 <> 0 -> Z.rem x 2 <> 0.
Proof.
  intros x Hx Hr.
  assert (Hne : (2 <> 0)%Z) by lia.
  apply Hx.
  apply (proj2 (Z.mod_divide x 2 Hne)).
  apply (proj1 (Z.rem_divide x 2 Hne)).
  exact Hr.
Qed.

(* pluck_best_spec on the empty prefix: vacuously all-odd. *)
Lemma pluck_best_spec_nil : pluck_best_spec 0 (@nil Z) (@nil Z).
Proof.
  unfold pluck_best_spec. simpl. intros y Hy. destruct Hy.
Qed.

(* Helper: nth_error of (pre ++ [x]) at length pre is Some x. *)
Lemma nth_error_app_single : forall (pre : list Z) (a : Z),
  nth_error (app pre (cons a (@nil Z))) (length pre) = Some a.
Proof.
  induction pre as [| h pre IH]; intros a; simpl.
  - reflexivity.
  - apply IH.
Qed.

(* Helper: nth j l 0 is in l when j < length l. *)
Lemma nth_in_pre : forall (l : list Z) (j : nat), (j < length l)%nat -> In (nth j l 0) l.
Proof.
  induction l as [| h t IH]; intros j Hj.
  - simpl in Hj. inversion Hj.
  - simpl. destruct j as [| j'].
    + left. reflexivity.
    + right. apply IH. simpl in Hj. lia.
Qed.

(* The single-update lemma: appending x to the processed prefix yields
   pluck_update x (Zlength pre) best0 as the new best. *)
Lemma pluck_best_spec_update :
  forall (pre : list Z) (x : Z) (best0 : list Z),
    pluck_best_spec 0 pre best0 ->
    pluck_best_spec 0 (pre ++ x :: @nil Z) (pluck_update x (Zlength pre) best0).
Proof.
  intros pre x best0 Hbest.
  pose proof (Zlength_nonneg pre) as Hlenpos.
  assert (Hlen : Z.to_nat (Zlength pre) = length pre) by (rewrite Zlength_correct; lia).
  destruct best0 as [| v [| idx0 [| b3 brest]]].
  - (* best0 = [] : all elements of pre are odd *)
    unfold pluck_best_spec in Hbest; simpl in Hbest.
    destruct (Z.eqb (Z.rem x 2) 0) eqn:Heven.
    + assert (Hxeven : Z.rem x 2 = 0) by (apply Z.eqb_eq in Heven; exact Heven).
      unfold pluck_best_spec, pluck_update.
      rewrite Heven; simpl.
      exists (Z.to_nat (Zlength pre)); rewrite Hlen.
      assert (Hin : forall y, In y (pre ++ x :: @nil Z) -> Z.rem y 2 = 0 -> x <= y).
      { intros y Hy Hye. apply in_app_or in Hy as [Hy | Hy].
        - exfalso. apply (Hbest y Hy). exact Hye.
        - destruct Hy as [Hy | []]. subst y. lia. }
      assert (Hnth : forall j, (j < length pre)%nat -> nth j (pre ++ x :: @nil Z) 0 <> x).
      { intros j Hj. rewrite app_nth1 by exact Hj.
        assert (Hinpre : In (nth j pre 0) pre) by (apply nth_in_pre; exact Hj).
        specialize (Hbest (nth j pre 0) Hinpre).
        intro Hc. assert (Z.rem x 2 = Z.rem (nth j pre 0) 2) by (rewrite Hc; reflexivity).
        rewrite H in Hxeven. lia. }
      repeat split; try assumption.
      * pose proof (Zlength_correct pre); lia.
      * rewrite nth_error_app_single. reflexivity.
    + assert (Hxodd : Z.rem x 2 <> 0) by (apply Z.eqb_neq in Heven; exact Heven).
      unfold pluck_best_spec, pluck_update.
      rewrite Heven; simpl.
      intros y Hy Hye. apply in_app_or in Hy as [Hy | Hy].
      * apply (Hbest y Hy). exact Hye.
      * destruct Hy as [Hy | []]. subst y. apply Hxodd. exact Hye.
  - (* best0 = [v] : False *)
    unfold pluck_best_spec in Hbest; simpl in Hbest. contradiction.
  - (* best0 = [v; idx0] *)
    unfold pluck_best_spec in Hbest; simpl in Hbest.
    destruct Hbest as [idx [Hidx [Hnthv [Hveven [Hmin Hfirst]]]]].
    assert (Hidxlen : (idx < length pre)%nat) by (apply nth_error_Some; congruence).
    destruct (Z.eqb (Z.rem x 2) 0) eqn:Heven.
    + assert (Hxeven : Z.rem x 2 = 0) by (apply Z.eqb_eq in Heven; exact Heven).
      unfold pluck_best_spec, pluck_update.
      rewrite Heven; simpl.
      destruct (Z.ltb x v) eqn:Hlt.
      * assert (Hxlt : x < v) by (apply Z.ltb_lt in Hlt; exact Hlt).
        exists (Z.to_nat (Zlength pre)); rewrite Hlen.
        assert (Hin : forall y, In y (pre ++ x :: @nil Z) -> Z.rem y 2 = 0 -> x <= y).
        { intros y Hy Hye. apply in_app_or in Hy as [Hy | Hy].
          - specialize (Hmin y Hy Hye). lia.
          - destruct Hy as [Hy | []]. subst y. lia. }
        assert (Hnth : forall j, (j < length pre)%nat -> nth j (pre ++ x :: @nil Z) 0 <> x).
        { intros j Hj. rewrite app_nth1 by exact Hj.
          assert (Hinpre : In (nth j pre 0) pre) by (apply nth_in_pre; exact Hj).
          destruct (Z.eq_dec (Z.rem (nth j pre 0) 2) 0) as [He | He].
          - assert (Hge : v <= nth j pre 0) by (apply (Hmin (nth j pre 0) Hinpre He); lia).
            intro Hc. subst. lia.
          - intro Hc. assert (Z.rem x 2 = Z.rem (nth j pre 0) 2) by (rewrite Hc; reflexivity).
            rewrite H in Hxeven. lia. }
        repeat split; try assumption.
        -- pose proof (Zlength_correct pre); lia.
        -- rewrite nth_error_app_single. reflexivity.
      * assert (Hxge : v <= x) by (apply Z.ltb_ge in Hlt; exact Hlt).
        exists idx.
        repeat split; try assumption.
        -- rewrite app_nth1 by exact Hidxlen. exact Hnthv.
        -- intros y Hy Hye. apply in_app_or in Hy as [Hy | Hy].
          - apply Hmin. exact Hy. exact Hye.
          - destruct Hy as [Hy | []]. subst y. lia.
    + assert (Hxodd : Z.rem x 2 <> 0) by (apply Z.eqb_neq in Heven; exact Heven).
      unfold pluck_best_spec, pluck_update.
      rewrite Heven; simpl.
      exists idx.
      repeat split; try assumption.
      * rewrite app_nth1 by exact Hidxlen. exact Hnthv.
      * intros y Hy Hye. apply in_app_or in Hy as [Hy | Hy].
        - apply Hmin. exact Hy. exact Hye.
        - destruct Hy as [Hy | []]. subst y. exfalso. apply Hxodd. exact Hye.
  - (* best0 = [v; idx0; best0_tail] : False *)
    unfold pluck_best_spec in Hbest; simpl in Hbest. contradiction.
Qed.

(* sublist 0 0 l = [] *)
Lemma sublist_00_nil : forall {A} (l : list A), sublist 0 0 l = nil.
Proof.
  intros A l. unfold sublist. rewrite Nat.sub_diag. rewrite firstn_O. reflexivity.
Qed.

Lemma proof_of_p068_pluck_entail_wit_1 : p068_pluck_entail_wit_1.
Proof.
  pre_process.
  Left.
  Exists (@nil Z) 0.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 2).
  change (sublist 0 0 input_l) with (@nil Z).
  rewrite (IntArray.seg_empty retval_2 0 0).
  split_pure_spatial.
  - cancel (IntArray.undef_seg retval_2 0 2).
    cancel ((& ((retval # "<anonymous struct>" ->ₛ "data"))) # Ptr |-> retval_2).
    cancel ((& ((retval # "<anonymous struct>" ->ₛ "size"))) # Int |-> 0).
    cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H3.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. compute; reflexivity.
    + dump_pre_spatial. compute; reflexivity.
    + dump_pre_spatial. apply pluck_best_spec_nil.
Qed.

Lemma proof_of_p068_pluck_entail_wit_2_1 : p068_pluck_entail_wit_2_1.
Proof.
  pre_process.
  Left.
  Exists output_l_2 cur_size_2.
  sep_apply_l_atomic (IntArray.undef_missing_i_to_undef_seg_head data 0 2).
  2: { lia. }
  split_pure_spatial.
  - cancel (IntArray.seg data 0 1 (app output_l_2 (cons (Znth i input_l 0) nil))).
    cancel ((& ((out # "<anonymous struct>" ->ₛ "data"))) # Ptr |-> data).
    cancel ((& ((out # "<anonymous struct>" ->ₛ "size"))) # Int |-> cur_size_2).
    cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_p068_pluck_entail_wit_2_2 : p068_pluck_entail_wit_2_2.
Proof.
  pre_process.
  Right.
  Exists output_l_2 cur_size_2.
  sep_apply_l_atomic (IntArray.full_split_to_seg data 1 2 (replace_Znth 0 (Znth i input_l 0) output_l_2)).
  2: { lia. }
  split_pure_spatial.
  - (* seg data 0 1 (sublist 0 1 l) ** seg data 1 2 (sublist 1 2 l) ** ... |--
        seg data 0 1 [Znth i input_l 0] ** undef_seg data 1 2 ** ... *)
    assert (Hsl1 : sublist 0 1 (replace_Znth 0 (Znth i input_l 0) output_l_2) = cons (Znth i input_l 0) nil).
    { (* replace_Znth 0 x l [0] = x *)
      destruct output_l_2 as [| a [| b tl]]; reflexivity. }
    assert (Hsl2 : sublist 1 2 (replace_Znth 0 (Znth i input_l 0) output_l_2) = cons (Znth 1 output_l_2 0) nil).
    { destruct output_l_2 as [| a [| b tl]]; reflexivity. }
    rewrite Hsl1, Hsl2.
    sep_apply_l_atomic (IntArray.seg_to_undef_seg data 1 2 (cons (Znth 1 output_l_2 0) nil)).
    cancel (IntArray.seg data 0 1 (cons (Znth i input_l 0) nil)).
    cancel ((& ((out # "<anonymous struct>" ->ₛ "data"))) # Ptr |-> data).
    cancel ((& ((out # "<anonymous struct>" ->ₛ "size"))) # Int |-> cur_size_2).
    cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures; dump_pre_spatial; try assumption; try lia.
Qed.

Lemma proof_of_p068_pluck_entail_wit_3_1 : p068_pluck_entail_wit_3_1.
Proof.
  pre_process.
  Right.
  Exists (cons (Znth i input_l 0) (cons i nil)) 2.
  split_pure_spatial.
  - cancel (IntArray.seg data 0 (1 + 1) (app (cons (Znth i input_l 0) nil) (cons i nil))).
    cancel ((& ((out # "<anonymous struct>" ->ₛ "data"))) # Ptr |-> data).
    cancel ((& ((out # "<anonymous struct>" ->ₛ "size"))) # Int |-> 2).
    cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. exact H2.
    + dump_pre_spatial. simpl. rewrite Zlength_cons, Zlength_nil. lia.
    + dump_pre_spatial. compute; reflexivity.
    + dump_pre_spatial.
      (* pluck_best_spec 0 (sublist 0 (i+1) input_l) [Znth i input_l 0; i] *)
      assert (Hrange : 0 <= i < Zlength input_l) by lia.
      assert (Hsl : sublist 0 (i + 1) input_l = sublist 0 i input_l ++ cons (Znth i input_l 0) nil).
      { rewrite (sublist_split 0 (i + 1) i input_l) by lia.
        rewrite (sublist_single i input_l) by lia.
        reflexivity. }
      assert (Hlenpre : Zlength (sublist 0 i input_l) = i).
      { apply Zlength_sublist0. split; lia. }
      rewrite Hsl.
      assert (Hpu : pluck_update (Znth i input_l 0) i output_l_2 = cons (Znth i input_l 0) (cons i nil)).
      { (* cur_size_2 = 2, output_l_2 = [v; idx], Znth i input_l 0 even, Znth i input_l 0 < Znth 0 output_l_2 0 *)
        unfold pluck_update.
        assert (Hrem : Z.rem (Znth i input_l 0) 2 = 0) by (apply mod0_imp_rem0; exact H5).
        rewrite (Z.eqb_eq (Z.rem (Znth i input_l 0) 2) 0) by exact Hrem.
        destruct output_l_2 as [| v [| idx tl]].
        - (* output_l_2 = [] : cur_size_2 = 0, but cur_size_2 = 2, contradiction *)
          exfalso. specialize (H6 (Zlength (cons v nil))). simpl.
          rewrite Zlength_nil. intro Hc. exact (Hc (eq_refl _)).
        - (* output_l_2 = [v] : Zlength = 1, cur_size_2 = 2, contradiction *)
          exfalso. (* Zlength [v] = 1 <> 2 *) specialize (H3). (* cur_size_2 = Zlength output_l_2 = 2 *)
          rewrite Zlength_cons, Zlength_nil in H3. lia.
        - (* output_l_2 = [v; idx] *)
          simpl.
          assert (Hlt : Znth i input_l 0 < v).
          { specialize (H6 (eq_refl _)). simpl in H6. rewrite Zlength_cons, Zlength_nil in H6.
            apply Znth_zero in H6. exact H6. }
          rewrite (Z.ltb_lt (Znth i input_l 0) v) by exact Hlt.
          reflexivity. }
      rewrite Hpu.
      rewrite <- Hlenpre.
      apply (pluck_best_spec_update (sublist 0 i input_l) (Znth i input_l 0) output_l_2).
      exact H6_apply.
Qed.
