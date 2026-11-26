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
From SimpleC.EE.CAV.verify_20260722_06060113003_p136_largest_smallest_integers Require Import p136_largest_smallest_integers_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p136_largest_smallest_integers.
Local Open Scope sac.

Ltac dinapp H :=
  apply in_app_or in H; destruct H as [H | H];
  [ idtac | simpl in H; destruct H as [H | H]; [ idtac | contradiction ] ].

Ltac sublist_ext i l :=
  assert (Hext: sublist 0 (i + 1) l = sublist 0 i l ++ (Znth i l 0 :: nil)) by
  ( rewrite sublist_split with (lo := 0) (mid := i) (hi := i + 1); try lia;
    rewrite (sublist_single 0 i l); try lia; reflexivity ).

Ltac destruct_lsp :=
  match goal with
  | H: largest_smallest_prefix ?i ?l ?mn ?mp |- _ =>
      unfold largest_smallest_prefix in H;
      destruct H as [Hrange [Hlns Hsps]]
  end.


Lemma proof_of_p136_largest_smallest_integers_entail_wit_1 : p136_largest_smallest_integers_entail_wit_1.
Proof.
  pre_process. split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures.
    + dump_pre_spatial.
      unfold largest_smallest_prefix, largest_negative_state, smallest_positive_state.
      assert (Hs: sublist 0 0 input_l = @nil Z) by (unfold sublist; cbn; reflexivity).
      rewrite Hs. repeat split; try lia.
      { left. split; [reflexivity|]. intros x Hx. inversion Hx. }
      { left. split; [reflexivity|]. intros x Hx. inversion Hx. }
    + dump_pre_spatial. lia.
    + dump_pre_spatial. auto.
    + dump_pre_spatial. auto.
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_1 : p136_largest_smallest_integers_entail_wit_2_1.
Proof.
  pre_process. split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. destruct_lsp. unfold largest_smallest_prefix. sublist_ext i input_l.
      split; [lia|]. split.
      { rewrite Hext. unfold largest_negative_state in Hlns. destruct Hlns as [[Hmn0 Hnoneg] | [Hmnlt0 [Hinmn Hmaxneg]]].
        - left. split; [assumption|]. intros x Hxin. dinapp Hxin.
          + apply Hnoneg; assumption. + subst x. lia.
        - right. split; [assumption|]. split.
          + apply in_app_iff. left. exact Hinmn.
          + intros x Hxin Hxneg. dinapp Hxin.
            * apply Hmaxneg; assumption. * subst x. lia. }
      { rewrite Hext. unfold smallest_positive_state in Hsps.
        destruct Hsps as [[Hmp0 Hnopos] | [Hmpgt0 [Hinmp Hminpos]]].
        - right. split; [assumption|]. split.
          + apply in_app_iff. right. simpl. left. reflexivity.
          + intros x Hxin Hxpos. dinapp Hxin.
            * exfalso. apply (Hnopos x); assumption. * subst x. lia.
        - exfalso. lia. }
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. auto.
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_2 : p136_largest_smallest_integers_entail_wit_2_2.
Proof.
  pre_process. split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. destruct_lsp. unfold largest_smallest_prefix. sublist_ext i input_l.
      split; [lia|]. split.
      { rewrite Hext. unfold largest_negative_state in Hlns. destruct Hlns as [[Hmn0 Hnoneg] | [Hmnlt0 [Hinmn Hmaxneg]]].
        - left. split; [assumption|]. intros x Hxin. dinapp Hxin.
          + apply Hnoneg; assumption. + subst x. lia.
        - right. split; [assumption|]. split.
          + apply in_app_iff. left. exact Hinmn.
          + intros x Hxin Hxneg. dinapp Hxin.
            * apply Hmaxneg; assumption. * subst x. lia. }
      { rewrite Hext. unfold smallest_positive_state in Hsps.
        destruct Hsps as [[Hmp0 Hnopos] | [Hmpgt0 [Hinmp Hminpos]]].
        - exfalso. lia.
        - right. split; [assumption|]. split.
          + apply in_app_iff. right. simpl. left. reflexivity.
          + intros x Hxin Hxpos. dinapp Hxin.
            * assert (Hmle: minpos <= x) by (apply Hminpos; assumption). lia.
            * subst x. lia. }
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. auto.
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_3 : p136_largest_smallest_integers_entail_wit_2_3.
Proof.
  pre_process. split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. destruct_lsp. unfold largest_smallest_prefix. sublist_ext i input_l.
      split; [lia|]. split.
      { rewrite Hext. unfold largest_negative_state in Hlns.
        destruct Hlns as [[Hmn0 Hnoneg] | [Hmnlt0 [Hinmn Hmaxneg]]].
        - right. split; [lia|]. split.
          + apply in_app_iff. right. simpl. left. reflexivity.
          + intros x Hxin Hxneg. dinapp Hxin.
            * exfalso. apply (Hnoneg x); assumption. * subst x. lia.
        - exfalso. lia. }
      { rewrite Hext. unfold smallest_positive_state in Hsps. destruct Hsps as [[Hmp0 Hnopos] | [Hmpgt0 [Hinmp Hminpos]]].
        - left. split; [assumption|]. intros x Hxin. dinapp Hxin.
          + apply Hnopos; assumption. + subst x. lia.
        - right. split; [assumption|]. split.
          + apply in_app_iff. left. exact Hinmp.
          + intros x Hxin Hxpos. dinapp Hxin.
            * apply Hminpos; assumption. * subst x. lia. }
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. auto.
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_4 : p136_largest_smallest_integers_entail_wit_2_4.
Proof.
  pre_process. split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. destruct_lsp. unfold largest_smallest_prefix. sublist_ext i input_l.
      split; [lia|]. split.
      { rewrite Hext. unfold largest_negative_state in Hlns.
        destruct Hlns as [[Hmn0 Hnoneg] | [Hmnlt0 [Hinmn Hmaxneg]]].
        - exfalso. lia.
        - right. split; [lia|]. split.
          + apply in_app_iff. right. simpl. left. reflexivity.
          + intros x Hxin Hxneg. dinapp Hxin.
            * apply Hmaxneg in Hxneg; [|assumption]. lia.
            * subst x. lia. }
      { rewrite Hext. unfold smallest_positive_state in Hsps. destruct Hsps as [[Hmp0 Hnopos] | [Hmpgt0 [Hinmp Hminpos]]].
        - left. split; [assumption|]. intros x Hxin. dinapp Hxin.
          + apply Hnopos; assumption. + subst x. lia.
        - right. split; [assumption|]. split.
          + apply in_app_iff. left. exact Hinmp.
          + intros x Hxin Hxpos. dinapp Hxin.
            * apply Hminpos; assumption. * subst x. lia. }
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. auto.
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_5 : p136_largest_smallest_integers_entail_wit_2_5.
Proof.
  pre_process. split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. destruct_lsp. unfold largest_smallest_prefix. sublist_ext i input_l.
      split; [lia|]. split.
      { rewrite Hext. unfold largest_negative_state in Hlns. destruct Hlns as [[Hmn0 Hnoneg] | [Hmnlt0 [Hinmn Hmaxneg]]].
        - left. split; [assumption|]. intros x Hxin. dinapp Hxin.
          + apply Hnoneg; assumption. + subst x. lia.
        - right. split; [assumption|]. split.
          + apply in_app_iff. left. exact Hinmn.
          + intros x Hxin Hxneg. dinapp Hxin.
            * apply Hmaxneg; assumption. * subst x. lia. }
      { rewrite Hext. unfold smallest_positive_state in Hsps. destruct Hsps as [[Hmp0 Hnopos] | [Hmpgt0 [Hinmp Hminpos]]].
        - left. split; [assumption|]. intros x Hxin. dinapp Hxin.
          + apply Hnopos; assumption. + subst x. lia.
        - right. split; [assumption|]. split.
          + apply in_app_iff. left. exact Hinmp.
          + intros x Hxin Hxpos. dinapp Hxin.
            * apply Hminpos; assumption. * subst x. lia. }
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. auto.
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_6 : p136_largest_smallest_integers_entail_wit_2_6.
Proof.
  pre_process. split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. destruct_lsp. unfold largest_smallest_prefix. sublist_ext i input_l.
      split; [lia|]. split.
      { rewrite Hext. unfold largest_negative_state in Hlns.
        destruct Hlns as [[Hmn0 Hnoneg] | [Hmnlt0 [Hinmn Hmaxneg]]].
        - exfalso. lia.
        - right. split; [assumption|]. split.
          + apply in_app_iff. left. exact Hinmn.
          + intros x Hxin Hxneg. dinapp Hxin.
            * apply Hmaxneg; assumption. * subst x. lia. }
      { rewrite Hext. unfold smallest_positive_state in Hsps. destruct Hsps as [[Hmp0 Hnopos] | [Hmpgt0 [Hinmp Hminpos]]].
        - left. split; [assumption|]. intros x Hxin. dinapp Hxin.
          + apply Hnopos; assumption. + subst x. lia.
        - right. split; [assumption|]. split.
          + apply in_app_iff. left. exact Hinmp.
          + intros x Hxin Hxpos. dinapp Hxin.
            * apply Hminpos; assumption. * subst x. lia. }
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. auto.
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_7 : p136_largest_smallest_integers_entail_wit_2_7.
Proof.
  pre_process. split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. destruct_lsp. unfold largest_smallest_prefix. sublist_ext i input_l.
      split; [lia|]. split.
      { rewrite Hext. unfold largest_negative_state in Hlns. destruct Hlns as [[Hmn0 Hnoneg] | [Hmnlt0 [Hinmn Hmaxneg]]].
        - left. split; [assumption|]. intros x Hxin. dinapp Hxin.
          + apply Hnoneg; assumption. + subst x. lia.
        - right. split; [assumption|]. split.
          + apply in_app_iff. left. exact Hinmn.
          + intros x Hxin Hxneg. dinapp Hxin.
            * apply Hmaxneg; assumption. * subst x. lia. }
      { rewrite Hext. unfold smallest_positive_state in Hsps.
        destruct Hsps as [[Hmp0 Hnopos] | [Hmpgt0 [Hinmp Hminpos]]].
        - exfalso. lia.
        - right. split; [assumption|]. split.
          + apply in_app_iff. left. exact Hinmp.
          + intros x Hxin Hxpos. dinapp Hxin.
            * apply Hminpos; assumption. * subst x. lia. }
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. auto.
Qed.

Lemma proof_of_p136_largest_smallest_integers_return_wit_1 : p136_largest_smallest_integers_return_wit_1.
Proof.
  pre_process.
  Exists (maxneg :: minpos :: nil). Exists 2. Exists retval_2.
  split_pure_spatial.
  { cancel (IntArray.full lst_pre lst_size_pre input_l).
    cancel ((&( retval # "<anonymous struct>" ->ₛ "data") # Ptr |-> retval_2)).
    cancel ((&( retval # "<anonymous struct>" ->ₛ "size") # Int |-> 2)).
    unfold IntArray.full. cbn. entailer!. }
  split_pures.
  + dump_pre_spatial. assumption.
  + dump_pre_spatial. assumption.
  + dump_pre_spatial. reflexivity.
  + dump_pre_spatial. simpl. reflexivity.
  + dump_pre_spatial.
    assert (Hi: i = Zlength input_l) by lia.
    match goal with H: largest_smallest_prefix ?j ?l ?mn ?mp |- _ =>
      unfold largest_smallest_prefix in H; rewrite Hi in H; destruct H as [Hr [Ha Hb]] end.
    unfold problem_136_spec. exists maxneg, minpos.
      split; [reflexivity|]. split; [ | cbn; split ].
    { unfold largest_smallest_prefix.
      assert (Hsub: sublist 0 (Zlength input_l) input_l = input_l) by (apply sublist_self; reflexivity).
      rewrite Hsub in Ha. rewrite Hsub in Hb. rewrite Hsub.
      split; [lia|]. split; assumption. }
    { unfold is_largest_negative, neg_option_of_value.
      unfold largest_negative_state in Ha.
      assert (Hsub: sublist 0 (Zlength input_l) input_l = input_l) by (apply sublist_self; reflexivity).
      rewrite Hsub in Ha.
      destruct Ha as [[Hmn0 Hnoneg] | [Hmnlt0 [Hinmn Hmaxneg]]].
      - rewrite Hmn0. simpl. exact Hnoneg.
      - destruct (maxneg =? 0) eqn:Hbeq.
        + exfalso. apply Z.eqb_eq in Hbeq. lia.
        + simpl. split; [exact Hmnlt0|]. split; [exact Hinmn|].
          intros x Hxin Hxneg. apply Hmaxneg; assumption. }
    { unfold is_smallest_positive, pos_option_of_value.
      unfold smallest_positive_state in Hb.
      assert (Hsub: sublist 0 (Zlength input_l) input_l = input_l) by (apply sublist_self; reflexivity).
      rewrite Hsub in Hb.
      destruct Hb as [[Hmp0 Hnopos] | [Hmpgt0 [Hinmp Hminpos]]].
      - rewrite Hmp0. simpl. exact Hnopos.
      - destruct (minpos =? 0) eqn:Hbeq.
        + exfalso. apply Z.eqb_eq in Hbeq. lia.
        + simpl. split; [exact Hmpgt0|]. split; [exact Hinmp|].
          intros x Hxin Hxpos. apply Hminpos; assumption. }
Qed.
