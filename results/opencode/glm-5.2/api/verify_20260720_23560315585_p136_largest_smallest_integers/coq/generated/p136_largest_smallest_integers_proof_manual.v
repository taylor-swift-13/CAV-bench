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
From SimpleC.EE.CAV.verify_20260720_23560315585_p136_largest_smallest_integers Require Import p136_largest_smallest_integers_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p136_largest_smallest_integers.
Local Open Scope sac.

(* ===== sublist / Znth helpers ===== *)

Lemma Z_to_nat_Zlength : forall {A} (l : list A), Z.to_nat (Zlength l) = length l.
Proof. intros A l. rewrite Zlength_correct. apply Nat2Z.id. Qed.

Lemma sublist_0_firstn : forall {A} (n : Z) (l : list A),
  sublist 0 n l = firstn (Z.to_nat n) l.
Proof.
  intros A n l. unfold sublist.
  replace (Z.to_nat 0) with O by reflexivity.
  simpl. reflexivity.
Qed.

Lemma sublist_0_0 : forall {A} (l : list A), sublist 0 0 l = nil.
Proof. intros A l. rewrite sublist_0_firstn. apply firstn_O. Qed.

Lemma sublist_0_Zlength_id : forall {A} (l : list A), sublist 0 (Zlength l) l = l.
Proof.
  intros A l. rewrite sublist_0_firstn. rewrite Z_to_nat_Zlength.
  apply firstn_all.
Qed.

Lemma sublist_0_app_Zlength : forall {A} (l1 l2 : list A) (i : Z),
  0 <= i -> i = Zlength l1 -> sublist 0 i (l1 ++ l2) = l1.
Proof.
  intros A l1 l2 i Hi Hsub.
  rewrite sublist_0_firstn. rewrite Hsub. rewrite Z_to_nat_Zlength.
  rewrite firstn_app.
  rewrite firstn_all.
  replace (length l1 - length l1)%nat with O%nat by lia.
  rewrite firstn_O. rewrite app_nil_r. reflexivity.
Qed.

Lemma sublist_0_succ_app_cons : forall {A} (l1 : list A) (h : A) (t : list A) (i : Z),
  0 <= i -> i = Zlength l1 -> sublist 0 (i + 1) (l1 ++ h :: t) = l1 ++ (h :: nil).
Proof.
  intros A l1 h t i Hi Hsub.
  rewrite sublist_0_firstn.
  assert (Hn : Z.to_nat (i + 1) = S (length l1)).
  { rewrite Hsub.
    pose proof (Zlength_nonneg l1).
    rewrite Z2Nat.inj_add by lia.
    rewrite Z_to_nat_Zlength.
    replace (Z.to_nat 1) with 1%nat by reflexivity. lia. }
  rewrite Hn.
  rewrite firstn_app.
  assert (Hf1 : firstn (S (length l1)) l1 = l1) by (apply firstn_all2; lia).
  rewrite Hf1.
  replace (S (length l1) - length l1)%nat with 1%nat by lia.
  simpl. reflexivity.
Qed.

Lemma Znth_Zlength_app_cons : forall (l1 : list Z) (h : Z) (t : list Z) (i : Z),
  0 <= i -> i = Zlength l1 -> Znth i (l1 ++ h :: t) 0 = h.
Proof.
  intros l1 h t i Hi Hsub.
  unfold Znth. rewrite Hsub. rewrite Z_to_nat_Zlength.
  rewrite app_nth2 by lia.
  replace (length l1 - length l1)%nat with O%nat by lia.
  simpl. reflexivity.
Qed.

(* ===== largest_negative_state extension lemmas ===== *)

Lemma lns_extend_nonneg : forall (l : list Z) (maxneg x : Z),
  largest_negative_state l maxneg ->
  x >= 0 ->
  largest_negative_state (l ++ (x :: nil)) maxneg.
Proof.
  intros l maxneg x Hlns Hx.
  destruct Hlns as [[Hmax Hneg] | [Hmax [Hmaxin Hneg]]].
  - left. split; [exact Hmax |].
    intros y Hy. apply in_app_or in Hy. destruct Hy as [Hy | Hy].
    + exact (Hneg y Hy).
    + simpl in Hy. destruct Hy as [Hy | [ ]]. subst y. lia.
  - right. split; [exact Hmax |]. split.
    + apply in_or_app. left. exact Hmaxin.
    + intros y Hy. apply in_app_or in Hy. destruct Hy as [Hy | Hy].
      * exact (Hneg y Hy).
      * simpl in Hy. destruct Hy as [Hy | [ ]]. subst y. lia.
Qed.

Lemma lns_extend_neg_le : forall (l : list Z) (maxneg x : Z),
  largest_negative_state l maxneg ->
  x < 0 -> maxneg <> 0 -> x <= maxneg ->
  largest_negative_state (l ++ (x :: nil)) maxneg.
Proof.
  intros l maxneg x Hlns Hx Hmaxne Hlex.
  destruct Hlns as [[Hmax Hneg] | [Hmax [Hmaxin Hneg]]].
  - exfalso. apply Hmaxne. exact Hmax.
  - right. split; [exact Hmax |]. split.
    + apply in_or_app. left. exact Hmaxin.
    + intros y Hy. apply in_app_or in Hy. destruct Hy as [Hy | Hy].
      * exact (Hneg y Hy).
      * simpl in Hy. destruct Hy as [Hy | [ ]]. subst y. lia.
Qed.

Lemma lns_extend_update_zero : forall (l : list Z) (x : Z),
  largest_negative_state l 0 ->
  x < 0 ->
  largest_negative_state (l ++ (x :: nil)) x.
Proof.
  intros l x Hlns Hx.
  destruct Hlns as [[Hmax Hneg] | [Hmax [_ _]]].
  - right. split; [exact Hx |]. split.
    + apply in_or_app. right. simpl. left. reflexivity.
    + intros y Hy Hy0. apply in_app_or in Hy. destruct Hy as [Hy | Hy].
      * exfalso. apply (Hneg y Hy). exact Hy0.
      * simpl in Hy. destruct Hy as [Hy | [ ]]. subst y. lia.
  - exfalso. lia.
Qed.

Lemma lns_extend_update_gt : forall (l : list Z) (maxneg x : Z),
  largest_negative_state l maxneg ->
  x < 0 -> maxneg <> 0 -> x > maxneg ->
  largest_negative_state (l ++ (x :: nil)) x.
Proof.
  intros l maxneg x Hlns Hx Hmaxne Hxgt.
  destruct Hlns as [[Hmax Hneg] | [Hmax [Hmaxin Hneg]]].
  - exfalso. apply Hmaxne. exact Hmax.
  - right. split; [exact Hx |]. split.
    + apply in_or_app. right. simpl. left. reflexivity.
    + intros y Hy. apply in_app_or in Hy. destruct Hy as [Hy | Hy].
      * specialize (Hneg y Hy). lia.
      * simpl in Hy. destruct Hy as [Hy | [ ]]. subst y. lia.
Qed.

(* ===== smallest_positive_state extension lemmas ===== *)

Lemma sps_extend_nonpos : forall (l : list Z) (minpos x : Z),
  smallest_positive_state l minpos ->
  x <= 0 ->
  smallest_positive_state (l ++ (x :: nil)) minpos.
Proof.
  intros l minpos x Hsps Hx.
  destruct Hsps as [[Hmin Hpos] | [Hmin [Hminin Hpos]]].
  - left. split; [exact Hmin |].
    intros y Hy. apply in_app_or in Hy. destruct Hy as [Hy | Hy].
    + exact (Hpos y Hy).
    + simpl in Hy. destruct Hy as [Hy | [ ]]. subst y. lia.
  - right. split; [exact Hmin |]. split.
    + apply in_or_app. left. exact Hminin.
    + intros y Hy. apply in_app_or in Hy. destruct Hy as [Hy | Hy].
      * exact (Hpos y Hy).
      * simpl in Hy. destruct Hy as [Hy | [ ]]. subst y. lia.
Qed.

Lemma sps_extend_pos_ge : forall (l : list Z) (minpos x : Z),
  smallest_positive_state l minpos ->
  x > 0 -> minpos <> 0 -> x >= minpos ->
  smallest_positive_state (l ++ (x :: nil)) minpos.
Proof.
  intros l minpos x Hsps Hx Hminne Hxge.
  destruct Hsps as [[Hmin Hpos] | [Hmin [Hminin Hpos]]].
  - exfalso. apply Hminne. exact Hmin.
  - right. split; [exact Hmin |]. split.
    + apply in_or_app. left. exact Hminin.
    + intros y Hy. apply in_app_or in Hy. destruct Hy as [Hy | Hy].
      * exact (Hpos y Hy).
      * simpl in Hy. destruct Hy as [Hy | [ ]]. subst y. lia.
Qed.

Lemma sps_extend_update_zero : forall (l : list Z) (x : Z),
  smallest_positive_state l 0 ->
  x > 0 ->
  smallest_positive_state (l ++ (x :: nil)) x.
Proof.
  intros l x Hsps Hx.
  destruct Hsps as [[Hmin Hpos] | [Hmin [_ _]]].
  - right. split; [exact Hx |]. split.
    + apply in_or_app. right. simpl. left. reflexivity.
    + intros y Hy Hy0. apply in_app_or in Hy. destruct Hy as [Hy | Hy].
      * exfalso. apply (Hpos y Hy). exact Hy0.
      * simpl in Hy. destruct Hy as [Hy | [ ]]. subst y. lia.
  - exfalso. lia.
Qed.

Lemma sps_extend_update_lt : forall (l : list Z) (minpos x : Z),
  smallest_positive_state l minpos ->
  x > 0 -> minpos <> 0 -> x < minpos ->
  smallest_positive_state (l ++ (x :: nil)) x.
Proof.
  intros l minpos x Hsps Hx Hminne Hxlt.
  destruct Hsps as [[Hmin Hpos] | [Hmin [Hminin Hpos]]].
  - exfalso. apply Hminne. exact Hmin.
  - right. split; [exact Hx |]. split.
    + apply in_or_app. right. simpl. left. reflexivity.
    + intros y Hy. apply in_app_or in Hy. destruct Hy as [Hy | Hy].
      * specialize (Hpos y Hy). lia.
      * simpl in Hy. destruct Hy as [Hy | [ ]]. subst y. lia.
Qed.

(* ===== state to option-spec (for return) ===== *)

Lemma lns_to_is_largest_negative : forall (l : list Z) (maxneg : Z),
  largest_negative_state l maxneg ->
  is_largest_negative l (neg_option_of_value maxneg).
Proof.
  intros l maxneg Hlns.
  unfold neg_option_of_value.
  destruct (maxneg =? 0) eqn:Heq.
  - apply Z.eqb_eq in Heq. subst maxneg.
    destruct Hlns as [[Hmax Hneg] | [Hmax [_ _]]].
    + exact Hneg.
    + lia.
  - apply Z.eqb_neq in Heq.
    destruct Hlns as [[Hmax _ ] | [Hmax [Hmaxin Hneg]]].
    + exfalso. apply Heq. exact Hmax.
    + split; [exact Hmax |]. split; [exact Hmaxin |]. exact Hneg.
Qed.

Lemma sps_to_is_smallest_positive : forall (l : list Z) (minpos : Z),
  smallest_positive_state l minpos ->
  is_smallest_positive l (pos_option_of_value minpos).
Proof.
  intros l minpos Hsps.
  unfold pos_option_of_value.
  destruct (minpos =? 0) eqn:Heq.
  - apply Z.eqb_eq in Heq. subst minpos.
    destruct Hsps as [[Hmin Hpos] | [Hmin [_ _]]].
    + exact Hpos.
    + lia.
  - apply Z.eqb_neq in Heq.
    destruct Hsps as [[Hmin _ ] | [Hmin [Hminin Hpos]]].
    + exfalso. apply Heq. exact Hmin.
    + split; [exact Hmin |]. split; [exact Hminin |]. exact Hpos.
Qed.

(* ===== witness: init ===== *)

Lemma proof_of_p136_largest_smallest_integers_entail_wit_1 : p136_largest_smallest_integers_entail_wit_1.
Proof.
  pre_process.
  Exists nil. Exists input_l.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. rewrite app_nil_l. reflexivity.
    + dump_pre_spatial. rewrite Zlength_nil. reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. pose proof (Zlength_nonneg input_l).
      unfold largest_smallest_prefix.
      repeat split; try lia.
      * rewrite sublist_0_0. unfold largest_negative_state. left. split; [reflexivity |].
        intros y Hy. inversion Hy.
      * rewrite sublist_0_0. unfold smallest_positive_state. left. split; [reflexivity |].
        intros y Hy. inversion Hy.
Qed.

(* ===== witness: step - minpos update from 0 (wit_2_1) ===== *)

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_1 : p136_largest_smallest_integers_entail_wit_2_1.
Proof.
  pre_process.
  match goal with
  | Hlt : i < lst_size_pre, Happ : input_l = l1_2 ++ l2_2, Hzi : i = Zlength l1_2,
    Hge : 0 <= i, Hlei : i <= lst_size_pre, Hlen : lst_size_pre = Zlength input_l,
    Hpre : largest_smallest_prefix i input_l maxneg minpos |- _ =>
    rename Hlt into HIlt; rename Happ into HIapp; rename Hzi into HIzi;
    rename Hge into HIge; rename Hlei into HIlei; rename Hlen into HIlen;
    rename Hpre into HIpre
  end.
  assert (Hkey : i < Zlength (l1_2 ++ l2_2)) by (rewrite <- HIapp; rewrite <- HIlen; exact HIlt).
  rewrite Zlength_app in Hkey. rewrite HIzi in Hkey.
  destruct l2_2 as [| h t].
  { exfalso. rewrite Zlength_nil in Hkey. lia. }
  assert (Hz : Znth i input_l 0 = h) by (rewrite HIapp; apply (Znth_Zlength_app_cons l1_2 h t i HIge HIzi)).
  rewrite Hz in H0, H1. subst minpos.
  Exists (l1_2 ++ (h :: nil)). Exists t.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. rewrite <- app_assoc. simpl. exact HIapp.
    + dump_pre_spatial. rewrite Zlength_app_cons. rewrite HIzi. reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact HIlen.
    + dump_pre_spatial. rewrite Hz.
      unfold largest_smallest_prefix in HIpre.
      destruct HIpre as [HIa [HIneg HIpos]].
      rewrite HIapp in HIneg. rewrite (sublist_0_app_Zlength l1_2 (h :: t) i HIge HIzi) in HIneg.
      rewrite HIapp in HIpos. rewrite (sublist_0_app_Zlength l1_2 (h :: t) i HIge HIzi) in HIpos.
      unfold largest_smallest_prefix.
      pose proof (Zlength_nonneg input_l).
      repeat split; try lia.
      * rewrite HIapp. rewrite (sublist_0_succ_app_cons l1_2 h t i HIge HIzi).
        apply (lns_extend_nonneg l1_2 maxneg h HIneg H1).
      * rewrite HIapp. rewrite (sublist_0_succ_app_cons l1_2 h t i HIge HIzi).
        apply (sps_extend_update_zero l1_2 h HIpos H0).
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_2 : p136_largest_smallest_integers_entail_wit_2_2.
Proof.
  pre_process.
  match goal with
  | Hlt : i < lst_size_pre, Happ : input_l = l1_2 ++ l2_2, Hzi : i = Zlength l1_2,
    Hge : 0 <= i, Hlei : i <= lst_size_pre, Hlen : lst_size_pre = Zlength input_l,
    Hpre : largest_smallest_prefix i input_l maxneg minpos |- _ =>
    rename Hlt into HIlt; rename Happ into HIapp; rename Hzi into HIzi;
    rename Hge into HIge; rename Hlei into HIlei; rename Hlen into HIlen;
    rename Hpre into HIpre
  end.
  assert (Hkey : i < Zlength (l1_2 ++ l2_2)) by (rewrite <- HIapp; rewrite <- HIlen; exact HIlt).
  rewrite Zlength_app in Hkey. rewrite HIzi in Hkey.
  destruct l2_2 as [| h t].
  { exfalso. rewrite Zlength_nil in Hkey. lia. }
  assert (Hz : Znth i input_l 0 = h) by (rewrite HIapp; apply (Znth_Zlength_app_cons l1_2 h t i HIge HIzi)).
  rewrite Hz in H, H1, H2.
  Exists (l1_2 ++ (h :: nil)). Exists t.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. rewrite <- app_assoc. simpl. exact HIapp.
    + dump_pre_spatial. rewrite Zlength_app_cons. rewrite HIzi. reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact HIlen.
    + dump_pre_spatial. rewrite Hz.
      unfold largest_smallest_prefix in HIpre.
      destruct HIpre as [HIa [HIneg HIpos]].
      rewrite HIapp in HIneg. rewrite (sublist_0_app_Zlength l1_2 (h :: t) i HIge HIzi) in HIneg.
      rewrite HIapp in HIpos. rewrite (sublist_0_app_Zlength l1_2 (h :: t) i HIge HIzi) in HIpos.
      unfold largest_smallest_prefix.
      pose proof (Zlength_nonneg input_l).
      repeat split; try lia.
      * rewrite HIapp. rewrite (sublist_0_succ_app_cons l1_2 h t i HIge HIzi).
        apply (lns_extend_nonneg l1_2 maxneg h HIneg H2).
      * rewrite HIapp. rewrite (sublist_0_succ_app_cons l1_2 h t i HIge HIzi).
        apply (sps_extend_update_lt l1_2 minpos h HIpos H1 H0 H).
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_3 : p136_largest_smallest_integers_entail_wit_2_3.
Proof.
  pre_process.
  match goal with
  | Hlt : i < lst_size_pre, Happ : input_l = l1_2 ++ l2_2, Hzi : i = Zlength l1_2,
    Hge : 0 <= i, Hlei : i <= lst_size_pre, Hlen : lst_size_pre = Zlength input_l,
    Hpre : largest_smallest_prefix i input_l maxneg minpos |- _ =>
    rename Hlt into HIlt; rename Happ into HIapp; rename Hzi into HIzi;
    rename Hge into HIge; rename Hlei into HIlei; rename Hlen into HIlen;
    rename Hpre into HIpre
  end.
  assert (Hkey : i < Zlength (l1_2 ++ l2_2)) by (rewrite <- HIapp; rewrite <- HIlen; exact HIlt).
  rewrite Zlength_app in Hkey. rewrite HIzi in Hkey.
  destruct l2_2 as [| h t].
  { exfalso. rewrite Zlength_nil in Hkey. lia. }
  assert (Hz : Znth i input_l 0 = h) by (rewrite HIapp; apply (Znth_Zlength_app_cons l1_2 h t i HIge HIzi)).
  rewrite Hz in H, H1. subst maxneg.
  Exists (l1_2 ++ (h :: nil)). Exists t.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. rewrite <- app_assoc. simpl. exact HIapp.
    + dump_pre_spatial. rewrite Zlength_app_cons. rewrite HIzi. reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact HIlen.
    + dump_pre_spatial. rewrite Hz.
      unfold largest_smallest_prefix in HIpre.
      destruct HIpre as [HIa [HIneg HIpos]].
      rewrite HIapp in HIneg. rewrite (sublist_0_app_Zlength l1_2 (h :: t) i HIge HIzi) in HIneg.
      rewrite HIapp in HIpos. rewrite (sublist_0_app_Zlength l1_2 (h :: t) i HIge HIzi) in HIpos.
      unfold largest_smallest_prefix.
      pose proof (Zlength_nonneg input_l).
      repeat split; try lia.
      * rewrite HIapp. rewrite (sublist_0_succ_app_cons l1_2 h t i HIge HIzi).
        apply (lns_extend_update_zero l1_2 h HIneg H1).
      * rewrite HIapp. rewrite (sublist_0_succ_app_cons l1_2 h t i HIge HIzi).
        apply (sps_extend_nonpos l1_2 minpos h HIpos H).
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_4 : p136_largest_smallest_integers_entail_wit_2_4.
Proof.
  pre_process.
  match goal with
  | Hlt : i < lst_size_pre, Happ : input_l = l1_2 ++ l2_2, Hzi : i = Zlength l1_2,
    Hge : 0 <= i, Hlei : i <= lst_size_pre, Hlen : lst_size_pre = Zlength input_l,
    Hpre : largest_smallest_prefix i input_l maxneg minpos |- _ =>
    rename Hlt into HIlt; rename Happ into HIapp; rename Hzi into HIzi;
    rename Hge into HIge; rename Hlei into HIlei; rename Hlen into HIlen;
    rename Hpre into HIpre
  end.
  assert (Hkey : i < Zlength (l1_2 ++ l2_2)) by (rewrite <- HIapp; rewrite <- HIlen; exact HIlt).
  rewrite Zlength_app in Hkey. rewrite HIzi in Hkey.
  destruct l2_2 as [| h t].
  { exfalso. rewrite Zlength_nil in Hkey. lia. }
  assert (Hz : Znth i input_l 0 = h) by (rewrite HIapp; apply (Znth_Zlength_app_cons l1_2 h t i HIge HIzi)).
  rewrite Hz in H, H0, H2.
  Exists (l1_2 ++ (h :: nil)). Exists t.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. rewrite <- app_assoc. simpl. exact HIapp.
    + dump_pre_spatial. rewrite Zlength_app_cons. rewrite HIzi. reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact HIlen.
    + dump_pre_spatial. rewrite Hz.
      unfold largest_smallest_prefix in HIpre.
      destruct HIpre as [HIa [HIneg HIpos]].
      rewrite HIapp in HIneg. rewrite (sublist_0_app_Zlength l1_2 (h :: t) i HIge HIzi) in HIneg.
      rewrite HIapp in HIpos. rewrite (sublist_0_app_Zlength l1_2 (h :: t) i HIge HIzi) in HIpos.
      unfold largest_smallest_prefix.
      pose proof (Zlength_nonneg input_l).
      repeat split; try lia.
      * rewrite HIapp. rewrite (sublist_0_succ_app_cons l1_2 h t i HIge HIzi).
        apply (lns_extend_update_gt l1_2 maxneg h HIneg H2 H1 H0).
      * rewrite HIapp. rewrite (sublist_0_succ_app_cons l1_2 h t i HIge HIzi).
        apply (sps_extend_nonpos l1_2 minpos h HIpos H).
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_5 : p136_largest_smallest_integers_entail_wit_2_5.
Proof.
  pre_process.
  match goal with
  | Hlt : i < lst_size_pre, Happ : input_l = l1_2 ++ l2_2, Hzi : i = Zlength l1_2,
    Hge : 0 <= i, Hlei : i <= lst_size_pre, Hlen : lst_size_pre = Zlength input_l,
    Hpre : largest_smallest_prefix i input_l maxneg minpos |- _ =>
    rename Hlt into HIlt; rename Happ into HIapp; rename Hzi into HIzi;
    rename Hge into HIge; rename Hlei into HIlei; rename Hlen into HIlen;
    rename Hpre into HIpre
  end.
  assert (Hkey : i < Zlength (l1_2 ++ l2_2)) by (rewrite <- HIapp; rewrite <- HIlen; exact HIlt).
  rewrite Zlength_app in Hkey. rewrite HIzi in Hkey.
  destruct l2_2 as [| h t].
  { exfalso. rewrite Zlength_nil in Hkey. lia. }
  assert (Hz : Znth i input_l 0 = h) by (rewrite HIapp; apply (Znth_Zlength_app_cons l1_2 h t i HIge HIzi)).
  rewrite Hz in H, H0.
  Exists (l1_2 ++ (h :: nil)). Exists t.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. rewrite <- app_assoc. simpl. exact HIapp.
    + dump_pre_spatial. rewrite Zlength_app_cons. rewrite HIzi. reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact HIlen.
    + dump_pre_spatial. unfold largest_smallest_prefix in HIpre.
      destruct HIpre as [HIa [HIneg HIpos]].
      rewrite HIapp in HIneg. rewrite (sublist_0_app_Zlength l1_2 (h :: t) i HIge HIzi) in HIneg.
      rewrite HIapp in HIpos. rewrite (sublist_0_app_Zlength l1_2 (h :: t) i HIge HIzi) in HIpos.
      unfold largest_smallest_prefix.
      pose proof (Zlength_nonneg input_l).
      repeat split; try lia.
      * rewrite HIapp. rewrite (sublist_0_succ_app_cons l1_2 h t i HIge HIzi).
        apply (lns_extend_nonneg l1_2 maxneg h HIneg H0).
      * rewrite HIapp. rewrite (sublist_0_succ_app_cons l1_2 h t i HIge HIzi).
        apply (sps_extend_nonpos l1_2 minpos h HIpos H).
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_6 : p136_largest_smallest_integers_entail_wit_2_6.
Proof.
  pre_process.
  match goal with
  | Hlt : i < lst_size_pre, Happ : input_l = l1_2 ++ l2_2, Hzi : i = Zlength l1_2,
    Hge : 0 <= i, Hlei : i <= lst_size_pre, Hlen : lst_size_pre = Zlength input_l,
    Hpre : largest_smallest_prefix i input_l maxneg minpos |- _ =>
    rename Hlt into HIlt; rename Happ into HIapp; rename Hzi into HIzi;
    rename Hge into HIge; rename Hlei into HIlei; rename Hlen into HIlen;
    rename Hpre into HIpre
  end.
  assert (Hkey : i < Zlength (l1_2 ++ l2_2)) by (rewrite <- HIapp; rewrite <- HIlen; exact HIlt).
  rewrite Zlength_app in Hkey. rewrite HIzi in Hkey.
  destruct l2_2 as [| h t].
  { exfalso. rewrite Zlength_nil in Hkey. lia. }
  assert (Hz : Znth i input_l 0 = h) by (rewrite HIapp; apply (Znth_Zlength_app_cons l1_2 h t i HIge HIzi)).
  rewrite Hz in H, H0, H2.
  Exists (l1_2 ++ (h :: nil)). Exists t.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. rewrite <- app_assoc. simpl. exact HIapp.
    + dump_pre_spatial. rewrite Zlength_app_cons. rewrite HIzi. reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact HIlen.
    + dump_pre_spatial. unfold largest_smallest_prefix in HIpre.
      destruct HIpre as [HIa [HIneg HIpos]].
      rewrite HIapp in HIneg. rewrite (sublist_0_app_Zlength l1_2 (h :: t) i HIge HIzi) in HIneg.
      rewrite HIapp in HIpos. rewrite (sublist_0_app_Zlength l1_2 (h :: t) i HIge HIzi) in HIpos.
      unfold largest_smallest_prefix.
      pose proof (Zlength_nonneg input_l).
      repeat split; try lia.
      * rewrite HIapp. rewrite (sublist_0_succ_app_cons l1_2 h t i HIge HIzi).
        apply (lns_extend_neg_le l1_2 maxneg h HIneg H2 H1 H0).
      * rewrite HIapp. rewrite (sublist_0_succ_app_cons l1_2 h t i HIge HIzi).
        apply (sps_extend_nonpos l1_2 minpos h HIpos H).
Qed.

Lemma proof_of_p136_largest_smallest_integers_entail_wit_2_7 : p136_largest_smallest_integers_entail_wit_2_7.
Proof.
  pre_process.
  match goal with
  | Hlt : i < lst_size_pre, Happ : input_l = l1_2 ++ l2_2, Hzi : i = Zlength l1_2,
    Hge : 0 <= i, Hlei : i <= lst_size_pre, Hlen : lst_size_pre = Zlength input_l,
    Hpre : largest_smallest_prefix i input_l maxneg minpos |- _ =>
    rename Hlt into HIlt; rename Happ into HIapp; rename Hzi into HIzi;
    rename Hge into HIge; rename Hlei into HIlei; rename Hlen into HIlen;
    rename Hpre into HIpre
  end.
  assert (Hkey : i < Zlength (l1_2 ++ l2_2)) by (rewrite <- HIapp; rewrite <- HIlen; exact HIlt).
  rewrite Zlength_app in Hkey. rewrite HIzi in Hkey.
  destruct l2_2 as [| h t].
  { exfalso. rewrite Zlength_nil in Hkey. lia. }
  assert (Hz : Znth i input_l 0 = h) by (rewrite HIapp; apply (Znth_Zlength_app_cons l1_2 h t i HIge HIzi)).
  rewrite Hz in H, H1, H2.
  Exists (l1_2 ++ (h :: nil)). Exists t.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. rewrite <- app_assoc. simpl. exact HIapp.
    + dump_pre_spatial. rewrite Zlength_app_cons. rewrite HIzi. reflexivity.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact HIlen.
    + dump_pre_spatial. unfold largest_smallest_prefix in HIpre.
      destruct HIpre as [HIa [HIneg HIpos]].
      rewrite HIapp in HIneg. rewrite (sublist_0_app_Zlength l1_2 (h :: t) i HIge HIzi) in HIneg.
      rewrite HIapp in HIpos. rewrite (sublist_0_app_Zlength l1_2 (h :: t) i HIge HIzi) in HIpos.
      unfold largest_smallest_prefix.
      pose proof (Zlength_nonneg input_l).
      repeat split; try lia.
      * rewrite HIapp. rewrite (sublist_0_succ_app_cons l1_2 h t i HIge HIzi).
        apply (lns_extend_nonneg l1_2 maxneg h HIneg H2).
      * rewrite HIapp. rewrite (sublist_0_succ_app_cons l1_2 h t i HIge HIzi).
        apply (sps_extend_pos_ge l1_2 minpos h HIpos H1 H0 H).
Qed.

(* ===== witness: return ===== *)

Lemma proof_of_p136_largest_smallest_integers_return_wit_1 : p136_largest_smallest_integers_return_wit_1.
Proof.
  pre_process.
  assert (Hieq : i = Zlength input_l) by lia.
  Exists (maxneg :: minpos :: nil). Exists 2. Exists retval_2.
  split_pure_spatial.
  - cancel (IntArray.full lst_pre lst_size_pre input_l).
    cancel ((&(retval # "<anonymous struct>" ->ₛ "data")) # Ptr |-> retval_2).
    cancel ((&(retval # "<anonymous struct>" ->ₛ "size")) # Int |-> 2).
    sep_apply (IntArray.seg_single retval_2 0 maxneg).
    sep_apply (IntArray.seg_single retval_2 1 minpos).
    replace (0 + 1) with 1 by lia.
    replace (1 + 1) with 2 by lia.
    sep_apply (IntArray.seg_merge_to_seg retval_2 0 1 2 (maxneg :: nil) (minpos :: nil)); try lia.
    sep_apply (IntArray.seg_to_full retval_2 0 2 (maxneg :: minpos :: nil)).
    replace (retval_2 + 0 * sizeof (INT)) with retval_2 by (rewrite Z.mul_0_l, Z.add_0_r; reflexivity).
    replace (2 - 0) with 2 by lia.
    cancel (IntArray.full retval_2 2 (maxneg :: minpos :: nil)).
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. rewrite Zlength_correct. simpl. reflexivity.
    + dump_pre_spatial. unfold problem_136_spec.
      exists maxneg, minpos. split; [reflexivity |]. split.
      * rewrite <- Hieq. exact H7.
      * simpl.
        unfold largest_smallest_prefix in H7.
        destruct H7 as [H7a [H7b H7c]].
        rewrite Hieq in H7b. rewrite sublist_0_Zlength_id in H7b.
        rewrite Hieq in H7c. rewrite sublist_0_Zlength_id in H7c.
        split.
        { apply (lns_to_is_largest_negative input_l maxneg H7b). }
        { apply (sps_to_is_smallest_positive input_l minpos H7c). }
Qed.
