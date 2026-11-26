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
From SimpleC.EE.CAV.verify_20260711_22491925602_p016_count_distinct_characters Require Import p016_count_distinct_characters_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p016_count_distinct_characters.
Local Open Scope sac.

(* ===================== helper lemmas ===================== *)

Lemma lower_upper : forall x, 65 <= x <= 90 -> lower x = x + 32.
Proof.
  intros x H. unfold lower, is_upper_zb.
  destruct (Z.leb 65 x) eqn:E1; destruct (Z.leb x 90) eqn:E2; simpl; try reflexivity.
  - apply Z.leb_gt in E2. lia.
  - apply Z.leb_gt in E1. lia.
  - apply Z.leb_gt in E1. lia.
Qed.

Lemma lower_low : forall x, x < 65 -> lower x = x.
Proof.
  intros x H. unfold lower, is_upper_zb.
  destruct (Z.leb 65 x) eqn:E1; simpl; try reflexivity.
  apply Z.leb_le in E1. lia.
Qed.

Lemma lower_high : forall x, x > 90 -> lower x = x.
Proof.
  intros x H. unfold lower, is_upper_zb.
  destruct (Z.leb 65 x) eqn:E1; destruct (Z.leb x 90) eqn:E2; simpl; try reflexivity.
  apply Z.leb_le in E2. lia.
Qed.

Lemma mem_zb_true_iff_In : forall x l, mem_zb x l = true <-> In x l.
Proof.
  intros x l. induction l as [ | y ys IH ]; simpl.
  - split; [discriminate | contradiction].
  - destruct (Z.eqb x y) eqn:E.
    + apply Z.eqb_eq in E. subst y. split; auto.
    + apply Z.eqb_neq in E. rewrite IH. split.
      * intro H. right. exact H.
      * intros [H | H]; [ lia | exact H ].
Qed.

Lemma In_add_unique : forall y w seen,
  In y (add_unique w seen) <-> y = w \/ In y seen.
Proof.
  intros y w seen. unfold add_unique.
  destruct (mem_zb w seen) eqn:E.
  - apply mem_zb_true_iff_In in E. split.
    + intro H. right. exact H.
    + intros [H | H]; [ subst; exact E | exact H ].
  - simpl. split.
    + intros [H | H]; [ left; symmetry; exact H | right; exact H ].
    + intros [H | H]; [ left; symmetry; exact H | right; exact H ].
Qed.

Lemma collect_lower_In : forall xs seen y,
  In y (collect_lower seen xs) <-> In y seen \/ (exists x, In x xs /\ y = lower x).
Proof.
  induction xs as [ | a xs IH ]; intros seen y; simpl.
  - split.
    + intro H. left. exact H.
    + intros [H | [x [Hx _]]]; [ exact H | contradiction ].
  - rewrite IH. rewrite In_add_unique. split.
    + intros [[H | H] | [x [Hx Hy]]].
      * right. exists a. split; [ left; reflexivity | exact H ].
      * left. exact H.
      * right. exists x. split; [ right; exact Hx | exact Hy ].
    + intros [H | [x [[Hx | Hx] Hy]]].
      * left. right. exact H.
      * left. left. subst a. exact Hy.
      * right. exists x. split; [ exact Hx | exact Hy ].
Qed.

Lemma collect_lower_snoc : forall xs x seen,
  collect_lower seen ((xs ++ (x :: nil))%list) = add_unique (lower x) (collect_lower seen xs).
Proof.
  induction xs as [ | a xs IH ]; intros x seen; simpl.
  - reflexivity.
  - rewrite IH. reflexivity.
Qed.

Lemma length_add_unique_true : forall w seen,
  mem_zb w seen = true -> length (add_unique w seen) = length seen.
Proof.
  intros w seen H. unfold add_unique. rewrite H. reflexivity.
Qed.

Lemma length_add_unique_false : forall w seen,
  mem_zb w seen = false -> length (add_unique w seen) = S (length seen).
Proof.
  intros w seen H. unfold add_unique. rewrite H. simpl. reflexivity.
Qed.

Lemma In_sublist0_iff : forall (i: Z) (l: list Z) (x: Z),
  0 <= i <= Zlength l ->
  (In x (sublist 0 i l) <-> exists k, 0 <= k < i /\ Znth k l 0 = x).
Proof.
  intros i l x Hi.
  assert (Hlen: Zlength (sublist 0 i l) = i) by (apply Zlength_sublist0; lia).
  assert (Hlen': length (sublist 0 i l) = Z.to_nat i).
  { rewrite Zlength_correct in Hlen. lia. }
  split.
  - intro Hin. apply (In_nth (sublist 0 i l) x 0) in Hin.
    destruct Hin as [n [Hn Hnth]].
    rewrite Hlen' in Hn.
    exists (Z.of_nat n). split.
    + lia.
    + assert (Htmp: Znth (Z.of_nat n) (sublist 0 i l) 0 = Znth (Z.of_nat n) l 0)
        by (apply Znth_sublist0; lia).
      unfold Znth in *. rewrite Nat2Z.id in *.
      rewrite <- Htmp. exact Hnth.
  - intros [k [Hk Hx]].
    rewrite <- Hx.
    assert (Htmp: Znth k (sublist 0 i l) 0 = Znth k l 0)
      by (apply Znth_sublist0; lia).
    rewrite <- Htmp.
    unfold Znth. apply nth_In.
    rewrite Hlen'. lia.
Qed.

Lemma sublist0_snoc : forall (i: Z) (l: list Z),
  0 <= i < Zlength l ->
  sublist 0 (i+1) l = (sublist 0 i l ++ (Znth i l 0 :: nil))%list.
Proof.
  intros i l Hi.
  rewrite (sublist_split 0 (i+1) i l) by lia.
  f_equal.
  apply (sublist_single 0 i l). lia.
Qed.

Lemma mem_lower_sublist_iff : forall (l: list Z) (i: Z),
  0 <= i <= Zlength l ->
  (mem_zb (lower (Znth i l 0)) (collect_lower nil (sublist 0 i l)) = true
   <-> exists k, 0 <= k < i /\ lower (Znth k l 0) = lower (Znth i l 0)).
Proof.
  intros l i Hi.
  rewrite mem_zb_true_iff_In.
  rewrite collect_lower_In.
  split.
  - intros [H | [x [Hx Hy]]].
    + simpl in H. contradiction.
    + apply (In_sublist0_iff i l x Hi) in Hx.
      destruct Hx as [k [Hk Hkx]].
      exists k. split; [ exact Hk | ]. subst x. symmetry. exact Hy.
  - intros [k [Hk Hkeq]].
    right. exists (Znth k l 0). split.
    + apply (In_sublist0_iff i l (Znth k l 0) Hi).
      exists k. split; [ exact Hk | reflexivity ].
    + symmetry. exact Hkeq.
Qed.

Lemma count_step_fresh : forall (l: list Z) (i: Z),
  0 <= i < Zlength l ->
  (forall k, 0 <= k < i -> lower (Znth k l 0) <> lower (Znth i l 0)) ->
  count_distinct_lower_upto (i+1) l = count_distinct_lower_upto i l + 1.
Proof.
  intros l i Hi Hfresh.
  unfold count_distinct_lower_upto, distinct_lower_prefix.
  rewrite (sublist0_snoc i l Hi).
  rewrite collect_lower_snoc.
  assert (Hmem: mem_zb (lower (Znth i l 0)) (collect_lower nil (sublist 0 i l)) = false).
  { destruct (mem_zb (lower (Znth i l 0)) (collect_lower nil (sublist 0 i l))) eqn:E.
    - exfalso. apply (mem_lower_sublist_iff l i ltac:(lia)) in E.
      destruct E as [k [Hk Hkeq]]. apply (Hfresh k Hk). exact Hkeq.
    - reflexivity. }
  rewrite (length_add_unique_false _ _ Hmem).
  rewrite Nat2Z.inj_succ. lia.
Qed.

Lemma count_step_dup : forall (l: list Z) (i: Z),
  0 <= i < Zlength l ->
  (exists k, 0 <= k < i /\ lower (Znth k l 0) = lower (Znth i l 0)) ->
  count_distinct_lower_upto (i+1) l = count_distinct_lower_upto i l.
Proof.
  intros l i Hi Hdup.
  unfold count_distinct_lower_upto, distinct_lower_prefix.
  rewrite (sublist0_snoc i l Hi).
  rewrite collect_lower_snoc.
  assert (Hmem: mem_zb (lower (Znth i l 0)) (collect_lower nil (sublist 0 i l)) = true).
  { apply (mem_lower_sublist_iff l i ltac:(lia)). exact Hdup. }
  rewrite (length_add_unique_true _ _ Hmem).
  reflexivity.
Qed.

Lemma count_distinct_lower_upto_0 : forall (l: list Z),
  count_distinct_lower_upto 0 l = 0.
Proof.
  intros l. unfold count_distinct_lower_upto, distinct_lower_prefix.
  assert (Hs: sublist 0 0 l = nil).
  { unfold sublist. simpl. reflexivity. }
  rewrite Hs. simpl. reflexivity.
Qed.

Lemma count_distinct_lower_upto_full : forall (l: list Z) (len: Z),
  Zlength l = len ->
  count_distinct_lower_upto len l = Zlength (collect_lower nil l).
Proof.
  intros l len Hlen. unfold count_distinct_lower_upto, distinct_lower_prefix.
  rewrite (sublist_self l len (eq_sym Hlen)).
  rewrite Zlength_correct. reflexivity.
Qed.

Lemma lower_seen_state_eq : forall j i l c seen,
  0 <= j ->
  lower_seen_state j i l c seen ->
  lower (Znth j l 0) = c ->
  lower_seen_state (j+1) i l c 1.
Proof.
  intros j i l c seen Hj Hstate Heq.
  unfold lower_seen_state in *.
  destruct Hstate as [Hseen [Hc [Hs1 Hs0]]].
  split; [ right; reflexivity | ].
  split; [ exact Hc | ].
  split.
  - intros _. exists j. split; [ lia | exact Heq ].
  - intros H. discriminate H.
Qed.

Lemma lower_seen_state_neq : forall j i l c seen,
  0 <= j ->
  lower_seen_state j i l c seen ->
  lower (Znth j l 0) <> c ->
  lower_seen_state (j+1) i l c seen.
Proof.
  intros j i l c seen Hj Hstate Hneq.
  unfold lower_seen_state in *.
  destruct Hstate as [Hseen [Hc [Hs1 Hs0]]].
  split; [ exact Hseen | ].
  split; [ exact Hc | ].
  split.
  - intro Hs. specialize (Hs1 Hs). destruct Hs1 as [k [Hk Hkeq]].
    exists k. split; [ lia | exact Hkeq ].
  - intro Hs. specialize (Hs0 Hs). intros k Hk.
    assert (Hcase: 0 <= k < j \/ k = j) by lia.
    destruct Hcase as [Hlt | Heqk].
    + apply Hs0. exact Hlt.
    + subst k. exact Hneq.
Qed.

Lemma lss_fresh_bound : forall j i l c,
  lower_seen_state j i l c 0 ->
  forall k, 0 <= k < j -> lower (Znth k l 0) <> lower (Znth i l 0).
Proof.
  intros j i l c Hstate k Hk.
  unfold lower_seen_state in Hstate.
  destruct Hstate as [_ [Hc [_ Hs0]]].
  specialize (Hs0 eq_refl k Hk).
  rewrite <- Hc. exact Hs0.
Qed.

Lemma lss_dup_bound : forall j i l c seen,
  seen <> 0 ->
  lower_seen_state j i l c seen ->
  exists k, 0 <= k < j /\ lower (Znth k l 0) = lower (Znth i l 0).
Proof.
  intros j i l c seen Hne Hstate.
  unfold lower_seen_state in Hstate.
  destruct Hstate as [Hor [Hc [Hs1 _]]].
  assert (Hseen1: seen = 1) by (destruct Hor as [E|E]; [ contradiction | exact E ]).
  destruct (Hs1 Hseen1) as [k [Hk Hkeq]].
  exists k. split; [ exact Hk | ]. rewrite <- Hc. exact Hkeq.
Qed.

(* ===================== witness proofs ===================== *)

Lemma proof_of_p016_count_distinct_characters_entail_wit_1 : p016_count_distinct_characters_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel (( &( "n" ) ) # Int |-> len).
    cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial;
      solve [ lia | assumption | rewrite count_distinct_lower_upto_0; reflexivity ].
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_2_1 : p016_count_distinct_characters_entail_wit_2_1.
Proof.
  pre_process.
  assert (Hvali: Znth i (app l (cons 0 nil)) 0 = Znth i l 0) by (apply app_Znth1; lia).
  assert (Hlss: lower_seen_state 0 i l (Znth i (app l (cons 0 nil)) 0 + 32) 0).
  { rewrite Hvali. unfold lower_seen_state.
    split; [ left; reflexivity | ].
    split; [ rewrite lower_upper by lia; reflexivity | ].
    split; [ intro HH; discriminate | intros _ k Hk; exfalso; lia ]. }
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; solve [ lia | assumption ].
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_2_2 : p016_count_distinct_characters_entail_wit_2_2.
Proof.
  pre_process.
  assert (Hvali: Znth i (app l (cons 0 nil)) 0 = Znth i l 0) by (apply app_Znth1; lia).
  assert (Hlss: lower_seen_state 0 i l (Znth i (app l (cons 0 nil)) 0) 0).
  { rewrite Hvali. unfold lower_seen_state.
    split; [ left; reflexivity | ].
    split; [ rewrite lower_low by lia; reflexivity | ].
    split; [ intro HH; discriminate | intros _ k Hk; exfalso; lia ]. }
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; solve [ lia | assumption ].
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_2_3 : p016_count_distinct_characters_entail_wit_2_3.
Proof.
  pre_process.
  assert (Hvali: Znth i (app l (cons 0 nil)) 0 = Znth i l 0) by (apply app_Znth1; lia).
  assert (Hlss: lower_seen_state 0 i l (Znth i (app l (cons 0 nil)) 0) 0).
  { rewrite Hvali. unfold lower_seen_state.
    split; [ left; reflexivity | ].
    split; [ rewrite lower_high by lia; reflexivity | ].
    split; [ intro HH; discriminate | intros _ k Hk; exfalso; lia ]. }
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; solve [ lia | assumption ].
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_3_1 : p016_count_distinct_characters_entail_wit_3_1.
Proof.
  pre_process.
  assert (Hvalj: Znth j (app l (cons 0 nil)) 0 = Znth j l 0) by (apply app_Znth1; lia).
  assert (Hlc: lower (Znth j l 0) = c).
  { rewrite lower_upper by lia. lia. }
  assert (Hlss1: lower_seen_state (j + 1) i l c 1)
    by (apply (lower_seen_state_eq j i l c seen); [ lia | assumption | exact Hlc ]).
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; solve [ lia | assumption ].
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_3_2 : p016_count_distinct_characters_entail_wit_3_2.
Proof.
  pre_process.
  assert (Hvalj: Znth j (app l (cons 0 nil)) 0 = Znth j l 0) by (apply app_Znth1; lia).
  assert (Hlc: lower (Znth j l 0) = c).
  { rewrite lower_low by lia. lia. }
  assert (Hlss1: lower_seen_state (j + 1) i l c 1)
    by (apply (lower_seen_state_eq j i l c seen); [ lia | assumption | exact Hlc ]).
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; solve [ lia | assumption ].
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_3_3 : p016_count_distinct_characters_entail_wit_3_3.
Proof.
  pre_process.
  assert (Hvalj: Znth j (app l (cons 0 nil)) 0 = Znth j l 0) by (apply app_Znth1; lia).
  assert (Hlc: lower (Znth j l 0) = c).
  { rewrite lower_high by lia. lia. }
  assert (Hlss1: lower_seen_state (j + 1) i l c 1)
    by (apply (lower_seen_state_eq j i l c seen); [ lia | assumption | exact Hlc ]).
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; solve [ lia | assumption ].
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_3_4 : p016_count_distinct_characters_entail_wit_3_4.
Proof.
  pre_process.
  assert (Hvalj: Znth j (app l (cons 0 nil)) 0 = Znth j l 0) by (apply app_Znth1; lia).
  assert (Hlc: lower (Znth j l 0) <> c).
  { rewrite lower_high by lia. rewrite <- Hvalj. assumption. }
  assert (Hlss': lower_seen_state (j + 1) i l c seen)
    by (apply (lower_seen_state_neq j i l c seen); [ lia | assumption | exact Hlc ]).
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; solve [ lia | assumption ].
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_3_5 : p016_count_distinct_characters_entail_wit_3_5.
Proof.
  pre_process.
  assert (Hvalj: Znth j (app l (cons 0 nil)) 0 = Znth j l 0) by (apply app_Znth1; lia).
  assert (Hlc: lower (Znth j l 0) <> c).
  { rewrite lower_low by lia. rewrite <- Hvalj. assumption. }
  assert (Hlss': lower_seen_state (j + 1) i l c seen)
    by (apply (lower_seen_state_neq j i l c seen); [ lia | assumption | exact Hlc ]).
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; solve [ lia | assumption ].
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_3_6 : p016_count_distinct_characters_entail_wit_3_6.
Proof.
  pre_process.
  assert (Hvalj: Znth j (app l (cons 0 nil)) 0 = Znth j l 0) by (apply app_Znth1; lia).
  assert (Hlc: lower (Znth j l 0) <> c).
  { rewrite lower_upper by lia. rewrite <- Hvalj. assumption. }
  assert (Hlss': lower_seen_state (j + 1) i l c seen)
    by (apply (lower_seen_state_neq j i l c seen); [ lia | assumption | exact Hlc ]).
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; solve [ lia | assumption ].
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_4_1 : p016_count_distinct_characters_entail_wit_4_1.
Proof.
  pre_process.
  subst seen.
  assert (Hji: j = i) by lia. subst j.
  assert (Hfresh: forall k, 0 <= k < i -> lower (Znth k l 0) <> lower (Znth i l 0))
    by (apply (lss_fresh_bound i i l c); assumption).
  assert (Hcount: count_distinct_lower_upto (i + 1) l = count_distinct_lower_upto i l + 1)
    by (apply count_step_fresh; [ lia | exact Hfresh ]).
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; solve [ lia | assumption | (rewrite Hcount; lia) ].
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_4_2 : p016_count_distinct_characters_entail_wit_4_2.
Proof.
  pre_process.
  assert (Hji: j = i) by lia. subst j.
  assert (Hdup: exists k, 0 <= k < i /\ lower (Znth k l 0) = lower (Znth i l 0))
    by (apply (lss_dup_bound i i l c seen); assumption).
  assert (Hcount: count_distinct_lower_upto (i + 1) l = count_distinct_lower_upto i l)
    by (apply count_step_dup; [ lia | exact Hdup ]).
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; solve [ lia | assumption | (rewrite Hcount; lia) ].
Qed.

Lemma proof_of_p016_count_distinct_characters_return_wit_1 : p016_count_distinct_characters_return_wit_1.
Proof.
  pre_process.
  assert (Hie: i = len) by lia. subst i.
  assert (Hfull: count_distinct_lower_upto len l = Zlength (collect_lower nil l))
    by (apply count_distinct_lower_upto_full; assumption).
  assert (Hspec: problem_16_spec l count).
  { unfold problem_16_spec. rewrite <- Hfull. assumption. }
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; solve [ lia | assumption ].
Qed.
