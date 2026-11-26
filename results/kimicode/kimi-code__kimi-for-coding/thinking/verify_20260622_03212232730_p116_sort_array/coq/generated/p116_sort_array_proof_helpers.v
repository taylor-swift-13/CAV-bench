Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Psatz.
Require Import Lia.
From AUXLib Require Import ListLib.
Require Import p116_sort_array.
Import ListNotations.
Local Open Scope Z_scope.

Lemma nth_error_Znth {A : Type} (l : list A) (i : nat) (d : A) :
  (i < length l)%nat -> nth_error l i = Some (Znth (Z.of_nat i) l d).
Proof.
  revert i.
  induction l; intros [|i] Hi; simpl in Hi; try lia.
  - reflexivity.
  - replace (Z.pos (Pos.of_succ_nat i)) with (Z.of_nat (S i)) by lia.
    rewrite Znth_cons; try lia.
    replace (Z.of_nat (S i) - 1)%Z with (Z.of_nat i) by lia.
    apply IHl. lia.
Qed.

Lemma Znth_map {A B : Type} (f : A -> B) (l : list A) (i : Z) (d : A) :
  (0 <= i < Zlength l)%Z -> Znth i (map f l) (f d) = f (Znth i l d).
Proof.
  intros. unfold Znth. rewrite map_nth. reflexivity.
Qed.

Lemma bit_count_116_0 : bit_count_116 0 = 0.
Proof. reflexivity. Qed.

Lemma Znth_map_bit_count (l : list Z) (i : Z) :
  (0 <= i < Zlength l)%Z -> Znth i (map bit_count_116 l) 0 = bit_count_116 (Znth i l 0).
Proof.
  intros H. unfold Znth.
  rewrite nth_indep with (d' := bit_count_116 0); auto.
  { rewrite map_nth. reflexivity. }
  rewrite length_map.
  rewrite <- (Nat2Z.id (length l)). rewrite <- Zlength_correct.
  apply Z2Nat.inj_lt; lia.
Qed.

Lemma bit_count_116_range (x : Z) : 0 <= bit_count_116 x <= 31.
Proof.
  unfold bit_count_116, bit_fuel_116.
  destruct (Z.leb x 0) eqn:Hx.
  - simpl. lia.
  - assert (forall fuel n acc, 0 <= acc -> 0 <= n -> 0 <= bit_count_loop_116 fuel n acc <= acc + Z.of_nat fuel).
    {
      induction fuel; intros n acc Hacc Hn; simpl.
      - lia.
      - destruct (Z.leb n 0) eqn:Hn0.
        + lia.
        + assert (0 <= bit_count_loop_116 fuel (n ÷ 2) (acc + Z.rem n 2) <= acc + Z.rem n 2 + Z.of_nat fuel).
          { apply IHfuel.
            - assert (0 <= Z.rem n 2) by (apply Z.rem_nonneg; lia). lia.
            - assert (0 <= n ÷ 2) by (apply Z.quot_pos; lia). lia. }
          assert (0 <= Z.rem n 2 < 2) by (split; [apply Z.rem_nonneg; lia | apply Z.rem_bound_pos_pos; lia]).
          replace (Z.pos (Pos.of_succ_nat fuel)) with (1 + Z.of_nat fuel) by lia. lia.
    }
    pose proof (H 31%nat x 0 ltac:(lia) ltac:(lia)) as Hbc.
    lia.
Qed.

Lemma Zabs_eq_nonneg (x : Z) : 0 <= x -> Zabs x = x.
Proof.
  intros. unfold Zabs. rewrite Z.abs_eq; auto.
Qed.

Lemma bubble_pass_116_from_S (fuel j : nat) (l : list Z) :
  bubble_pass_116_from (S fuel) j l = bubble_pass_116_from fuel (S j) (swap_adjacent_116 j l).
Proof. reflexivity. Qed.

Lemma bubble_pass_116_from_unfold (n j : nat) (l : list Z) :
  bubble_pass_116_from (S n) j l = swap_adjacent_116 (j + n) (bubble_pass_116_from n j l).
Proof.
  revert j l.
  induction n; intros.
  - rewrite bubble_pass_116_from_S. simpl. replace (j + 0)%nat with j by lia. reflexivity.
  - rewrite bubble_pass_116_from_S.
    rewrite (IHn (S j) (swap_adjacent_116 j l)).
    replace (S j + n)%nat with (j + S n)%nat by lia.
    rewrite <- bubble_pass_116_from_S. reflexivity.
Qed.

Lemma swap_adjacent_116_spec k (l : list Z) :
  (S k < length l)%nat ->
  swap_adjacent_116 k l =
  if should_swap_116 (Znth (Z.of_nat k) l 0) (Znth (Z.of_nat (S k)) l 0)
  then replace_Znth (Z.of_nat k) (Znth (Z.of_nat (S k)) l 0)
         (replace_Znth (Z.of_nat (S k)) (Znth (Z.of_nat k) l 0) l)
  else l.
Proof.
  intros Hlen.
  unfold swap_adjacent_116.
  rewrite nth_error_Znth with (d := 0) by lia.
  rewrite nth_error_Znth with (d := 0) by lia.
  destruct (should_swap_116 (Znth (Z.of_nat k) l 0) (Znth (Z.of_nat (S k)) l 0)) eqn:Hswap.
  - f_equal.
    + f_equal.
      * rewrite Zlength_firstn by lia. reflexivity.
      * rewrite Znth_to_nth_error with (d := 0); auto. simpl.
        rewrite firstn_length. replace (Z.min (Z.of_nat k) (Zlength l)) with (Z.of_nat k).
        { rewrite Z.sub_diag. reflexivity. }
        rewrite Zlength_firstn by lia. lia.
      * rewrite Znth_to_nth_error with (d := 0); auto. simpl.
        rewrite firstn_length. replace (Z.min (Z.of_nat k) (Zlength l)) with (Z.of_nat k).
        { rewrite Z.sub_diag. reflexivity. }
        rewrite Zlength_firstn by lia. lia.
    + apply list_eq_Znth; intros i Hi.
      rewrite Zlength_replace_Znth.
      rewrite Zlength_replace_Znth in Hi.
      destruct (Z.eq_dec i (Z.of_nat k)) as [Hik | Hik].
      * subst. rewrite Znth_replace_Znth_Same; try lia.
        rewrite Znth_app. rewrite Zlength_firstn by lia. replace (Z.of_nat k <? Z.of_nat k) with false by (symmetry; apply Z.ltb_irrefl).
        rewrite Znth_firstn; try lia.
        rewrite Znth_replace_Znth_Same; try lia. reflexivity.
      * destruct (Z.eq_dec i (Z.of_nat (S k))) as [HiSk | HiSk].
        -- subst. rewrite Znth_replace_Znth_Diff with (i := Z.of_nat k); try lia.
           rewrite Znth_replace_Znth_Same; try lia.
           rewrite Znth_app. rewrite Zlength_firstn by lia. replace (Z.of_nat (S k) <? Z.of_nat k) with false.
           ++ replace (Z.of_nat (S k) - Z.of_nat k) with 1 by lia.
              simpl. rewrite Znth_firstn; try lia. reflexivity.
           ++ symmetry. apply Z.ltb_ge. lia.
        -- rewrite Znth_replace_Znth_Diff with (i := Z.of_nat k); try lia.
           rewrite Znth_replace_Znth_Diff with (i := Z.of_nat (S k)); try lia.
           rewrite Znth_app. rewrite Zlength_firstn by lia.
           destruct (Z.of_nat k <? i) eqn:Hlt.
           ++ replace (i - Z.of_nat k) with (1 + (i - Z.of_nat (S k))) by lia.
              simpl. rewrite Znth_skipn; try lia. rewrite Znth_firstn; try lia. reflexivity.
           ++ replace (i <? Z.of_nat k) with true.
              ** rewrite Znth_firstn; try lia. reflexivity.
              ** symmetry. apply Z.ltb_lt. lia.
  - reflexivity.
Qed.

Lemma sort_copy_prefix_nil (input : list Z) :
  sort_copy_prefix_116 0 input nil.
Proof.
  unfold sort_copy_prefix_116. split; [lia | split; auto].
  rewrite Zsublist_nil; auto; lia.
Qed.

Lemma sort_copy_prefix_step (i : Z) (input output : list Z) (cur : list Z) :
  sort_copy_prefix_116 i input output ->
  (0 <= i < Zlength input)%Z ->
  Zlength cur = Zlength input ->
  sublist 0 i cur = output ->
  sort_copy_prefix_116 (i + 1) input (sublist 0 (i + 1) (replace_Znth i (Znth i input 0) cur)).
Proof.
  unfold sort_copy_prefix_116. intros [Hi [Hlen Hout]] Hi_range Hcurlen Hprefix.
  repeat split; auto; try lia.
  - rewrite Zlength_replace_Znth; lia.
  - rewrite sublist_split with (mid := i); try lia.
    rewrite sublist_replace_Znth_l; try lia.
    rewrite Hprefix. rewrite Hout.
    rewrite sublist_single; try lia.
    rewrite Znth_sublist0; try lia. reflexivity.
Qed.

Lemma sort_score_prefix_nil (input : list Z) :
  sort_score_prefix_116 0 input nil.
Proof.
  unfold sort_score_prefix_116. split; [lia | split; auto].
  rewrite Zsublist_nil; auto; lia.
Qed.

Lemma sort_score_prefix_step (i : Z) (input score_prefix cur_scores : list Z) (b : Z) :
  sort_score_prefix_116 i input score_prefix ->
  (0 <= i < Zlength input)%Z ->
  Zlength cur_scores = Zlength input ->
  sublist 0 i cur_scores = score_prefix ->
  b = bit_count_116 (Znth i input 0) ->
  sort_score_prefix_116 (i + 1) input (score_prefix ++ b :: nil) /\
  sublist 0 (i + 1) (replace_Znth i b cur_scores) = score_prefix ++ b :: nil.
Proof.
  unfold sort_score_prefix_116. intros [Hi [Hlen Hprefix]] Hi_range Hcurlen Hsub Hb.
  split.
  - repeat split; auto; try lia.
    + rewrite app_length, Hlen. simpl. lia.
    + rewrite Hprefix. rewrite Hb.
      rewrite map_app. rewrite sublist_split with (mid := i); try lia.
      rewrite sublist_single; try lia. rewrite Znth_sublist0; try lia. reflexivity.
  - rewrite sublist_split with (mid := i); try lia.
    rewrite sublist_replace_Znth_l; try lia.
    rewrite Hsub. rewrite Hprefix. rewrite Hb.
    rewrite sublist_single; try lia. rewrite Znth_sublist0; try lia. reflexivity.
Qed.

Lemma bubble_outer_prefix_S (i : Z) (input : list Z) :
  (0 <= i)%Z ->
  bubble_outer_prefix_116 (i + 1) input = bubble_pass_116 (bubble_outer_prefix_116 i input).
Proof.
  intros Hi. unfold bubble_outer_prefix_116, bubble_pass_116, bubble_sort_116_fuel.
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
  reflexivity.
Qed.

Lemma bubble_pass_116_full (l : list Z) :
  bubble_pass_116 l = bubble_pass_116_from (length l - 1) 0%nat l.
Proof. reflexivity. Qed.

Lemma bubble_pass_116_from_length (n : nat) (l : list Z) :
  (n <= length l)%nat ->
  Zlength (bubble_pass_116_from n 0%nat l) = Zlength l.
Proof.
  revert n.
  induction n; intros; simpl; auto.
  rewrite IHn; try lia.
  unfold swap_adjacent_116.
  destruct (nth_error l n) eqn:Hn; auto.
  destruct (nth_error l (S n)) eqn:Hsn; auto.
  rewrite Zlength_firstn by lia.
  rewrite Zlength_skipn by lia.
  rewrite app_length, skipn_length, firstn_length. lia.
Qed.

Lemma Zlength_bubble_pass_116 (l : list Z) :
  Zlength (bubble_pass_116 l) = Zlength l.
Proof.
  unfold bubble_pass_116. apply bubble_pass_116_from_length. lia.
Qed.

Lemma bubble_outer_prefix_length (i : Z) (input : list Z) :
  (0 <= i)%Z -> Zlength (bubble_outer_prefix_116 i input) = Zlength input.
Proof.
  unfold bubble_outer_prefix_116.
  apply bubble_sort_116_fuel_length.
Qed.

Lemma sort_inner_state_to_outer (i : Z) (input output scores : list Z) :
  sort_inner_state_116 i (Zlength input) input output scores ->
  sort_outer_state_116 (i + 1) input output scores.
Proof.
  unfold sort_inner_state_116, sort_outer_state_116, bubble_inner_prefix_116, bubble_outer_prefix_116.
  intros [Hi [Hj [Hlen_out [Hlen_scores [Hout Hscores]]]]].
  assert (Z.to_nat (Zlength input - 1) = Z.to_nat (Zlength input - 1)) by reflexivity.
  replace (Z.to_nat (Zlength input - 1)) with (length output - 1)%nat in Hout.
  - repeat split; auto; try lia.
    + rewrite <- Hout. unfold bubble_pass_116. f_equal.
      rewrite Zlength_correct. lia.
    + lia.
  - rewrite <- Hlen_out. rewrite Zlength_correct. reflexivity.
Qed.

Lemma sort_inner_state_step (i j : Z) (input output scores : list Z) :
  (1 <= j < Zlength input)%Z ->
  sort_inner_state_116 i j input output scores ->
  sort_inner_state_116 i (j + 1) input (swap_adjacent_116 (Z.to_nat (j - 1)) output) (map bit_count_116 (swap_adjacent_116 (Z.to_nat (j - 1)) output)).
Proof.
  unfold sort_inner_state_116, bubble_inner_prefix_116.
  intros Hj [Hi [Hj1 [Hlen_out [Hlen_scores [Hout Hscores]]]]].
  repeat split; auto; try lia.
  - rewrite Hlen_out. rewrite Zlength_map. lia.
  - rewrite Hlen_scores. rewrite Zlength_map. lia.
  - replace (Z.to_nat (j + 1 - 1)) with (S (Z.to_nat (j - 1))) by lia.
    rewrite bubble_pass_116_from_unfold with (j := 0%nat).
    replace (0 + Z.to_nat (j - 1))%nat with (Z.to_nat (j - 1)) by lia.
    rewrite Hout. reflexivity.
  - rewrite map_map. reflexivity.
Qed.
