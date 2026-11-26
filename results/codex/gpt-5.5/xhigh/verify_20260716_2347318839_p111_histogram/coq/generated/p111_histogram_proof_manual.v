Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260716_2347318839_p111_histogram Require Import p111_histogram_goal.
From SimpleC.EE.CAV.verify_20260716_2347318839_p111_histogram Require Import p111_histogram_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p111_histogram.
Local Open Scope sac.

Local Lemma p111_domain_lookup (letters : list Z) (z : Z) :
  0 <= z < 256 ->
  Znth z (map (count_byte_111 letters) byte_domain_111) 0 =
  count_byte_111 letters z.
Proof.
  intros Hz.
  unfold byte_domain_111, Znth.
  rewrite (map_nth_len Z Z (count_byte_111 letters)
             (map Z.of_nat (seq 0 256)) (Z.to_nat z) 0 0).
  - rewrite (map_nth_len nat Z Z.of_nat
               (seq 0 256) (Z.to_nat z) 0%Z 0%nat).
    + rewrite seq_nth by lia.
      replace (0 + Z.to_nat z)%nat with (Z.to_nat z) by lia.
      rewrite Z2Nat.id by lia.
      reflexivity.
    + rewrite length_seq.
      apply Nat2Z.inj_lt.
      rewrite Z2Nat.id by lia.
      lia.
  - rewrite length_map, length_seq.
    apply Nat2Z.inj_lt.
    rewrite Z2Nat.id by lia.
    lia.
Qed.

Local Lemma p111_counts_at_step_non_space
    (input counts : list Z) (i cur : Z) :
  0 <= i ->
  i < string_length input ->
  cur = Znth i input 0 ->
  0 <= cur < 256 ->
  cur <> 32 ->
  Zlength counts = 256 ->
  counts = counts_at_111 input i ->
  counts_at_111 input (i + 1) =
  replace_Znth cur (Znth cur counts 0 + 1) counts.
Proof.
  intros Hi0 Hilt Hcur Hcur_range Hcur_nonspace Hlen Hcounts.
  assert (Hfirstn_snoc_nat :
    forall (l : list Z) (n : nat) (d : Z),
      (n < length l)%nat ->
      firstn (S n) l = firstn n l ++ nth n l d :: nil).
  {
    induction l as [|a l IH]; intros [|n] d Hlt; simpl in *; try lia; auto.
    rewrite (IH n d) by lia.
    reflexivity.
  }
  assert (Hnatlt : (Z.to_nat i < length input)%nat).
  {
    apply Nat2Z.inj_lt.
    rewrite Z2Nat.id by lia.
    rewrite <- Zlength_correct.
    unfold string_length in Hilt.
    exact Hilt.
  }
  assert (Hfirstn :
    firstn (Z.to_nat (i + 1)) input =
    firstn (Z.to_nat i) input ++ cur :: nil).
  {
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)).
    - rewrite (Hfirstn_snoc_nat input (Z.to_nat i) 0) by exact Hnatlt.
      unfold Znth in Hcur.
      rewrite Hcur.
      reflexivity.
    - rewrite Z2Nat.inj_add by lia. simpl. lia.
  }
  assert (Hprefix :
    prefix_letters_111 input (i + 1) =
    prefix_letters_111 input i ++ cur :: nil).
  {
    unfold prefix_letters_111.
    rewrite Hfirstn.
    rewrite filter_app.
    unfold non_space_111.
    simpl.
    replace (Z.eqb cur 32) with false by (symmetry; apply Z.eqb_neq; lia).
    simpl.
    reflexivity.
  }
  apply list_eq_ext with (d := 0).
  split.
  - unfold counts_at_111, byte_domain_111.
    rewrite Zlength_correct, length_map, length_map, length_seq.
    rewrite Zlength_replace_Znth, Hlen.
    reflexivity.
  - intros j Hj.
    assert (Hj256 : 0 <= j < 256).
    {
      unfold counts_at_111, byte_domain_111 in Hj.
      rewrite Zlength_correct, length_map, length_map, length_seq in Hj.
      lia.
    }
    unfold counts_at_111 at 1.
    rewrite p111_domain_lookup by lia.
    destruct (Z.eq_dec j cur) as [Heq | Hneq].
    + subst j.
      rewrite Znth_replace_Znth_Same by (rewrite Hlen; lia).
      rewrite Hcounts.
      unfold counts_at_111.
      rewrite p111_domain_lookup by lia.
      rewrite Hprefix.
      unfold count_byte_111.
      rewrite count_occ_app.
      simpl.
      destruct (Z.eq_dec cur cur); [|lia].
      rewrite Nat2Z.inj_add.
      simpl.
      lia.
    + rewrite Znth_replace_Znth_Diff by (try rewrite Hlen; lia).
      rewrite Hcounts.
      unfold counts_at_111.
      rewrite p111_domain_lookup by lia.
      rewrite Hprefix.
      unfold count_byte_111.
      rewrite count_occ_app.
      simpl.
      destruct (Z.eq_dec cur j); [lia|].
      rewrite Nat.add_0_r.
      reflexivity.
Qed.

Local Lemma p111_fold_max_nonneg (l : list Z) :
  0 <= fold_right Z.max 0 l.
Proof.
  induction l as [|a l IH]; simpl; [lia|].
  eapply Z.le_trans; [exact IH|apply Z.le_max_r].
Qed.

Local Lemma p111_fold_max_upper (l : list Z) (m : Z) :
  0 <= m ->
  (forall j : Z, 0 <= j < Zlength l -> Znth j l 0 <= m) ->
  fold_right Z.max 0 l <= m.
Proof.
  intros Hm Hbound.
  induction l as [|a l IH]; simpl; [lia|].
  apply Z.max_lub.
  - specialize (Hbound 0).
    rewrite Znth0_cons in Hbound.
    apply Hbound.
    rewrite Zlength_cons.
    pose proof (Zlength_nonneg l).
    lia.
  - apply IH.
    intros j Hj.
    specialize (Hbound (j + 1)).
    rewrite Znth_cons in Hbound by lia.
    replace (j + 1 - 1) with j in Hbound by lia.
    apply Hbound.
    rewrite Zlength_cons.
    pose proof (Zlength_nonneg l).
    lia.
Qed.

Local Lemma p111_fold_max_elem (l : list Z) (j : Z) :
  0 <= j < Zlength l ->
  Znth j l 0 <= fold_right Z.max 0 l.
Proof.
  revert j.
  induction l as [|a l IH]; intros j Hj; simpl in *.
  - rewrite Zlength_nil in Hj. lia.
  - destruct (Z.eq_dec j 0) as [-> | Hneq].
    + rewrite Znth0_cons.
      apply Z.le_max_l.
    + assert (0 < j) by lia.
      rewrite Znth_cons by lia.
      eapply Z.le_trans.
      * apply IH.
        rewrite Zlength_cons in Hj.
        lia.
      * apply Z.le_max_r.
Qed.

Local Lemma p111_scan_state_keep_max
    (input counts : list Z) (max i cur : Z) :
  0 <= i ->
  i < string_length input ->
  cur = Znth i input 0 ->
  0 <= cur < 256 ->
  cur <> 32 ->
  Zlength counts = 256 ->
  problem_111_scan_state_z input i counts max ->
  Znth cur (replace_Znth cur (Znth cur counts 0 + 1) counts) 0 <= max ->
  problem_111_scan_state_z input (i + 1)
    (replace_Znth cur (Znth cur counts 0 + 1) counts) max.
Proof.
  intros Hi0 Hilt Hcur Hcur_range Hcur_nonspace Hlen Hscan Hnew_le_max.
  destruct Hscan as [Hcounts [Hmax Hbound]].
  set (new_counts := replace_Znth cur (Znth cur counts 0 + 1) counts).
  assert (Hcounts_next :
    counts_at_111 input (i + 1) = new_counts).
  {
    unfold new_counts.
    eapply p111_counts_at_step_non_space; eauto.
  }
  assert (Hnew_len : Zlength new_counts = 256).
  { unfold new_counts. rewrite Zlength_replace_Znth, Hlen. reflexivity. }
  unfold problem_111_scan_state_z.
  split.
  - symmetry. exact Hcounts_next.
  - split.
    + unfold max_count_z_111 in *.
      assert (Hnew_upper : forall j : Z,
        0 <= j < Zlength new_counts -> Znth j new_counts 0 <= max).
      {
        intros j Hj.
        unfold new_counts.
        destruct (Z.eq_dec j cur) as [-> | Hneq].
        - exact Hnew_le_max.
        - rewrite Znth_replace_Znth_Diff by (try rewrite Hlen; lia).
          rewrite Hmax.
          apply p111_fold_max_elem.
          lia.
      }
      assert (Hfold_new_le : fold_right Z.max 0 new_counts <= max).
      {
        apply p111_fold_max_upper.
        - rewrite Hmax. apply p111_fold_max_nonneg.
        - exact Hnew_upper.
      }
      assert (Hmax_le_fold_new : max <= fold_right Z.max 0 new_counts).
      {
        rewrite Hmax.
        apply p111_fold_max_upper.
        - apply p111_fold_max_nonneg.
        - intros j Hj.
          eapply Z.le_trans.
          2: { apply (p111_fold_max_elem new_counts j). rewrite Hnew_len. lia. }
          unfold new_counts.
          destruct (Z.eq_dec j cur) as [-> | Hneq].
          + rewrite Znth_replace_Znth_Same by (rewrite Hlen; lia).
            lia.
          + rewrite Znth_replace_Znth_Diff by (try rewrite Hlen; lia).
            lia.
      }
      lia.
    + intros z Hz.
      unfold new_counts.
      destruct (Z.eq_dec z cur) as [-> | Hneq].
      * rewrite Znth_replace_Znth_Same by (rewrite Hlen; lia).
        specialize (Hbound cur Hcur_range).
        lia.
      * rewrite Znth_replace_Znth_Diff by (try rewrite Hlen; lia).
        specialize (Hbound z Hz).
        lia.
Qed.

Local Lemma p111_scan_state_raise_max
    (input counts : list Z) (max i cur : Z) :
  0 <= i ->
  i < string_length input ->
  cur = Znth i input 0 ->
  0 <= cur < 256 ->
  cur <> 32 ->
  Zlength counts = 256 ->
  problem_111_scan_state_z input i counts max ->
  max < Znth cur (replace_Znth cur (Znth cur counts 0 + 1) counts) 0 ->
  problem_111_scan_state_z input (i + 1)
    (replace_Znth cur (Znth cur counts 0 + 1) counts)
    (Znth cur (replace_Znth cur (Znth cur counts 0 + 1) counts) 0).
Proof.
  intros Hi0 Hilt Hcur Hcur_range Hcur_nonspace Hlen Hscan Hmax_lt_new.
  destruct Hscan as [Hcounts [Hmax Hbound]].
  set (new_counts := replace_Znth cur (Znth cur counts 0 + 1) counts).
  set (new_max := Znth cur new_counts 0).
  assert (Hcounts_next :
    counts_at_111 input (i + 1) = new_counts).
  {
    unfold new_counts.
    eapply p111_counts_at_step_non_space; eauto.
  }
  assert (Hnew_len : Zlength new_counts = 256).
  { unfold new_counts. rewrite Zlength_replace_Znth, Hlen. reflexivity. }
  unfold problem_111_scan_state_z.
  split.
  - symmetry. exact Hcounts_next.
  - split.
    + unfold max_count_z_111.
      assert (Hnew_upper : forall j : Z,
        0 <= j < Zlength new_counts -> Znth j new_counts 0 <= new_max).
      {
        intros j Hj.
        unfold new_counts, new_max.
        destruct (Z.eq_dec j cur) as [-> | Hneq].
        - reflexivity.
        - rewrite Znth_replace_Znth_Diff by (try rewrite Hlen; lia).
          unfold new_counts.
          rewrite Znth_replace_Znth_Same by (rewrite Hlen; lia).
          assert (Znth j counts 0 <= max).
          {
            rewrite Hmax.
            apply p111_fold_max_elem.
            lia.
          }
          rewrite Znth_replace_Znth_Same in Hmax_lt_new by (rewrite Hlen; lia).
          lia.
      }
      assert (Hfold_le : fold_right Z.max 0 new_counts <= new_max).
      {
        apply p111_fold_max_upper.
        - unfold new_max.
          unfold new_counts.
          rewrite Znth_replace_Znth_Same by (rewrite Hlen; lia).
          specialize (Hbound cur Hcur_range).
          lia.
        - exact Hnew_upper.
      }
      assert (Hnew_le_fold : new_max <= fold_right Z.max 0 new_counts).
      {
        unfold new_max.
        apply p111_fold_max_elem.
        rewrite Hnew_len.
        lia.
      }
      lia.
    + intros z Hz.
      unfold new_counts, new_max.
      destruct (Z.eq_dec z cur) as [-> | Hneq].
      * rewrite Znth_replace_Znth_Same by (rewrite Hlen; lia).
        specialize (Hbound cur Hcur_range).
        lia.
      * rewrite Znth_replace_Znth_Diff by (try rewrite Hlen; lia).
        specialize (Hbound z Hz).
        lia.
Qed.

Local Lemma p111_byte_domain_prefix_snoc (ch : Z) :
  0 <= ch ->
  map Z.of_nat (seq 0 (Z.to_nat (ch + 1))) =
  app (map Z.of_nat (seq 0 (Z.to_nat ch))) (ch :: nil).
Proof.
  intros Hch.
  replace (Z.to_nat (ch + 1)) with (S (Z.to_nat ch)).
  - rewrite seq_S.
    rewrite map_app.
    simpl.
    replace (0 + Z.to_nat ch)%nat with (Z.to_nat ch) by lia.
    rewrite Z2Nat.id by lia.
    reflexivity.
  - rewrite Z2Nat.inj_add by lia.
    simpl. lia.
Qed.

Local Lemma p111_selected_prefix_skip
    (counts : list Z) (max ch : Z) :
  0 <= ch ->
  (Z.eqb (Znth ch counts 0) max && Z.ltb 0 max)%bool = false ->
  selected_keys_111 counts max (ch + 1) =
  selected_keys_111 counts max ch /\
  selected_values_111 counts max (ch + 1) =
  selected_values_111 counts max ch.
Proof.
  intros Hch Hpred.
  assert (Hkeys :
    selected_keys_111 counts max (ch + 1) =
    selected_keys_111 counts max ch).
  {
    unfold selected_keys_111.
    rewrite p111_byte_domain_prefix_snoc by lia.
    rewrite filter_app.
    simpl.
    rewrite Hpred.
    simpl.
    rewrite app_nil_r.
    reflexivity.
  }
  split; [exact Hkeys|].
  unfold selected_values_111.
  rewrite Hkeys.
  reflexivity.
Qed.

Local Lemma p111_selected_prefix_take
    (counts : list Z) (max ch : Z) :
  0 <= ch ->
  (Z.eqb (Znth ch counts 0) max && Z.ltb 0 max)%bool = true ->
  selected_keys_111 counts max (ch + 1) =
  app (selected_keys_111 counts max ch) (ch :: nil) /\
  selected_values_111 counts max (ch + 1) =
  app (selected_values_111 counts max ch) ((Znth ch counts 0) :: nil).
Proof.
  intros Hch Hpred.
  assert (Hkeys :
    selected_keys_111 counts max (ch + 1) =
    app (selected_keys_111 counts max ch) (ch :: nil)).
  {
    unfold selected_keys_111.
    rewrite p111_byte_domain_prefix_snoc by lia.
    rewrite filter_app.
    simpl.
    rewrite Hpred.
    simpl.
    reflexivity.
  }
  split; [exact Hkeys|].
  unfold selected_values_111.
  rewrite Hkeys.
  rewrite map_app.
  simpl.
  reflexivity.
Qed.

Local Lemma p111_output_prefix_skip
    (counts keys values : list Z) (max ch : Z) :
  0 <= ch ->
  problem_111_output_prefix_z counts max ch keys values ->
  (Z.eqb (Znth ch counts 0) max && Z.ltb 0 max)%bool = false ->
  problem_111_output_prefix_z counts max (ch + 1) keys values.
Proof.
  intros Hch Hprefix Hpred.
  destruct Hprefix as [Hkeys Hvalues].
  destruct (p111_selected_prefix_skip counts max ch Hch Hpred) as [Hkeys_step Hvalues_step].
  unfold problem_111_output_prefix_z.
  split.
  - rewrite Hkeys, Hkeys_step. reflexivity.
  - rewrite Hvalues, Hvalues_step. reflexivity.
Qed.

Local Lemma p111_output_prefix_take
    (counts keys values : list Z) (max ch : Z) :
  0 <= ch ->
  problem_111_output_prefix_z counts max ch keys values ->
  (Z.eqb (Znth ch counts 0) max && Z.ltb 0 max)%bool = true ->
  problem_111_output_prefix_z counts max (ch + 1)
    (app keys (ch :: nil))
    (app values ((Znth ch counts 0) :: nil)).
Proof.
  intros Hch Hprefix Hpred.
  destruct Hprefix as [Hkeys Hvalues].
  destruct (p111_selected_prefix_take counts max ch Hch Hpred) as [Hkeys_step Hvalues_step].
  unfold problem_111_output_prefix_z.
  split.
  - rewrite Hkeys, Hkeys_step. reflexivity.
  - rewrite Hvalues, Hvalues_step. reflexivity.
Qed.

Local Lemma p111_ascii_of_z_inj_range (x y : Z) :
  0 <= x < 256 ->
  0 <= y < 256 ->
  ascii_of_z_111 x = ascii_of_z_111 y ->
  x = y.
Proof.
  intros Hx Hy Heq.
  unfold ascii_of_z_111 in Heq.
  apply (f_equal nat_of_ascii) in Heq.
  rewrite !nat_ascii_embedding in Heq
    by (apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia; lia).
  apply Z2Nat.inj; lia.
Qed.

Local Lemma p111_list_ascii_of_string_z (l : list Z) :
  list_ascii_of_string (string_of_list_z_111 l) = map ascii_of_z_111 l.
Proof.
  induction l as [|z tl IH]; simpl; [reflexivity|].
  rewrite IH.
  reflexivity.
Qed.

Local Lemma p111_firstn_string_length (input : list Z) :
  firstn (Z.to_nat (string_length input)) input = input.
Proof.
  unfold string_length.
  rewrite Zlength_correct.
  rewrite Nat2Z.id.
  apply firstn_all.
Qed.

Local Lemma p111_ascii_space_iff (z : Z) :
  0 <= z < 256 ->
  ascii_of_z_111 z = " "%char <-> z = 32.
Proof.
  intros Hz.
  split.
  - intros H.
    apply (f_equal nat_of_ascii) in H.
    unfold ascii_of_z_111 in H.
    rewrite nat_ascii_embedding in H
      by (apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia; lia).
    change (nat_of_ascii " "%char) with 32%nat in H.
    assert (H32 : Z.to_nat z = Z.to_nat 32) by exact H.
    apply Z2Nat.inj in H32; try lia.
  - intros ->.
    vm_compute.
    reflexivity.
Qed.

Local Lemma p111_filter_spaces_ascii_of_z
    (l : list Z) :
  Forall (fun z => 0 <= z < 256) l ->
  filter_spaces (map ascii_of_z_111 l) =
  map ascii_of_z_111 (filter non_space_111 l).
Proof.
  induction l as [|z tl IH]; intros Hall; simpl; [reflexivity|].
  inversion Hall as [|? ? Hz Htl]; subst.
  unfold filter_spaces in *.
  simpl.
  destruct (ascii_dec (ascii_of_z_111 z) " "%char) as [Hspace | Hnspace].
  - apply p111_ascii_space_iff in Hspace; [|lia].
    subst z.
    simpl.
    exact (IH Htl).
  - assert (Hz_ne : z <> 32).
    {
      intros Hz32.
      apply Hnspace.
      apply p111_ascii_space_iff; lia.
    }
    unfold non_space_111.
    replace (Z.eqb z 32) with false by (symmetry; apply Z.eqb_neq; exact Hz_ne).
    simpl.
    rewrite IH by exact Htl.
    reflexivity.
Qed.

Local Lemma p111_prefix_letters_full_range
    (input : list Z) :
  (forall k : Z, 0 <= k < string_length input -> 0 <= Znth k input 0 < 256) ->
  Forall (fun z => 0 <= z < 256)
    (prefix_letters_111 input (string_length input)).
Proof.
  intros Hrange.
  unfold prefix_letters_111.
  rewrite p111_firstn_string_length.
  apply Forall_forall.
  intros z Hz.
  apply filter_In in Hz as [Hin _].
  apply In_nth with (d := 0) in Hin as [n [Hn Hnth]].
  subst z.
  assert (Hidx : 0 <= Z.of_nat n < string_length input).
  {
    unfold string_length.
    rewrite Zlength_correct.
    lia.
  }
  specialize (Hrange (Z.of_nat n) Hidx).
  unfold Znth in Hrange.
  rewrite Nat2Z.id in Hrange.
  exact Hrange.
Qed.

Local Lemma p111_input_range_forall
    (input : list Z) :
  (forall k : Z, 0 <= k < string_length input -> 0 <= Znth k input 0 < 256) ->
  Forall (fun z => 0 <= z < 256) input.
Proof.
  intros Hrange.
  apply Forall_forall.
  intros z Hin.
  apply In_nth with (d := 0) in Hin as [n [Hn Hnth]].
  subst z.
  assert (Hidx : 0 <= Z.of_nat n < string_length input).
  {
    unfold string_length.
    rewrite Zlength_correct.
    lia.
  }
  specialize (Hrange (Z.of_nat n) Hidx).
  unfold Znth in Hrange.
  rewrite Nat2Z.id in Hrange.
  exact Hrange.
Qed.

Local Lemma p111_count_occ_ascii_map
    (l : list Z) (z : Z) :
  Forall (fun x => 0 <= x < 256) l ->
  0 <= z < 256 ->
  count_occ ascii_dec (map ascii_of_z_111 l) (ascii_of_z_111 z) =
  count_occ Z.eq_dec l z.
Proof.
  intros Hall Hz.
  induction l as [|x tl IH]; simpl; [reflexivity|].
  inversion Hall as [|? ? Hx Htl]; subst.
  destruct (ascii_dec (ascii_of_z_111 x) (ascii_of_z_111 z)) as [Heq | Hneq].
  - assert (x = z) by (eapply p111_ascii_of_z_inj_range; eauto).
    subst x.
    destruct (Z.eq_dec z z); [|lia].
    rewrite IH by exact Htl.
    reflexivity.
  - destruct (Z.eq_dec x z) as [-> | Hxz].
    + contradiction Hneq; reflexivity.
    + rewrite IH by exact Htl.
      reflexivity.
Qed.

Local Lemma p111_byte_domain_In (z : Z) :
  In z byte_domain_111 <-> 0 <= z < 256.
Proof.
  unfold byte_domain_111.
  split.
  - intros Hin.
    apply in_map_iff in Hin as [n [Hz Hn]].
    apply in_seq in Hn.
    subst z.
    lia.
  - intros Hz.
    apply in_map_iff.
    exists (Z.to_nat z).
    split.
    + rewrite Z2Nat.id by lia. reflexivity.
    + apply in_seq.
      lia.
Qed.

Local Lemma p111_selected_keys_In
    (counts : list Z) (max z : Z) :
  In z (selected_keys_111 counts max 256) <->
  0 <= z < 256 /\ Znth z counts 0 = max /\ 0 < max.
Proof.
  unfold selected_keys_111.
  split.
  - intros Hin.
    apply filter_In in Hin as [Hdomain Hpred].
    apply p111_byte_domain_In in Hdomain.
    apply andb_true_iff in Hpred as [Heq Hlt].
    apply Z.eqb_eq in Heq.
    apply Z.ltb_lt in Hlt.
    tauto.
  - intros [Hz [Heq Hmax]].
    apply filter_In.
    split.
    + apply p111_byte_domain_In; exact Hz.
    + apply andb_true_iff.
      split; [apply Z.eqb_eq|apply Z.ltb_lt]; lia.
Qed.

Local Lemma p111_zip_histogram_in
    (keys : list Z) :
  forall p,
  In p (zip_histogram_111 keys
          (map (fun z => Znth z nil 0) keys)) ->
  exists k, In k keys /\ p = (ascii_of_z_111 k, Z.to_nat (Znth k nil 0)).
Proof.
  induction keys as [|k ks IH]; intros p Hin; simpl in Hin; [contradiction|].
  destruct Hin as [Hp | Hin].
  - exists k. split; [left; reflexivity|symmetry; exact Hp].
  - apply IH in Hin as [k' [Hk' Hp]].
    exists k'. split; [right; exact Hk'|exact Hp].
Qed.

Local Lemma p111_zip_histogram_map_in
    (keys : list Z) (f : Z -> Z) (p : ascii * nat) :
  In p (zip_histogram_111 keys (map f keys)) ->
  exists k, In k keys /\ p = (ascii_of_z_111 k, Z.to_nat (f k)).
Proof.
  induction keys as [|k ks IH]; simpl; intros Hin; [contradiction|].
  destruct Hin as [Hp | Hin].
  - exists k. split; [left; reflexivity|symmetry; exact Hp].
  - apply IH in Hin as [k' [Hk' Hp]].
    exists k'. split; [right; exact Hk'|exact Hp].
Qed.

Local Lemma p111_zip_histogram_map_intro
    (keys : list Z) (f : Z -> Z) (k : Z) :
  In k keys ->
  In (ascii_of_z_111 k, Z.to_nat (f k))
     (zip_histogram_111 keys (map f keys)).
Proof.
  induction keys as [|x xs IH]; simpl; intros Hin; [contradiction|].
  destruct Hin as [-> | Hin].
  - left. reflexivity.
  - right. apply IH. exact Hin.
Qed.

Local Lemma p111_fold_nat_max_upper (l : list nat) (m : nat) :
  (forall n, In n l -> (n <= m)%nat) ->
  (fold_right Nat.max 0 l <= m)%nat.
Proof.
  intros H.
  induction l as [|a l IH]; simpl; [lia|].
  apply Nat.max_lub.
  - apply H. left. reflexivity.
  - apply IH. intros n Hn. apply H. right. exact Hn.
Qed.

Local Lemma p111_fold_nat_max_elem (l : list nat) (n : nat) :
  In n l ->
  (n <= fold_right Nat.max 0 l)%nat.
Proof.
  induction l as [|a l IH]; simpl; intros Hin; [contradiction|].
  destruct Hin as [-> | Hin].
  - apply Nat.le_max_l.
  - eapply Nat.le_trans; [apply IH; exact Hin|apply Nat.le_max_r].
Qed.

Local Lemma p111_fold_Zmax_exists_pos (l : list Z) :
  0 < fold_right Z.max 0 l ->
  In (fold_right Z.max 0 l) l.
Proof.
  induction l as [|a l IH]; simpl; intros Hpos; [lia|].
  destruct (Z.max_spec a (fold_right Z.max 0 l)) as [[Hlt Hmax] | [Hle Hmax]].
  - rewrite Hmax.
    right.
    apply IH.
    lia.
  - rewrite Hmax.
    left.
    reflexivity.
Qed.

Local Lemma p111_get_max_count_eq
    (input counts : list Z) (max : Z) :
  (forall k : Z, 0 <= k < string_length input -> 0 <= Znth k input 0 < 256) ->
  problem_111_scan_state_z input (string_length input) counts max ->
  get_max_count (map ascii_of_z_111 (filter non_space_111 input)) =
  Z.to_nat max.
Proof.
  intros Hrange Hscan.
  destruct Hscan as [Hcounts [Hmax Hbound]].
  set (letters := filter non_space_111 input).
  set (letters_a := map ascii_of_z_111 letters).
  assert (Hinput_forall : Forall (fun z => 0 <= z < 256) input)
    by (apply p111_input_range_forall; exact Hrange).
  assert (Hletters_forall : Forall (fun z => 0 <= z < 256) letters).
  {
    unfold letters.
    apply Forall_forall.
    intros z Hz.
    apply filter_In in Hz as [Hin _].
    rewrite Forall_forall in Hinput_forall.
    exact (Hinput_forall z Hin).
  }
  assert (Hcounts_letters :
    counts = map (count_byte_111 letters) byte_domain_111).
  {
    rewrite Hcounts.
    unfold counts_at_111, prefix_letters_111, letters.
    rewrite p111_firstn_string_length.
    reflexivity.
  }
  assert (Hcount_ascii : forall z : Z,
    0 <= z < 256 ->
    Z.of_nat (count_char letters_a (ascii_of_z_111 z)) =
    Znth z counts 0).
  {
    intros z Hz.
    rewrite Hcounts_letters.
    unfold count_char, letters_a.
    rewrite p111_domain_lookup by lia.
    unfold count_byte_111.
    rewrite p111_count_occ_ascii_map by (exact Hletters_forall || lia).
    reflexivity.
  }
  assert (Hmax_nonneg : 0 <= max).
  {
    rewrite Hmax.
    apply p111_fold_max_nonneg.
  }
  assert (Hupper :
    (fold_right Nat.max 0 (map (count_char letters_a)
       (nodup ascii_dec letters_a)) <= Z.to_nat max)%nat).
  {
    apply p111_fold_nat_max_upper.
    intros n Hin.
    apply in_map_iff in Hin as [c [<- Hc]].
    apply nodup_In in Hc.
    apply in_map_iff in Hc as [z [Hzc Hzletters]].
    subst c.
    assert (Hzrange : 0 <= z < 256).
    {
      rewrite Forall_forall in Hletters_forall.
      exact (Hletters_forall z Hzletters).
    }
    assert (Hcount_le_max : Znth z counts 0 <= max).
    {
      rewrite Hmax.
      apply p111_fold_max_elem.
      rewrite Hcounts_letters.
      unfold byte_domain_111.
      rewrite Zlength_correct, length_map, length_map, length_seq.
      lia.
    }
    rewrite <- Hcount_ascii in Hcount_le_max by lia.
    apply Nat2Z.inj_le.
    rewrite Z2Nat.id by lia.
    exact Hcount_le_max.
  }
  unfold get_max_count.
  destruct (Z.eq_dec max 0) as [Hmax0 | Hmax_ne0].
  - apply Nat.le_antisymm; [exact Hupper|lia].
  - assert (Hmax_pos : 0 < max) by lia.
    assert (HinMaxCounts : In max counts).
    {
      rewrite Hmax.
      unfold max_count_z_111.
      apply p111_fold_Zmax_exists_pos.
      unfold max_count_z_111 in Hmax.
      rewrite <- Hmax.
      exact Hmax_pos.
    }
    rewrite Hcounts_letters in HinMaxCounts.
    apply in_map_iff in HinMaxCounts as [z [Hzcount Hzdomain]].
    apply p111_byte_domain_In in Hzdomain as Hzrange.
    assert (Hcount_z :
      count_char letters_a (ascii_of_z_111 z) = Z.to_nat max).
    {
      specialize (Hcount_ascii z Hzrange).
      rewrite Hcounts_letters in Hcount_ascii.
      rewrite p111_domain_lookup in Hcount_ascii by lia.
      unfold count_byte_111 in Hcount_ascii.
      unfold count_byte_111 in Hzcount.
      rewrite Hzcount in Hcount_ascii.
      apply Nat2Z.inj.
      rewrite Z2Nat.id by lia.
      exact Hcount_ascii.
    }
    assert (Hz_in_letters : In z letters).
    {
      unfold count_byte_111 in Hzcount.
      apply (proj2 (count_occ_In Z.eq_dec letters z)).
      rewrite <- (Nat2Z.id (count_occ Z.eq_dec letters z)).
      rewrite Hzcount.
      lia.
    }
    assert (Hc_in_unique :
      In (ascii_of_z_111 z) (nodup ascii_dec letters_a)).
    {
      apply nodup_In.
      unfold letters_a.
      apply in_map.
      exact Hz_in_letters.
    }
    assert (Hlower :
      (Z.to_nat max <=
       fold_right Nat.max 0
         (map (count_char letters_a) (nodup ascii_dec letters_a)))%nat).
    {
      rewrite <- Hcount_z.
      apply p111_fold_nat_max_elem.
      apply in_map.
      exact Hc_in_unique.
    }
    apply Nat.le_antisymm; [exact Hupper|exact Hlower].
Qed.

Local Lemma p111_count_ascii_counts
    (input counts : list Z) (max z : Z) :
  (forall k : Z, 0 <= k < string_length input -> 0 <= Znth k input 0 < 256) ->
  problem_111_scan_state_z input (string_length input) counts max ->
  0 <= z < 256 ->
  Z.of_nat
    (count_char (map ascii_of_z_111 (filter non_space_111 input))
       (ascii_of_z_111 z)) =
  Znth z counts 0.
Proof.
  intros Hrange Hscan Hz.
  destruct Hscan as [Hcounts [_ _]].
  set (letters := filter non_space_111 input).
  assert (Hinput_forall : Forall (fun x => 0 <= x < 256) input)
    by (apply p111_input_range_forall; exact Hrange).
  assert (Hletters_forall : Forall (fun x => 0 <= x < 256) letters).
  {
    unfold letters.
    apply Forall_forall.
    intros x Hx.
    apply filter_In in Hx as [Hin _].
    rewrite Forall_forall in Hinput_forall.
    exact (Hinput_forall x Hin).
  }
  assert (Hcounts_letters :
    counts = map (count_byte_111 letters) byte_domain_111).
  {
    rewrite Hcounts.
    unfold counts_at_111, prefix_letters_111, letters.
    rewrite p111_firstn_string_length.
    reflexivity.
  }
  rewrite Hcounts_letters.
  unfold count_char.
  change (filter non_space_111 input) with letters.
  rewrite p111_domain_lookup by lia.
  unfold count_byte_111.
  rewrite p111_count_occ_ascii_map by (exact Hletters_forall || lia).
  reflexivity.
Qed.

Local Lemma p111_selected_empty_z
    (input counts : list Z) (max : Z) :
  (forall k : Z, 0 <= k < string_length input -> 0 <= Znth k input 0 < 256) ->
  problem_111_scan_state_z input (string_length input) counts max ->
  nodup ascii_dec (map ascii_of_z_111 (filter non_space_111 input)) = nil ->
  zip_histogram_111 (selected_keys_111 counts max 256)
    (selected_values_111 counts max 256) = nil.
Proof.
  intros Hrange Hscan Hunique.
  remember (selected_keys_111 counts max 256) as selected eqn:Hselected.
  destruct selected as [|z zs].
  - reflexivity.
  - exfalso.
    assert (Hzselected : In z (selected_keys_111 counts max 256)).
    { rewrite <- Hselected. left. reflexivity. }
    apply p111_selected_keys_In in Hzselected as [Hzrange [Hzcount Hmax_pos]].
    pose proof (p111_count_ascii_counts input counts max z Hrange Hscan Hzrange)
      as Hcount_ascii.
    rewrite Hzcount in Hcount_ascii.
    assert (Hcount_pos :
      (0 < count_char
        (map ascii_of_z_111 (filter non_space_111 input))
        (ascii_of_z_111 z))%nat).
    {
      destruct (count_char
        (map ascii_of_z_111 (filter non_space_111 input))
        (ascii_of_z_111 z)) eqn:Hcnt; simpl in Hcount_ascii; lia.
    }
    assert (Hin_letters_a :
      In (ascii_of_z_111 z)
        (map ascii_of_z_111 (filter non_space_111 input))).
    {
      apply (proj2 (count_occ_In ascii_dec
        (map ascii_of_z_111 (filter non_space_111 input))
        (ascii_of_z_111 z))).
      unfold count_char in Hcount_pos.
      exact Hcount_pos.
    }
    apply (proj2 (nodup_In ascii_dec
      (map ascii_of_z_111 (filter non_space_111 input))
      (ascii_of_z_111 z))) in Hin_letters_a.
    rewrite Hunique in Hin_letters_a.
    contradiction.
Qed.

Local Lemma p111_selected_sound_z
    (input counts : list Z) (max : Z) :
  (forall k : Z, 0 <= k < string_length input -> 0 <= Znth k input 0 < 256) ->
  problem_111_scan_state_z input (string_length input) counts max ->
  forall p : ascii * nat,
  In p
    (zip_histogram_111 (selected_keys_111 counts max 256)
       (selected_values_111 counts max 256)) ->
  let (c, n) := p in
  n = get_max_count (map ascii_of_z_111 (filter non_space_111 input)) /\
  count_char (map ascii_of_z_111 (filter non_space_111 input)) c =
    get_max_count (map ascii_of_z_111 (filter non_space_111 input)).
Proof.
  intros Hrange Hscan p Hin.
  pose proof (p111_get_max_count_eq input counts max Hrange Hscan) as Hgetmax.
  unfold selected_values_111 in Hin.
  apply p111_zip_histogram_map_in in Hin as [z [Hzselected Hp]].
  subst p.
  apply p111_selected_keys_In in Hzselected as [Hzrange [Hzcount Hmax_pos]].
  pose proof (p111_count_ascii_counts input counts max z Hrange Hscan Hzrange)
    as Hcount_ascii.
  rewrite Hzcount in Hcount_ascii.
  split.
  - simpl.
    rewrite Hzcount, Hgetmax.
    reflexivity.
  - simpl.
    rewrite Hgetmax.
    apply Nat2Z.inj.
    rewrite Z2Nat.id by lia.
    exact Hcount_ascii.
Qed.

Local Lemma p111_selected_complete_z
    (input counts : list Z) (max : Z) :
  (forall k : Z, 0 <= k < string_length input -> 0 <= Znth k input 0 < 256) ->
  problem_111_scan_state_z input (string_length input) counts max ->
  forall c : ascii,
  In c (nodup ascii_dec
          (map ascii_of_z_111 (filter non_space_111 input))) ->
  count_char (map ascii_of_z_111 (filter non_space_111 input)) c =
    get_max_count (map ascii_of_z_111 (filter non_space_111 input)) ->
  In (c, get_max_count (map ascii_of_z_111 (filter non_space_111 input)))
    (zip_histogram_111 (selected_keys_111 counts max 256)
       (selected_values_111 counts max 256)).
Proof.
  intros Hrange Hscan c Hc Hcount.
  pose proof (p111_get_max_count_eq input counts max Hrange Hscan) as Hgetmax.
  assert (Hinput_forall : Forall (fun z => 0 <= z < 256) input)
    by (apply p111_input_range_forall; exact Hrange).
  assert (Hletters_forall :
    Forall (fun z => 0 <= z < 256) (filter non_space_111 input)).
  {
    apply Forall_forall.
    intros z Hz.
    apply filter_In in Hz as [Hin _].
    rewrite Forall_forall in Hinput_forall.
    exact (Hinput_forall z Hin).
  }
  apply (proj1 (nodup_In ascii_dec
    (map ascii_of_z_111 (filter non_space_111 input)) c)) in Hc.
  apply in_map_iff in Hc as [z [Hzc Hzletters]].
  subst c.
  assert (Hzrange : 0 <= z < 256).
  {
    rewrite Forall_forall in Hletters_forall.
    exact (Hletters_forall z Hzletters).
  }
  assert (Hcount_pos :
    (0 < count_char
      (map ascii_of_z_111 (filter non_space_111 input))
      (ascii_of_z_111 z))%nat).
  {
    unfold count_char.
    apply (proj1 (count_occ_In ascii_dec
      (map ascii_of_z_111 (filter non_space_111 input))
      (ascii_of_z_111 z))).
    apply in_map.
    exact Hzletters.
  }
  rewrite Hcount, Hgetmax in Hcount_pos.
  assert (Hmax_pos : 0 < max).
  {
    destruct max; simpl in Hcount_pos; lia.
  }
  pose proof (p111_count_ascii_counts input counts max z Hrange Hscan Hzrange)
    as Hcount_ascii.
  assert (Hzcount : Znth z counts 0 = max).
  {
    rewrite <- Hcount_ascii.
    rewrite Hcount, Hgetmax.
    rewrite Z2Nat.id by lia.
    reflexivity.
  }
  assert (Hzselected : In z (selected_keys_111 counts max 256)).
  {
    apply p111_selected_keys_In.
    split; [exact Hzrange|].
    split; [exact Hzcount|exact Hmax_pos].
  }
  unfold selected_values_111.
  replace (ascii_of_z_111 z,
    get_max_count (map ascii_of_z_111 (filter non_space_111 input)))
    with (ascii_of_z_111 z, Z.to_nat ((fun x => Znth x counts 0) z)).
  - apply (p111_zip_histogram_map_intro
      (selected_keys_111 counts max 256)
      (fun x => Znth x counts 0) z).
    exact Hzselected.
  - simpl.
    rewrite Hzcount, Hgetmax.
    reflexivity.
Qed.

Local Lemma p111_selected_problem_spec_z
    (input counts : list Z) (max : Z) :
  (forall k : Z, 0 <= k < string_length input -> 0 <= Znth k input 0 < 256) ->
  problem_111_scan_state_z input (string_length input) counts max ->
  problem_111_spec (string_of_list_z_111 input)
    (zip_histogram_111 (selected_keys_111 counts max 256)
       (selected_values_111 counts max 256)).
Proof.
  intros Hrange Hscan.
  unfold problem_111_spec.
  rewrite p111_list_ascii_of_string_z.
  rewrite p111_filter_spaces_ascii_of_z
    by (apply p111_input_range_forall; exact Hrange).
  remember (nodup ascii_dec
    (map ascii_of_z_111 (filter non_space_111 input))) as unique eqn:Hunique.
  destruct unique as [|c cs].
  - apply p111_selected_empty_z; try assumption.
    symmetry.
    exact Hunique.
  - split.
    + apply p111_selected_sound_z; assumption.
    + apply p111_selected_complete_z; assumption.
Qed.

Local Lemma p111_selected_spec_z
    (input counts : list Z) (max : Z) :
  (forall k : Z, 0 <= k < string_length input -> 0 <= Znth k input 0 < 256) ->
  problem_111_scan_state_z input (string_length input) counts max ->
  problem_111_spec_z input
    (selected_keys_111 counts max 256)
    (selected_values_111 counts max 256).
Proof.
  intros Hrange Hscan.
  idtac "P111_SELECTED_SPEC_START".
  pose proof Hscan as Hscan_full.
  destruct Hscan as [Hcounts_scan [Hmax_eq Hbound_scan]].
  assert (Hinput_forall : Forall (fun z => 0 <= z < 256) input)
    by (apply p111_input_range_forall; exact Hrange).
  assert (Hletters_forall :
    Forall (fun z => 0 <= z < 256) (filter non_space_111 input)).
  {
    apply Forall_forall.
    intros z Hz.
    apply filter_In in Hz as [Hin _].
    rewrite Forall_forall in Hinput_forall.
    exact (Hinput_forall z Hin).
  }
  assert (Hmax_nonneg : 0 <= max).
  {
    rewrite Hmax_eq.
    apply p111_fold_max_nonneg.
  }
  unfold problem_111_spec_z.
  split.
  - unfold selected_values_111.
    rewrite length_map.
    reflexivity.
  - split.
    + unfold selected_values_111.
      apply Forall_forall.
      intros v Hv.
      apply in_map_iff in Hv as [z [Hzv Hz]].
      subst v.
      apply p111_selected_keys_In in Hz as [Hzrange _].
      specialize (Hbound_scan z Hzrange).
      lia.
    + unfold problem_111_spec.
      rewrite p111_list_ascii_of_string_z.
      rewrite p111_filter_spaces_ascii_of_z by exact Hinput_forall.
      set (letters_a := map ascii_of_z_111 (filter non_space_111 input)).
      assert (Hgetmax : get_max_count letters_a = Z.to_nat max).
      {
        unfold letters_a.
        apply (p111_get_max_count_eq input counts max); assumption.
      }
      assert (Hcount_ascii : forall z : Z,
        0 <= z < 256 ->
        Z.of_nat (count_char letters_a (ascii_of_z_111 z)) =
        Znth z counts 0).
      {
        intros z Hz.
        unfold letters_a.
        apply p111_count_ascii_counts with (max := max); assumption.
      }
      idtac "P111_SELECTED_SPEC_BEFORE_MATCH".
      destruct (nodup ascii_dec letters_a) as [|c0 cs] eqn:Hunique.
      * idtac "P111_SELECTED_SPEC_EMPTY_BRANCH".
        remember (selected_keys_111 counts max 256) as selected eqn:Hselected.
        destruct selected as [|z zs].
        -- reflexivity.
        -- exfalso.
           assert (Hzselected : In z (selected_keys_111 counts max 256)).
           { rewrite <- Hselected. left. reflexivity. }
           apply p111_selected_keys_In in Hzselected as [Hzrange [Hzcount Hmax_pos]].
           specialize (Hcount_ascii z Hzrange).
           rewrite Hzcount in Hcount_ascii.
           assert (Hcount_pos :
             (0 < count_char letters_a (ascii_of_z_111 z))%nat).
           {
             destruct (count_char letters_a (ascii_of_z_111 z)) eqn:Hcnt;
               simpl in Hcount_ascii; lia.
           }
           assert (Hin_letters_a : In (ascii_of_z_111 z) letters_a).
           {
             apply (proj2 (count_occ_In ascii_dec letters_a (ascii_of_z_111 z))).
             unfold count_char in Hcount_pos.
             exact Hcount_pos.
           }
           apply (proj2 (nodup_In ascii_dec letters_a (ascii_of_z_111 z)))
             in Hin_letters_a.
           rewrite Hunique in Hin_letters_a.
           contradiction.
      * idtac "P111_SELECTED_SPEC_NONEMPTY_BRANCH".
        split.
        -- idtac "P111_SELECTED_SPEC_SOUNDNESS".
           intros p Hin.
           unfold selected_values_111 in Hin.
           apply p111_zip_histogram_map_in in Hin as [z [Hzselected Hp]].
           subst p.
           apply p111_selected_keys_In in Hzselected as [Hzrange [Hzcount Hmax_pos]].
           specialize (Hcount_ascii z Hzrange).
           rewrite Hzcount in Hcount_ascii.
           split.
           ++ simpl.
              rewrite Hzcount, Hgetmax.
              reflexivity.
           ++ simpl.
              rewrite Hgetmax.
              apply Nat2Z.inj.
              rewrite Z2Nat.id by lia.
              exact Hcount_ascii.
        -- idtac "P111_SELECTED_SPEC_COMPLETENESS".
           intros c Hc Hcount.
           rewrite <- Hunique in Hc.
           apply (proj1 (nodup_In ascii_dec letters_a c)) in Hc.
           unfold letters_a in Hc.
           apply in_map_iff in Hc as [z [Hzc Hzletters]].
           subst c.
           idtac "P111_COMPLETENESS_AFTER_EXTRACT".
           assert (Hzrange : 0 <= z < 256).
           {
             rewrite Forall_forall in Hletters_forall.
             exact (Hletters_forall z Hzletters).
           }
           assert (Hcount_pos :
             (0 < count_char letters_a (ascii_of_z_111 z))%nat).
           {
             unfold count_char.
             apply (proj1 (count_occ_In ascii_dec letters_a (ascii_of_z_111 z))).
             unfold letters_a.
             apply in_map.
             exact Hzletters.
           }
           rewrite Hcount, Hgetmax in Hcount_pos.
           assert (Hmax_pos : 0 < max).
           {
             destruct max; simpl in Hcount_pos; lia.
           }
           idtac "P111_COMPLETENESS_AFTER_POS".
           specialize (Hcount_ascii z Hzrange).
           assert (Hzcount : Znth z counts 0 = max).
           {
             rewrite <- Hcount_ascii.
             rewrite Hcount, Hgetmax.
             rewrite Z2Nat.id by lia.
             reflexivity.
           }
           assert (Hzselected : In z (selected_keys_111 counts max 256)).
           {
             apply p111_selected_keys_In.
             split; [exact Hzrange|].
             split; [exact Hzcount|exact Hmax_pos].
           }
           idtac "P111_COMPLETENESS_AFTER_SELECTED".
           unfold selected_values_111.
           replace (ascii_of_z_111 z, get_max_count letters_a)
             with (ascii_of_z_111 z, Z.to_nat ((fun x => Znth x counts 0) z)).
           ++ apply (p111_zip_histogram_map_intro
                (selected_keys_111 counts max 256)
                (fun x => Znth x counts 0) z).
              exact Hzselected.
           ++ simpl.
              rewrite Hzcount, Hgetmax.
              idtac "P111_COMPLETENESS_BEFORE_FINAL_REFL".
              reflexivity.
Qed.

Lemma proof_of_histogram_safety_wit_15_split_goal_1 : histogram_safety_wit_15_split_goal_1.
Proof. Abort.

Lemma proof_of_histogram_safety_wit_15_split_goal_2 : histogram_safety_wit_15_split_goal_2.
Proof. Abort.

Lemma proof_of_histogram_safety_wit_15 : histogram_safety_wit_15.
Proof.
  pre_process.
  unfold problem_111_scan_state_z in PreH15.
  destruct PreH15 as [_ [_ Hcount_bound]].
  specialize (Hcount_bound (Znth i (c_string input) 0)).
  assert (0 <= Znth (Znth i (c_string input) 0) counts 0 <= i) by (apply Hcount_bound; lia).
  entailer!.
Qed.


Lemma proof_of_histogram_entail_wit_1_split_goal_1 : histogram_entail_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_histogram_entail_wit_1_split_goal_spatial : histogram_entail_wit_1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_histogram_entail_wit_1 : histogram_entail_wit_1.
Proof.
  pre_process.
  unfold zeros.
  simpl.
  unfold store_string.
  rewrite IntArray.seg_empty.
  match goal with
  | |- context [IntArray.undef_full ?p 256] =>
      sep_apply_l_atomic (IntArray.undef_full_to_undef_seg p 256)
  end.
  entailer!.
Qed.


Lemma proof_of_histogram_entail_wit_2_split_goal_1 : histogram_entail_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_histogram_entail_wit_2_split_goal_spatial : histogram_entail_wit_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_histogram_entail_wit_2 : histogram_entail_wit_2.
Proof.
  pre_process.
  unfold store_string.
  assert (app (zeros i) (cons 0 nil) = zeros (i + 1)) as Hzeros.
  {
    unfold zeros.
    change (cons 0 nil) with (repeat 0 1).
    rewrite <- repeat_app.
    replace (Z.to_nat i + 1)%nat with (Z.to_nat (i + 1)).
    - reflexivity.
    - rewrite Z2Nat.inj_add by lia. simpl. lia.
  }
  rewrite Hzeros.
  entailer!.
Qed.


Lemma proof_of_histogram_entail_wit_3_split_goal_1 : histogram_entail_wit_3_split_goal_1.
Proof. Abort.

Lemma proof_of_histogram_entail_wit_3_split_goal_2 : histogram_entail_wit_3_split_goal_2.
Proof. Abort.

Lemma proof_of_histogram_entail_wit_3_split_goal_3 : histogram_entail_wit_3_split_goal_3.
Proof. Abort.

Lemma proof_of_histogram_entail_wit_3_split_goal_spatial : histogram_entail_wit_3_split_goal_spatial.
Proof. Abort.

Lemma proof_of_histogram_entail_wit_3 : histogram_entail_wit_3.
Proof.
  pre_process.
  assert (i = 256) by lia.
  subst i.
  assert (Hlen : Zlength (zeros 256) = 256).
  {
    unfold zeros.
    rewrite Zlength_correct, repeat_length.
    lia.
  }
  assert (Hstrlen_nonneg : 0 <= string_length input).
  {
    unfold string_length.
    pose proof (Zlength_nonneg input).
    lia.
  }
  assert (Hcounts0 : counts_at_111 input 0 = zeros 256).
  {
    unfold counts_at_111, prefix_letters_111, count_byte_111, byte_domain_111, zeros.
    vm_compute.
    reflexivity.
  }
  assert (Hscan : problem_111_scan_state_z input 0 (zeros 256) max).
  {
    subst max.
    unfold problem_111_scan_state_z.
    split.
    - symmetry. exact Hcounts0.
    - split.
      + unfold max_count_z_111, zeros. vm_compute. reflexivity.
      + intros z Hz.
        unfold zeros.
        rewrite Znth_repeat_lt by lia.
        lia.
  }
  Exists (zeros 256).
  unfold store_string.
  rewrite IntArray.undef_seg_empty.
  match goal with
  | |- context [IntArray.seg ?p 0 256 (zeros 256)] =>
      sep_apply_l_atomic (IntArray.seg_to_full p 0 256 (zeros 256))
  end.
  replace (&( "count" ) + 0 * sizeof(INT)) with (&( "count" )) by lia.
  replace (256 - 0) with 256 by lia.
  entailer!.
Qed.


Lemma proof_of_histogram_entail_wit_4_1_split_goal_1 : histogram_entail_wit_4_1_split_goal_1.
Proof. Abort.

Lemma proof_of_histogram_entail_wit_4_1_split_goal_2 : histogram_entail_wit_4_1_split_goal_2.
Proof. Abort.

Lemma proof_of_histogram_entail_wit_4_1_split_goal_spatial : histogram_entail_wit_4_1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_histogram_entail_wit_4_1 : histogram_entail_wit_4_1.
Proof.
  pre_process.
  assert (Hfirstn_snoc_nat :
    forall (l : list Z) (n : nat) (d : Z),
      (n < length l)%nat ->
      firstn (S n) l = firstn n l ++ nth n l d :: nil).
  {
    induction l as [|a l IH]; intros [|n] d Hlt; simpl in *; try lia; auto.
    rewrite (IH n d) by lia.
    reflexivity.
  }
  assert (Hi_lt : i < string_length input).
  { eapply c_string_nonzero_index_lt; eauto; lia. }
  assert (Hnatlt : (Z.to_nat i < length input)%nat).
  {
    apply Nat2Z.inj_lt.
    rewrite Z2Nat.id by lia.
    rewrite <- Zlength_correct.
    unfold string_length in Hi_lt.
    exact Hi_lt.
  }
  assert (Hci : Znth i input 0 = 32).
  {
    rewrite <- (c_string_Znth_inside input i 0) by lia.
    exact PreH1.
  }
  assert (Hfirstn :
    firstn (Z.to_nat (i + 1)) input =
    firstn (Z.to_nat i) input ++ Znth i input 0 :: nil).
  {
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)).
    - rewrite (Hfirstn_snoc_nat input (Z.to_nat i) 0) by exact Hnatlt.
      unfold Znth.
      reflexivity.
    - rewrite Z2Nat.inj_add by lia. simpl. lia.
  }
  assert (Hprefix :
    prefix_letters_111 input (i + 1) = prefix_letters_111 input i).
  {
    unfold prefix_letters_111.
    rewrite Hfirstn.
    rewrite filter_app.
    rewrite Hci.
    unfold non_space_111.
    simpl.
    rewrite app_nil_r.
    reflexivity.
  }
  destruct PreH12 as [Hcounts [Hmax Hbound]].
  assert (Hscan_next : problem_111_scan_state_z input (i + 1) counts_2 max).
  {
    unfold problem_111_scan_state_z.
    split.
    - rewrite Hcounts.
      unfold counts_at_111, count_byte_111.
      rewrite Hprefix.
      reflexivity.
    - split; [exact Hmax|].
      intros z Hz.
      specialize (Hbound z Hz).
      lia.
  }
  Exists counts_2.
  entailer!.
Qed.


Lemma proof_of_histogram_entail_wit_4_2_split_goal_1 : histogram_entail_wit_4_2_split_goal_1.
Proof. Abort.

Lemma proof_of_histogram_entail_wit_4_2_split_goal_2 : histogram_entail_wit_4_2_split_goal_2.
Proof. Abort.

Lemma proof_of_histogram_entail_wit_4_2_split_goal_spatial : histogram_entail_wit_4_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_histogram_entail_wit_4_2 : histogram_entail_wit_4_2.
Proof.
  pre_process.
  match goal with
  | Hrange : forall k : Z, 0 <= k < string_length input -> 0 <= Znth k input 0 < 256,
    Hge : Znth i (c_string input) 0 >= 256,
    Hnz : Znth i (c_string input) 0 <> 0 |- _ =>
      assert (Hi_lt : i < string_length input)
        by (eapply c_string_nonzero_index_lt; eauto; lia);
      assert (Hcin : Znth i (c_string input) 0 = Znth i input 0)
        by (apply c_string_Znth_inside; lia);
      pose proof (Hrange i ltac:(lia)) as Hbyte;
      rewrite Hcin in Hge;
      lia
  end.
Qed.


Lemma proof_of_histogram_entail_wit_4_3_split_goal_1 : histogram_entail_wit_4_3_split_goal_1.
Proof. Abort.

Lemma proof_of_histogram_entail_wit_4_3_split_goal_2 : histogram_entail_wit_4_3_split_goal_2.
Proof. Abort.

Lemma proof_of_histogram_entail_wit_4_3_split_goal_spatial : histogram_entail_wit_4_3_split_goal_spatial.
Proof. Abort.

Lemma proof_of_histogram_entail_wit_4_3 : histogram_entail_wit_4_3.
Proof.
  pre_process.
  match goal with
  | Hrange : forall k : Z, 0 <= k < string_length input -> 0 <= Znth k input 0 < 256,
    Hlt : 0 > Znth i (c_string input) 0,
    Hnz : Znth i (c_string input) 0 <> 0 |- _ =>
      assert (Hi_lt : i < string_length input)
        by (eapply c_string_nonzero_index_lt; eauto; lia);
      assert (Hcin : Znth i (c_string input) 0 = Znth i input 0)
        by (apply c_string_Znth_inside; lia);
      pose proof (Hrange i ltac:(lia)) as Hbyte;
      rewrite Hcin in Hlt;
      lia
  end.
Qed.


Lemma proof_of_histogram_entail_wit_4_4_split_goal_1 : histogram_entail_wit_4_4_split_goal_1.
Proof. Abort.

Lemma proof_of_histogram_entail_wit_4_4_split_goal_2 : histogram_entail_wit_4_4_split_goal_2.
Proof. Abort.

Lemma proof_of_histogram_entail_wit_4_4_split_goal_3 : histogram_entail_wit_4_4_split_goal_3.
Proof. Abort.

Lemma proof_of_histogram_entail_wit_4_4_split_goal_spatial : histogram_entail_wit_4_4_split_goal_spatial.
Proof. Abort.

Lemma proof_of_histogram_entail_wit_4_4 : histogram_entail_wit_4_4.
Proof.
  pre_process.
  set (cur := Znth i (c_string input) 0).
  assert (Hi_lt : i < string_length input)
    by (eapply c_string_nonzero_index_lt; eauto; lia).
  assert (Hcur_input : cur = Znth i input 0).
  {
    unfold cur.
    apply c_string_Znth_inside; lia.
  }
  assert (Hscan_next :
    problem_111_scan_state_z input (i + 1)
      (replace_Znth cur (Znth cur counts_2 0 + 1) counts_2) max).
  {
    eapply p111_scan_state_keep_max; eauto; unfold cur in *; lia.
  }
  assert (Hnew_len :
    Zlength (replace_Znth cur (Znth cur counts_2 0 + 1) counts_2) = 256).
  { rewrite Zlength_replace_Znth, PreH15. reflexivity. }
  Exists (replace_Znth cur (Znth cur counts_2 0 + 1) counts_2).
  unfold cur in *.
  entailer!.
Qed.


Lemma proof_of_histogram_entail_wit_4_5_split_goal_1 : histogram_entail_wit_4_5_split_goal_1.
Proof. Abort.

Lemma proof_of_histogram_entail_wit_4_5_split_goal_2 : histogram_entail_wit_4_5_split_goal_2.
Proof. Abort.

Lemma proof_of_histogram_entail_wit_4_5_split_goal_3 : histogram_entail_wit_4_5_split_goal_3.
Proof. Abort.

Lemma proof_of_histogram_entail_wit_4_5_split_goal_4 : histogram_entail_wit_4_5_split_goal_4.
Proof. Abort.

Lemma proof_of_histogram_entail_wit_4_5_split_goal_spatial : histogram_entail_wit_4_5_split_goal_spatial.
Proof. Abort.

Lemma proof_of_histogram_entail_wit_4_5 : histogram_entail_wit_4_5.
Proof.
  pre_process.
  set (cur := Znth i (c_string input) 0).
  set (new_counts := replace_Znth cur (Znth cur counts 0 + 1) counts).
  set (new_max := Znth cur new_counts 0).
  assert (Hi_lt : i < string_length input)
    by (eapply c_string_nonzero_index_lt; eauto; lia).
  assert (Hcur_input : cur = Znth i input 0).
  {
    unfold cur.
    apply c_string_Znth_inside; lia.
  }
  assert (Hscan_next :
    problem_111_scan_state_z input (i + 1) new_counts new_max).
  {
    unfold new_counts, new_max.
    eapply p111_scan_state_raise_max; eauto; unfold cur in *; lia.
  }
  assert (Hnew_bound : 0 <= new_max <= i + 1).
  {
    pose proof Hscan_next as Hscan_tmp.
    unfold problem_111_scan_state_z in Hscan_tmp.
    destruct Hscan_tmp as [_ [_ Hbound]].
    unfold new_max.
    apply Hbound.
    unfold cur; lia.
  }
  assert (Hnew_len : Zlength new_counts = 256).
  { unfold new_counts. rewrite Zlength_replace_Znth, PreH15. reflexivity. }
  Exists new_counts.
  unfold cur, new_counts, new_max in *.
  entailer!.
Qed.


Lemma proof_of_histogram_entail_wit_6 : histogram_entail_wit_6.
Proof.
  pre_process.
  assert (Hi_eq : i = string_length input)
    by (eapply c_string_zero_index_eq_length; eauto; lia).
  subst i.
  subst size.
  sep_apply_l_atomic (CharArray.undef_full_to_undef_seg keys 256).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg values 256).
  Exists (@nil Z).
  Exists (@nil Z).
  Exists counts_2.
  unfold problem_111_output_prefix_z, selected_keys_111, selected_values_111.
  simpl.
  rewrite CharArray.seg_empty.
  rewrite IntArray.seg_empty.
  entailer!.
Qed.


Lemma proof_of_histogram_entail_wit_7_1_split_goal_1 : histogram_entail_wit_7_1_split_goal_1.
Proof. Abort.

Lemma proof_of_histogram_entail_wit_7_1 : histogram_entail_wit_7_1.
Proof.
  pre_process.
  assert (Hpred :
    (Z.eqb (Znth ch counts_2 0) max && Z.ltb 0 max)%bool = false).
  {
    rewrite PreH2.
    replace (Z.eqb max max) with true by (symmetry; apply Z.eqb_eq; reflexivity).
    replace (Z.ltb 0 max) with false by (symmetry; apply Z.ltb_ge; lia).
    reflexivity.
  }
  assert (Hprefix_next :
    problem_111_output_prefix_z counts_2 max (ch + 1) key_list_2 value_list_2).
  { eapply p111_output_prefix_skip; eauto; lia. }
  Exists value_list_2.
  Exists key_list_2.
  Exists counts_2.
  entailer!.
Qed.


Lemma proof_of_histogram_entail_wit_7_2_split_goal_1 : histogram_entail_wit_7_2_split_goal_1.
Proof. Abort.

Lemma proof_of_histogram_entail_wit_7_2 : histogram_entail_wit_7_2.
Proof.
  pre_process.
  assert (Hpred :
    (Z.eqb (Znth ch counts_2 0) max && Z.ltb 0 max)%bool = false).
  {
    replace (Z.eqb (Znth ch counts_2 0) max) with false
      by (symmetry; apply Z.eqb_neq; exact PreH1).
    reflexivity.
  }
  assert (Hprefix_next :
    problem_111_output_prefix_z counts_2 max (ch + 1) key_list_2 value_list_2).
  { eapply p111_output_prefix_skip; eauto; lia. }
  Exists value_list_2.
  Exists key_list_2.
  Exists counts_2.
  entailer!.
Qed.


Lemma proof_of_histogram_entail_wit_7_3_split_goal_1 : histogram_entail_wit_7_3_split_goal_1.
Proof. Abort.

Lemma proof_of_histogram_entail_wit_7_3_split_goal_2 : histogram_entail_wit_7_3_split_goal_2.
Proof. Abort.

Lemma proof_of_histogram_entail_wit_7_3_split_goal_3 : histogram_entail_wit_7_3_split_goal_3.
Proof. Abort.

Lemma proof_of_histogram_entail_wit_7_3 : histogram_entail_wit_7_3.
Proof.
  pre_process.
  assert (Hpred :
    (Z.eqb (Znth ch counts_2 0) max && Z.ltb 0 max)%bool = true).
  {
    rewrite PreH2.
    replace (Z.eqb max max) with true by (symmetry; apply Z.eqb_eq; reflexivity).
    replace (Z.ltb 0 max) with true by (symmetry; apply Z.ltb_lt; lia).
    reflexivity.
  }
  assert (Hprefix_next :
    problem_111_output_prefix_z counts_2 max (ch + 1)
      (app key_list_2 (ch :: nil))
      (app value_list_2 ((Znth ch counts_2 0) :: nil))).
  { eapply p111_output_prefix_take; eauto; lia. }
  assert (Hvalue_len_next :
    Zlength (app value_list_2 ((Znth ch counts_2 0) :: nil)) = size + 1).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil, PreH17. lia. }
  assert (Hkey_len_next :
    Zlength (app key_list_2 (ch :: nil)) = size + 1).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil, PreH16. lia. }
  Exists (app value_list_2 ((Znth ch counts_2 0) :: nil)).
  Exists (app key_list_2 (ch :: nil)).
  Exists counts_2.
  rewrite Zlength_app, Zlength_cons, Zlength_nil.
  entailer!.
Qed.


Lemma proof_of_histogram_return_wit_1 : histogram_return_wit_1.
Proof.
  pre_process.
  assert (Hch_eq : ch = 256) by lia.
  subst ch.
  eapply derivable1_trans; [|apply derivable1_orp_intros2].
  Exists value_list_2.
  Exists key_list_2.
  Exists size_2.
  Exists values_2.
  Exists keys_2.
  assert (Hspec : problem_111_spec_z input key_list_2 value_list_2).
  {
    destruct PreH15 as [Hkeys Hvalues].
    rewrite Hkeys, Hvalues.
    apply p111_selected_spec_z; assumption.
  }
  clear PreH4 PreH5 PreH7 PreH8 PreH9 PreH10 PreH15.
  idtac "P111_RETURN_BEFORE_ENTAILER".
  entailer!.
Qed.
