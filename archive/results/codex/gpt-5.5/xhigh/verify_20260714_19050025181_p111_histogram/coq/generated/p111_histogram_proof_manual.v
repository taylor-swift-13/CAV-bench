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
From SimpleC.EE.CAV.verify_20260714_19050025181_p111_histogram Require Import p111_histogram_goal.
From SimpleC.EE.CAV.verify_20260714_19050025181_p111_histogram Require Import p111_histogram_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p111_histogram.
Local Open Scope sac.

Lemma proof_of_histogram_safety_wit_17 : histogram_safety_wit_17.
Proof.
  pre_process; entailer!;
    unfold problem_111_scan_state_z in PreH19;
    destruct PreH19 as (_ & _ & Hcount_bound);
    assert (0 <= current < 256) by lia;
    specialize (Hcount_bound current H);
    lia.
Qed.

Lemma proof_of_histogram_entail_wit_1 : histogram_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  unfold store_string.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg (&( "count")) 256).
  rewrite IntArray.seg_empty.
  entailer!.
Qed.

Lemma proof_of_histogram_entail_wit_2 : histogram_entail_wit_2.
Proof.
  pre_process.
  Exists (count_prefix_2 +:: 0).
  unfold store_string.
  entailer!.
  - intros k Hk.
    destruct (Z_lt_ge_dec k i).
    + rewrite app_Znth1 by (rewrite PreH14; lia).
      apply PreH15; lia.
    + assert (k = i) by lia; subst k.
      rewrite app_Znth2 by (rewrite PreH14; lia).
      rewrite PreH14.
      replace (i - i) with 0 by lia.
      simpl. reflexivity.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil.
    lia.
Qed.

Lemma proof_of_histogram_entail_wit_3 : histogram_entail_wit_3.
Proof.
  pre_process.
  assert (Hi : i = 256) by lia.
  assert (Hlen : Zlength count_prefix = 256) by lia.
  assert (Hzeros : count_prefix = repeat_Z 0 256).
  {
    apply (proj2 (list_eq_ext count_prefix (repeat_Z 0 256) 0)).
    split.
    - rewrite Hlen.
      unfold repeat_Z.
      rewrite Zlength_correct, repeat_length.
      reflexivity.
    - intros k Hk.
      rewrite PreH14 by lia.
      unfold repeat_Z.
      rewrite Znth_repeat.
      reflexivity.
  }
  Exists count_prefix.
  entailer!.
  - rewrite Hi.
    rewrite IntArray.undef_seg_empty.
    sep_apply_l_atomic (IntArray.seg_to_full (&( "count")) 0 256 count_prefix).
    replace (&( "count") + 0 * sizeof (INT)) with (&( "count")) by (simpl; lia).
    replace (256 - 0) with 256 by lia.
    cancel.
  - unfold problem_111_scan_state_z.
    split.
    + rewrite Hzeros.
      unfold counts_at_111, prefix_letters_111, byte_domain_111, count_byte_111.
      vm_compute. reflexivity.
    + split.
      * subst max.
        rewrite Hzeros.
        unfold max_count_z_111, repeat_Z.
        vm_compute. reflexivity.
      * intros z Hz.
        rewrite Hzeros.
        unfold repeat_Z.
        rewrite Znth_repeat.
        lia.
  - intros k Hk.
    apply PreH14.
    lia.
Qed.

Lemma proof_of_histogram_entail_wit_4 : histogram_entail_wit_4.
Proof.
  pre_process.
  Exists counts_2.
  entailer!.
  unfold string_length.
  apply Zlength_nonneg.
Qed.

Lemma proof_of_histogram_entail_wit_5 : histogram_entail_wit_5.
Proof.
  pre_process.
  assert (Hlt : i < string_length input).
  { eapply c_string_nonzero_index_lt; eauto. }
  assert (Hcin : Znth i (c_string input) 0 = Znth i input 0).
  { apply c_string_Znth_inside. lia. }
  pose proof (PreH5 i ltac:(lia)) as Hbound.
  Exists counts_2.
  entailer!.
Qed.

Lemma proof_of_histogram_entail_wit_6 : histogram_entail_wit_6.
Proof.
  pre_process.
  Exists counts_2 (replace_Znth current (Znth current counts_2 0 + 1) counts_2).
  entailer!.
Qed.

Lemma proof_of_histogram_entail_wit_7_1 : histogram_entail_wit_7_1.
Proof.
  pre_process.
  assert (Hfirstn_succ_nat :
    forall (A : Type) (l : list A) (n : nat) (d : A),
      (n < length l)%nat ->
      firstn (S n) l = firstn n l ++ nth n l d :: nil).
  {
    intros A l.
    induction l as [|a tl IH]; intros [|n] d Hn; simpl in *; try lia.
    - reflexivity.
    - rewrite (IH n d) by lia.
      reflexivity.
  }
  assert (Hfirstn_succ_Z :
    forall (l : list Z) (idx : Z),
      0 <= idx < Zlength l ->
      firstn (Z.to_nat (idx + 1)) l =
      firstn (Z.to_nat idx) l ++ Znth idx l 0 :: nil).
  {
    intros l idx Hidx.
    replace (Z.to_nat (idx + 1)) with (S (Z.to_nat idx)).
    2: {
      replace (idx + 1) with (Z.succ idx) by lia.
      rewrite Z2Nat.inj_succ by lia.
      reflexivity.
    }
    unfold Znth.
    apply Hfirstn_succ_nat.
    apply Nat2Z.inj_lt.
    rewrite Z2Nat.id by lia.
    rewrite <- Zlength_correct.
    lia.
  }
  assert (Hbyte_domain_Znth :
    forall k, 0 <= k < 256 -> Znth k byte_domain_111 0 = k).
  {
    intros k Hk.
    unfold byte_domain_111, Znth.
    rewrite (@nth_indep Z (map Z.of_nat (seq 0 256)) (Z.to_nat k) 0 (Z.of_nat 0)).
    2: { rewrite length_map, seq_length. apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia. lia. }
    rewrite map_nth.
    rewrite seq_nth.
    - change (Z.of_nat (Z.to_nat k) = k).
      apply Z2Nat.id. lia.
    - apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia. lia.
  }
  assert (Hcounts_at_Znth :
    forall inp idx k,
      0 <= k < 256 ->
      Znth k (counts_at_111 inp idx) 0 =
      count_byte_111 (prefix_letters_111 inp idx) k).
  {
    intros inp idx k Hk.
    unfold counts_at_111, Znth.
    rewrite (@nth_indep Z (map (count_byte_111 (prefix_letters_111 inp idx)) byte_domain_111)
               (Z.to_nat k) 0 (count_byte_111 (prefix_letters_111 inp idx) 0)).
    2: {
      rewrite length_map.
      unfold byte_domain_111.
      rewrite length_map, seq_length.
      apply Nat2Z.inj_lt.
      rewrite Z2Nat.id by lia.
      lia.
    }
    rewrite map_nth.
    change (nth (Z.to_nat k) byte_domain_111 0) with (Znth k byte_domain_111 0).
    rewrite Hbyte_domain_Znth by lia.
    reflexivity.
  }
  assert (Hcounts_at_Zlength :
    forall inp idx, Zlength (counts_at_111 inp idx) = 256).
  {
    intros.
    unfold counts_at_111, byte_domain_111.
    rewrite !Zlength_correct, !length_map, seq_length.
    reflexivity.
  }
  assert (Hprefix_letters_step :
    prefix_letters_111 input (i + 1) =
    prefix_letters_111 input i ++ current :: nil).
  {
    unfold prefix_letters_111.
    rewrite Hfirstn_succ_Z by (unfold string_length in PreH12; lia).
    rewrite filter_app.
    simpl.
    assert (Hnonspace : non_space_111 current = true).
    { unfold non_space_111. apply Bool.negb_true_iff. apply Z.eqb_neq. exact PreH14. }
    rewrite <- PreH13.
    rewrite Hnonspace.
    reflexivity.
  }
  assert (Hcount_byte_step :
    forall letters z,
      count_byte_111 (letters ++ current :: nil) z =
      if Z.eq_dec current z
      then count_byte_111 letters z + 1
      else count_byte_111 letters z).
  {
    intros.
    unfold count_byte_111.
    rewrite count_occ_app.
    simpl.
    destruct (Z.eq_dec current z); lia.
  }
  unfold problem_111_scan_state_z in PreH19.
  destruct PreH19 as (Hcounts & Hmax & Hbounds).
  assert (Hcounts_step : counts_next_2 = counts_at_111 input (i + 1)).
  {
    subst counts_next_2.
    rewrite Hcounts.
    apply (proj2 (list_eq_ext _ _ 0)).
    split.
    - rewrite Zlength_replace_Znth.
      repeat rewrite Hcounts_at_Zlength.
      reflexivity.
    - intros k Hk.
      rewrite Zlength_replace_Znth in Hk.
      rewrite Hcounts_at_Zlength in Hk.
      destruct (Z.eq_dec current k) as [Heq | Hneq].
      + subst k.
        rewrite Znth_replace_Znth_Same.
        2: { rewrite Hcounts_at_Zlength. lia. }
        rewrite !Hcounts_at_Znth by lia.
        rewrite Hprefix_letters_step.
        rewrite Hcount_byte_step.
        destruct (Z.eq_dec current current); [lia | contradiction].
      + rewrite Znth_replace_Znth_Diff.
        2: { rewrite Hcounts_at_Zlength. lia. }
        2: { rewrite Hcounts_at_Zlength. lia. }
        2: lia.
        rewrite !Hcounts_at_Znth by lia.
        rewrite Hprefix_letters_step.
        rewrite Hcount_byte_step.
        destruct (Z.eq_dec current k); [contradiction | reflexivity].
  }
  assert (Hmax_nonneg : forall l, 0 <= max_count_z_111 l).
  {
    induction l as [|a tl IH]; simpl; unfold max_count_z_111 in *; simpl in *; lia.
  }
  assert (Hmax_ub :
    forall l k, 0 <= k < Zlength l -> Znth k l 0 <= max_count_z_111 l).
  {
    induction l as [|a tl IH]; intros k Hk.
    - rewrite Zlength_correct in Hk. simpl in Hk. lia.
    - destruct (Z.eq_dec k 0) as [-> | Hnz].
      + rewrite Znth0_cons. unfold max_count_z_111. simpl. lia.
      + assert (k > 0) by lia.
        rewrite Znth_cons by lia.
        unfold max_count_z_111. simpl. fold (max_count_z_111 tl).
        assert (Hrange_tl : 0 <= k - 1 < Zlength tl).
        { rewrite !Zlength_correct in *. simpl in Hk. lia. }
        specialize (IH (k - 1) Hrange_tl).
        lia.
  }
  assert (Hmax_le :
    forall l m,
      0 <= m ->
      (forall k, 0 <= k < Zlength l -> Znth k l 0 <= m) ->
      max_count_z_111 l <= m).
  {
    induction l as [|a tl IH]; intros m Hm Hall.
    - unfold max_count_z_111. simpl. lia.
    - unfold max_count_z_111. simpl. fold (max_count_z_111 tl).
      apply Z.max_lub.
      + specialize (Hall 0).
        rewrite Znth0_cons in Hall.
        apply Hall.
        rewrite Zlength_correct. simpl. lia.
      + apply IH; auto.
        intros k Hk.
        specialize (Hall (k + 1)).
        rewrite Znth_cons in Hall by lia.
        replace (k + 1 - 1) with k in Hall by lia.
        apply Hall.
        rewrite !Zlength_correct in *. simpl. lia.
  }
  assert (Hmax_mono :
    forall l1 l2,
      Zlength l1 = Zlength l2 ->
      (forall k, 0 <= k < Zlength l1 -> Znth k l1 0 <= Znth k l2 0) ->
      max_count_z_111 l1 <= max_count_z_111 l2).
  {
    intros l1 l2 Hlen Hpoint.
    apply Hmax_le.
    - apply Hmax_nonneg.
    - intros k Hk.
      specialize (Hpoint k Hk).
      eapply Z.le_trans; [exact Hpoint|].
      apply Hmax_ub.
      rewrite <- Hlen.
      exact Hk.
  }
  Exists counts_next_2.
  entailer!.
  - split.
    + exact Hcounts_step.
    + split.
      * subst counts_next_2.
        apply Z.le_antisymm.
        -- rewrite Hmax.
           apply Hmax_mono.
           ++ rewrite Zlength_replace_Znth. reflexivity.
           ++ intros k Hk.
              destruct (Z.eq_dec k current) as [-> | Hneq].
              ** rewrite Znth_replace_Znth_Same by (rewrite Hcounts, Hcounts_at_Zlength; lia).
                 lia.
              ** rewrite Znth_replace_Znth_Diff.
                 2: { rewrite Hcounts, Hcounts_at_Zlength; lia. }
                 2: { exact Hk. }
                 2: lia.
                 lia.
        -- apply Hmax_le.
           ++ rewrite Hmax. apply Hmax_nonneg.
           ++ intros k Hk.
              destruct (Z.eq_dec k current) as [-> | Hneq].
              ** exact PreH1.
              ** rewrite Znth_replace_Znth_Diff.
                 2: { rewrite Hcounts, Hcounts_at_Zlength; lia. }
                 2: {
                   rewrite Zlength_replace_Znth in Hk.
                   rewrite Hcounts, Hcounts_at_Zlength in Hk.
                   rewrite Hcounts, Hcounts_at_Zlength; lia.
                 }
                 2: lia.
                 rewrite Hmax.
                 apply Hmax_ub.
                 rewrite Hcounts, Hcounts_at_Zlength.
                 rewrite Zlength_replace_Znth in Hk.
                 rewrite Hcounts, Hcounts_at_Zlength in Hk.
                 lia.
      * subst counts_next_2.
        intros z Hz.
        destruct (Z.eq_dec z current) as [-> | Hneq].
        -- rewrite Znth_replace_Znth_Same by (rewrite Hcounts, Hcounts_at_Zlength; lia).
           specialize (Hbounds current ltac:(lia)).
           lia.
        -- rewrite Znth_replace_Znth_Diff.
           2: { rewrite Hcounts, Hcounts_at_Zlength; lia. }
           2: { rewrite Hcounts, Hcounts_at_Zlength; lia. }
           2: lia.
           specialize (Hbounds z Hz).
           lia.
  - intros k Hk.
    destruct (Z_lt_ge_dec k i).
    + apply PreH18.
      lia.
    + assert (k = i) by lia.
      subst k.
      unfold valid_string in PreH3.
      destruct PreH3 as [_ Hno].
      apply Hno.
      unfold string_length in PreH12.
      lia.
Qed.

Lemma proof_of_histogram_entail_wit_7_2 : histogram_entail_wit_7_2.
Proof.
  pre_process.
  assert (Hfirstn_succ_nat :
    forall (A : Type) (l : list A) (n : nat) (d : A),
      (n < length l)%nat ->
      firstn (S n) l = firstn n l ++ nth n l d :: nil).
  {
    intros A l.
    induction l as [|a tl IH]; intros [|n] d Hn; simpl in *; try lia.
    - reflexivity.
    - rewrite (IH n d) by lia.
      reflexivity.
  }
  assert (Hfirstn_succ_Z :
    forall (l : list Z) (idx : Z),
      0 <= idx < Zlength l ->
      firstn (Z.to_nat (idx + 1)) l =
      firstn (Z.to_nat idx) l ++ Znth idx l 0 :: nil).
  {
    intros l idx Hidx.
    replace (Z.to_nat (idx + 1)) with (S (Z.to_nat idx)).
    2: {
      replace (idx + 1) with (Z.succ idx) by lia.
      rewrite Z2Nat.inj_succ by lia.
      reflexivity.
    }
    unfold Znth.
    apply Hfirstn_succ_nat.
    apply Nat2Z.inj_lt.
    rewrite Z2Nat.id by lia.
    rewrite <- Zlength_correct.
    lia.
  }
  assert (Hbyte_domain_Znth :
    forall k, 0 <= k < 256 -> Znth k byte_domain_111 0 = k).
  {
    intros k Hk.
    unfold byte_domain_111, Znth.
    rewrite (@nth_indep Z (map Z.of_nat (seq 0 256)) (Z.to_nat k) 0 (Z.of_nat 0)).
    2: { rewrite length_map, seq_length. apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia. lia. }
    rewrite map_nth.
    rewrite seq_nth.
    - change (Z.of_nat (Z.to_nat k) = k).
      apply Z2Nat.id. lia.
    - apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia. lia.
  }
  assert (Hcounts_at_Znth :
    forall inp idx k,
      0 <= k < 256 ->
      Znth k (counts_at_111 inp idx) 0 =
      count_byte_111 (prefix_letters_111 inp idx) k).
  {
    intros inp idx k Hk.
    unfold counts_at_111, Znth.
    rewrite (@nth_indep Z (map (count_byte_111 (prefix_letters_111 inp idx)) byte_domain_111)
               (Z.to_nat k) 0 (count_byte_111 (prefix_letters_111 inp idx) 0)).
    2: {
      rewrite length_map.
      unfold byte_domain_111.
      rewrite length_map, seq_length.
      apply Nat2Z.inj_lt.
      rewrite Z2Nat.id by lia.
      lia.
    }
    rewrite map_nth.
    change (nth (Z.to_nat k) byte_domain_111 0) with (Znth k byte_domain_111 0).
    rewrite Hbyte_domain_Znth by lia.
    reflexivity.
  }
  assert (Hcounts_at_Zlength :
    forall inp idx, Zlength (counts_at_111 inp idx) = 256).
  {
    intros.
    unfold counts_at_111, byte_domain_111.
    rewrite !Zlength_correct, !length_map, seq_length.
    reflexivity.
  }
  assert (Hprefix_letters_step :
    prefix_letters_111 input (i + 1) =
    prefix_letters_111 input i ++ current :: nil).
  {
    unfold prefix_letters_111.
    rewrite Hfirstn_succ_Z by (unfold string_length in PreH12; lia).
    rewrite filter_app.
    simpl.
    assert (Hnonspace : non_space_111 current = true).
    { unfold non_space_111. apply Bool.negb_true_iff. apply Z.eqb_neq. exact PreH14. }
    rewrite <- PreH13.
    rewrite Hnonspace.
    reflexivity.
  }
  assert (Hcount_byte_step :
    forall letters z,
      count_byte_111 (letters ++ current :: nil) z =
      if Z.eq_dec current z
      then count_byte_111 letters z + 1
      else count_byte_111 letters z).
  {
    intros.
    unfold count_byte_111.
    rewrite count_occ_app.
    simpl.
    destruct (Z.eq_dec current z); lia.
  }
  unfold problem_111_scan_state_z in PreH19.
  destruct PreH19 as (Hcounts & Hmax & Hbounds).
  assert (Hcounts_step : counts_next = counts_at_111 input (i + 1)).
  {
    subst counts_next.
    rewrite Hcounts.
    apply (proj2 (list_eq_ext _ _ 0)).
    split.
    - rewrite Zlength_replace_Znth.
      repeat rewrite Hcounts_at_Zlength.
      reflexivity.
    - intros k Hk.
      rewrite Zlength_replace_Znth in Hk.
      rewrite Hcounts_at_Zlength in Hk.
      destruct (Z.eq_dec current k) as [Heq | Hneq].
      + subst k.
        rewrite Znth_replace_Znth_Same.
        2: { rewrite Hcounts_at_Zlength. lia. }
        rewrite !Hcounts_at_Znth by lia.
        rewrite Hprefix_letters_step.
        rewrite Hcount_byte_step.
        destruct (Z.eq_dec current current); [lia | contradiction].
      + rewrite Znth_replace_Znth_Diff.
        2: { rewrite Hcounts_at_Zlength. lia. }
        2: { rewrite Hcounts_at_Zlength. lia. }
        2: lia.
        rewrite !Hcounts_at_Znth by lia.
        rewrite Hprefix_letters_step.
        rewrite Hcount_byte_step.
        destruct (Z.eq_dec current k); [contradiction | reflexivity].
  }
  assert (Hmax_nonneg : forall l, 0 <= max_count_z_111 l).
  {
    induction l as [|a tl IH]; simpl; unfold max_count_z_111 in *; simpl in *; lia.
  }
  assert (Hmax_ub :
    forall l k, 0 <= k < Zlength l -> Znth k l 0 <= max_count_z_111 l).
  {
    induction l as [|a tl IH]; intros k Hk.
    - rewrite Zlength_correct in Hk. simpl in Hk. lia.
    - destruct (Z.eq_dec k 0) as [-> | Hnz].
      + rewrite Znth0_cons. unfold max_count_z_111. simpl. lia.
      + assert (k > 0) by lia.
        rewrite Znth_cons by lia.
        unfold max_count_z_111. simpl. fold (max_count_z_111 tl).
        assert (Hrange_tl : 0 <= k - 1 < Zlength tl).
        { rewrite !Zlength_correct in *. simpl in Hk. lia. }
        specialize (IH (k - 1) Hrange_tl).
        lia.
  }
  assert (Hmax_le :
    forall l m,
      0 <= m ->
      (forall k, 0 <= k < Zlength l -> Znth k l 0 <= m) ->
      max_count_z_111 l <= m).
  {
    induction l as [|a tl IH]; intros m Hm Hall.
    - unfold max_count_z_111. simpl. lia.
    - unfold max_count_z_111. simpl. fold (max_count_z_111 tl).
      apply Z.max_lub.
      + specialize (Hall 0).
        rewrite Znth0_cons in Hall.
        apply Hall.
        rewrite Zlength_correct. simpl. lia.
      + apply IH; auto.
        intros k Hk.
        specialize (Hall (k + 1)).
        rewrite Znth_cons in Hall by lia.
        replace (k + 1 - 1) with k in Hall by lia.
        apply Hall.
        rewrite !Zlength_correct in *. simpl. lia.
  }
  Exists counts_next.
  entailer!.
  - split.
    + exact Hcounts_step.
    + split.
      * subst counts_next.
        apply Z.le_antisymm.
        -- apply Hmax_ub.
           rewrite Zlength_replace_Znth, Hcounts, Hcounts_at_Zlength.
           lia.
        -- apply Hmax_le.
           ++ rewrite Znth_replace_Znth_Same by (rewrite Hcounts, Hcounts_at_Zlength; lia).
              specialize (Hbounds current ltac:(lia)).
              lia.
           ++ intros k Hk.
              destruct (Z.eq_dec k current) as [-> | Hneq].
              ** lia.
              ** rewrite Znth_replace_Znth_Diff.
                 2: { rewrite Hcounts, Hcounts_at_Zlength; lia. }
                 2: {
                   rewrite Zlength_replace_Znth in Hk.
                   rewrite Hcounts, Hcounts_at_Zlength in Hk.
                   rewrite Hcounts, Hcounts_at_Zlength; lia.
                 }
                 2: lia.
                 eapply Z.le_trans.
                 --- rewrite Hmax.
                     apply Hmax_ub.
                     rewrite Hcounts, Hcounts_at_Zlength.
                     rewrite Zlength_replace_Znth in Hk.
                     rewrite Hcounts, Hcounts_at_Zlength in Hk.
                     lia.
                 --- lia.
      * subst counts_next.
        intros z Hz.
        destruct (Z.eq_dec z current) as [-> | Hneq].
        -- rewrite Znth_replace_Znth_Same by (rewrite Hcounts, Hcounts_at_Zlength; lia).
           specialize (Hbounds current ltac:(lia)).
           lia.
        -- rewrite Znth_replace_Znth_Diff.
           2: { rewrite Hcounts, Hcounts_at_Zlength; lia. }
           2: { rewrite Hcounts, Hcounts_at_Zlength; lia. }
           2: lia.
           specialize (Hbounds z Hz).
           lia.
  - intros k Hk.
    destruct (Z_lt_ge_dec k i).
    + apply PreH18.
      lia.
    + assert (k = i) by lia.
      subst k.
      unfold valid_string in PreH3.
      destruct PreH3 as [_ Hno].
      apply Hno.
      unfold string_length in PreH12.
      lia.
Qed.

Lemma proof_of_histogram_entail_wit_8 : histogram_entail_wit_8.
Proof.
  pre_process.
  assert (Hlt : i < string_length input).
  { eapply c_string_nonzero_index_lt; eauto. }
  assert (Hchar : Znth i input 0 = 32).
  {
    pose proof (c_string_Znth_inside input i 0 ltac:(lia)) as Hinside.
    rewrite Hinside in PreH1.
    exact PreH1.
  }
  Exists counts_2.
  entailer!.
  - unfold problem_111_scan_state_z in *.
    destruct PreH14 as [Hcounts [Hmax Hbounds]].
    split.
    + rewrite Hcounts.
      unfold counts_at_111, prefix_letters_111.
      assert (Hfirstn :
        firstn (Z.to_nat (i + 1)) input =
        firstn (Z.to_nat i) input ++ Znth i input 0 :: nil).
      {
        assert (Hfirstn_succ_nat :
          forall (A : Type) (l : list A) (n : nat) (d : A),
            (n < length l)%nat ->
            firstn (S n) l = firstn n l ++ nth n l d :: nil).
        {
          intros A l.
          induction l as [|a tl IH]; intros [|n] d Hn; simpl in *; try lia.
          - reflexivity.
          - rewrite (IH n d) by lia.
            reflexivity.
        }
        replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)).
        2: {
          replace (i + 1) with (Z.succ i) by lia.
          rewrite Z2Nat.inj_succ by lia.
          reflexivity.
        }
        unfold Znth.
        apply Hfirstn_succ_nat.
        apply Nat2Z.inj_lt.
        rewrite Z2Nat.id by lia.
        rewrite <- Zlength_correct.
        unfold string_length in Hlt.
        lia.
      }
      rewrite Hfirstn, filter_app.
      simpl.
      rewrite Hchar.
      unfold non_space_111.
      rewrite Z.eqb_refl.
      simpl.
      rewrite app_nil_r.
      reflexivity.
    + split; [exact Hmax|].
      intros z Hz.
      specialize (Hbounds z Hz).
      lia.
  - intros k Hk.
    destruct (Z_lt_ge_dec k i).
    + apply PreH13.
      lia.
    + assert (k = i) by lia.
      subst k.
      rewrite Hchar.
      lia.
Qed.

Lemma proof_of_histogram_entail_wit_10 : histogram_entail_wit_10.
Proof.
  pre_process.
  assert (Hi : i = string_length input).
  { eapply c_string_zero_index_eq_length; eauto. }
  Exists counts_2.
  entailer!.
  subst i.
  exact PreH13.
Qed.

Lemma proof_of_histogram_entail_wit_11 : histogram_entail_wit_11.
Proof.
  pre_process.
  Exists counts_2 (@nil Z) (@nil Z).
  entailer!.
  - subst size.
    sep_apply_l_atomic (CharArray.undef_full_to_undef_seg keys 256).
    rewrite CharArray.seg_empty.
    sep_apply_l_atomic (IntArray.undef_full_to_undef_seg values 256).
    rewrite IntArray.seg_empty.
    entailer!.
  - unfold problem_111_output_prefix_z, selected_keys_111, selected_values_111.
    simpl.
    split; reflexivity.
Qed.

Lemma proof_of_histogram_entail_wit_12 : histogram_entail_wit_12.
Proof.
  pre_process.
  Exists counts_2 (value_list_2 ++ Znth ch counts_2 0 :: nil) (key_list_2 ++ ch :: nil).
  entailer!.
  - unfold problem_111_output_prefix_z in *.
    destruct PreH19 as [Hkeys Hvalues].
    split.
    + rewrite Hkeys.
      unfold selected_keys_111.
      replace (Z.to_nat (ch + 1)) with (S (Z.to_nat ch)).
      2: {
        replace (ch + 1) with (Z.succ ch) by lia.
        rewrite Z2Nat.inj_succ by lia.
        reflexivity.
      }
      rewrite seq_S, map_app.
      simpl.
      replace (Z.of_nat (0 + Z.to_nat ch)%nat) with ch
        by (rewrite Nat.add_0_l; symmetry; apply Z2Nat.id; lia).
      rewrite filter_app.
      simpl.
      replace (Z.of_nat (Z.to_nat ch)) with ch
        by (symmetry; apply Z2Nat.id; lia).
      rewrite PreH2, Z.eqb_refl.
      assert (Z.ltb 0 max = true) by (apply Z.ltb_lt; lia).
      rewrite H.
      reflexivity.
    + rewrite Hvalues.
      unfold selected_values_111, selected_keys_111.
      replace (Z.to_nat (ch + 1)) with (S (Z.to_nat ch)).
      2: {
        replace (ch + 1) with (Z.succ ch) by lia.
        rewrite Z2Nat.inj_succ by lia.
        reflexivity.
      }
      rewrite seq_S, map_app.
      simpl.
      replace (Z.of_nat (0 + Z.to_nat ch)%nat) with ch
        by (rewrite Nat.add_0_l; symmetry; apply Z2Nat.id; lia).
      rewrite filter_app.
      simpl.
      replace (Z.of_nat (Z.to_nat ch)) with ch
        by (symmetry; apply Z2Nat.id; lia).
      rewrite PreH2, Z.eqb_refl.
      assert (Z.ltb 0 max = true) by (apply Z.ltb_lt; lia).
      rewrite H.
      rewrite map_app.
      simpl.
      rewrite PreH2.
      reflexivity.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil.
    lia.
  - rewrite Zlength_app, Zlength_cons, Zlength_nil.
    lia.
Qed.

Lemma proof_of_histogram_entail_wit_13_1 : histogram_entail_wit_13_1.
Proof.
  pre_process.
  Exists counts_2 value_list_2 key_list_2.
  entailer!.
  unfold problem_111_output_prefix_z in *.
  destruct PreH19 as [Hkeys Hvalues].
  split.
  - rewrite Hkeys.
    unfold selected_keys_111.
    replace (Z.to_nat (ch + 1)) with (S (Z.to_nat ch)).
    2: {
      replace (ch + 1) with (Z.succ ch) by lia.
      rewrite Z2Nat.inj_succ by lia.
      reflexivity.
    }
    rewrite seq_S, map_app.
    simpl.
    replace (Z.of_nat (0 + Z.to_nat ch)%nat) with ch
      by (rewrite Nat.add_0_l; symmetry; apply Z2Nat.id; lia).
    rewrite filter_app.
    simpl.
    replace (Z.of_nat (Z.to_nat ch)) with ch
      by (symmetry; apply Z2Nat.id; lia).
    assert (Z.ltb 0 max = false) by (apply Z.ltb_ge; lia).
    rewrite H.
    rewrite andb_false_r, app_nil_r.
    reflexivity.
  - rewrite Hvalues.
    unfold selected_values_111, selected_keys_111.
    replace (Z.to_nat (ch + 1)) with (S (Z.to_nat ch)).
    2: {
      replace (ch + 1) with (Z.succ ch) by lia.
      rewrite Z2Nat.inj_succ by lia.
      reflexivity.
    }
    rewrite seq_S, map_app.
    simpl.
    replace (Z.of_nat (0 + Z.to_nat ch)%nat) with ch
      by (rewrite Nat.add_0_l; symmetry; apply Z2Nat.id; lia).
    rewrite filter_app.
    simpl.
    replace (Z.of_nat (Z.to_nat ch)) with ch
      by (symmetry; apply Z2Nat.id; lia).
    assert (Z.ltb 0 max = false) by (apply Z.ltb_ge; lia).
    rewrite H.
    rewrite andb_false_r, app_nil_r.
    reflexivity.
Qed.

Lemma proof_of_histogram_entail_wit_13_2 : histogram_entail_wit_13_2.
Proof.
  pre_process.
  Exists counts_2 value_list_2 key_list_2.
  entailer!.
  unfold problem_111_output_prefix_z in *.
  destruct PreH18 as [Hkeys Hvalues].
  split.
  - rewrite Hkeys.
    unfold selected_keys_111.
    replace (Z.to_nat (ch + 1)) with (S (Z.to_nat ch)).
    2: {
      replace (ch + 1) with (Z.succ ch) by lia.
      rewrite Z2Nat.inj_succ by lia.
      reflexivity.
    }
    rewrite seq_S, map_app.
    simpl.
    replace (Z.of_nat (0 + Z.to_nat ch)%nat) with ch
      by (rewrite Nat.add_0_l; symmetry; apply Z2Nat.id; lia).
    rewrite filter_app.
    simpl.
    replace (Z.of_nat (Z.to_nat ch)) with ch
      by (symmetry; apply Z2Nat.id; lia).
    assert (Z.eqb (Znth ch counts_2 0) max = false)
      by (apply Z.eqb_neq; exact PreH1).
    rewrite H.
    simpl.
    rewrite app_nil_r.
    reflexivity.
  - rewrite Hvalues.
    unfold selected_values_111, selected_keys_111.
    replace (Z.to_nat (ch + 1)) with (S (Z.to_nat ch)).
    2: {
      replace (ch + 1) with (Z.succ ch) by lia.
      rewrite Z2Nat.inj_succ by lia.
      reflexivity.
    }
    rewrite seq_S, map_app.
    simpl.
    replace (Z.of_nat (0 + Z.to_nat ch)%nat) with ch
      by (rewrite Nat.add_0_l; symmetry; apply Z2Nat.id; lia).
    rewrite filter_app.
    simpl.
    replace (Z.of_nat (Z.to_nat ch)) with ch
      by (symmetry; apply Z2Nat.id; lia).
    assert (Z.eqb (Znth ch counts_2 0) max = false)
      by (apply Z.eqb_neq; exact PreH1).
    rewrite H.
    simpl.
    rewrite app_nil_r.
    reflexivity.
Qed.

Lemma proof_of_histogram_return_wit_1 : histogram_return_wit_1.
Proof. pre_process; entailer!. Qed.
