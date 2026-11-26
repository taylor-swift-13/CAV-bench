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
From SimpleC.EE.CAV.verify_20260712_04575632639_p033_sort_third Require Import p033_sort_third_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p033_sort_third.
Import ListNotations.
Local Open Scope Z_scope.

(* ===== arithmetic on third_count ===== *)

Lemma tc_div : forall n, 0 <= n -> third_count n = (n + 2) / 3.
Proof. intros. unfold third_count. rewrite Z.quot_div_nonneg by lia. reflexivity. Qed.

Lemma third_count_0 : third_count 0 = 0.
Proof. reflexivity. Qed.

Lemma tc_bounds : forall n, 0 <= n -> 0 <= third_count n <= n.
Proof.
  intros. rewrite tc_div by lia.
  pose proof (Z.mul_div_le (n + 2) 3 ltac:(lia)).
  pose proof (Z.div_pos (n + 2) 3 ltac:(lia) ltac:(lia)).
  lia.
Qed.

Lemma tc_mono : forall a b, 0 <= a <= b -> third_count a <= third_count b.
Proof.
  intros. rewrite !tc_div by lia. apply Z.div_le_mono; lia.
Qed.

Lemma rem3_divide : forall i, 0 <= i -> Z.rem i 3 = 0 -> i = 3 * (i / 3).
Proof.
  intros. rewrite Z.rem_mod_nonneg in H0 by lia.
  pose proof (Z.div_mod i 3 ltac:(lia)). lia.
Qed.

Lemma tc_div3 : forall i, 0 <= i -> Z.rem i 3 = 0 -> i / 3 = third_count i.
Proof.
  intros. rewrite tc_div by lia.
  pose proof (rem3_divide i H H0).
  replace (i + 2) with ((i/3)*3 + 2) by lia.
  rewrite Z.div_add_l by lia.
  rewrite (Z.div_small 2 3) by lia. lia.
Qed.

Lemma tc_step_mul3 : forall i, 0 <= i -> Z.rem i 3 = 0 -> third_count (i + 1) = third_count i + 1.
Proof.
  intros. rewrite !tc_div by lia.
  pose proof (rem3_divide i H H0).
  replace (i + 1 + 2) with ((i/3 + 1)*3 + 0) by lia.
  replace (i + 2) with ((i/3)*3 + 2) by lia.
  rewrite !Z.div_add_l by lia.
  rewrite (Z.div_small 2 3) by lia. rewrite (Z.div_small 0 3) by lia. lia.
Qed.

Lemma tc_step_nonmul3 : forall i, 0 <= i -> Z.rem i 3 <> 0 -> third_count (i + 1) = third_count i.
Proof.
  intros. rewrite !tc_div by lia.
  rewrite Z.rem_mod_nonneg in H0 by lia.
  pose proof (Z.div_mod i 3 ltac:(lia)).
  pose proof (Z.mod_pos_bound i 3 ltac:(lia)).
  remember (i / 3) as q. remember (i mod 3) as r.
  assert (r = 1 \/ r = 2) by lia.
  destruct H3.
  - replace (i + 1 + 2) with ((q+1)*3 + 1) by lia. replace (i + 2) with ((q+1)*3 + 0) by lia.
    rewrite !Z.div_add_l by lia.
    rewrite (Z.div_small 1 3) by lia. rewrite (Z.div_small 0 3) by lia. lia.
  - replace (i + 1 + 2) with ((q+1)*3 + 2) by lia. replace (i + 2) with ((q+1)*3 + 1) by lia.
    rewrite !Z.div_add_l by lia.
    rewrite (Z.div_small 2 3) by lia. rewrite (Z.div_small 1 3) by lia. lia.
Qed.

Lemma loop1_exit : forall i n, 0 <= n -> 0 <= i -> n <= 3 * i -> 3 * i <= n + 2 -> i = third_count n.
Proof.
  intros. rewrite tc_div by lia.
  replace (n + 2) with (i*3 + (n + 2 - 3*i)) by lia.
  rewrite Z.div_add_l by lia.
  rewrite (Z.div_small (n + 2 - 3*i) 3) by lia. lia.
Qed.

(* ===== list cons/snoc equations on the prefix predicates ===== *)

Lemma tvp_nat_S : forall k input,
  third_values_prefix_nat (S k) input =
  third_values_prefix_nat k input ++ [Znth (3 * Z.of_nat k) input 0].
Proof. intros. reflexivity. Qed.

Lemma tvp_zero : forall input, third_values_prefix 0 input = [].
Proof. intros. reflexivity. Qed.

Lemma tvp_snoc : forall n input, 0 <= n ->
  third_values_prefix (n + 1) input = third_values_prefix n input ++ [Znth (3 * n) input 0].
Proof.
  intros. unfold third_values_prefix.
  replace (Z.to_nat (n + 1)) with (S (Z.to_nat n)) by lia.
  rewrite tvp_nat_S. rewrite Z2Nat.id by lia. reflexivity.
Qed.

Lemma Zlength_tvp_nat : forall k input, Zlength (third_values_prefix_nat k input) = Z.of_nat k.
Proof.
  induction k; intros; simpl.
  - reflexivity.
  - rewrite Zlength_app_cons. rewrite IHk. lia.
Qed.

Lemma Zlength_tvp : forall n input, 0 <= n -> Zlength (third_values_prefix n input) = n.
Proof.
  intros. unfold third_values_prefix. rewrite Zlength_tvp_nat. rewrite Z2Nat.id by lia. reflexivity.
Qed.

Lemma sop_nat_S : forall k input s,
  sort_third_output_prefix_nat (S k) input s =
  sort_third_output_prefix_nat k input s ++ [choose_sort_third_value (Z.of_nat k) input s].
Proof. intros. reflexivity. Qed.

Lemma sop_zero : forall input s, sort_third_output_prefix 0 input s = [].
Proof. intros. reflexivity. Qed.

Lemma sop_snoc : forall n input s, 0 <= n ->
  sort_third_output_prefix (n + 1) input s =
  sort_third_output_prefix n input s ++ [choose_sort_third_value n input s].
Proof.
  intros. unfold sort_third_output_prefix.
  replace (Z.to_nat (n + 1)) with (S (Z.to_nat n)) by lia.
  rewrite sop_nat_S. rewrite Z2Nat.id by lia. reflexivity.
Qed.

Lemma Zlength_sop_nat : forall k input s, Zlength (sort_third_output_prefix_nat k input s) = Z.of_nat k.
Proof.
  induction k; intros; simpl.
  - reflexivity.
  - rewrite Zlength_app_cons. rewrite IHk. lia.
Qed.

Lemma Zlength_sop : forall n input s, 0 <= n -> Zlength (sort_third_output_prefix n input s) = n.
Proof.
  intros. unfold sort_third_output_prefix. rewrite Zlength_sop_nat. rewrite Z2Nat.id by lia. reflexivity.
Qed.

Lemma nvp_nat_S : forall k input,
  nonthird_values_prefix_nat (S k) input =
  nonthird_values_prefix_nat k input ++
  (if Z.eqb (Z.rem (Z.of_nat k) 3) 0 then [] else [Znth (Z.of_nat k) input 0]).
Proof. intros. reflexivity. Qed.

Lemma nvp_zero : forall input, nonthird_values_prefix 0 input = [].
Proof. intros. reflexivity. Qed.

Lemma nvp_snoc : forall n input, 0 <= n ->
  nonthird_values_prefix (n + 1) input =
  nonthird_values_prefix n input ++
  (if Z.eqb (Z.rem n 3) 0 then [] else [Znth n input 0]).
Proof.
  intros. unfold nonthird_values_prefix.
  replace (Z.to_nat (n + 1)) with (S (Z.to_nat n)) by lia.
  rewrite nvp_nat_S. rewrite Z2Nat.id by lia. reflexivity.
Qed.

(* ===== Znth of the output prefix ===== *)

Lemma Znth_sop_nat : forall k input s i, 0 <= i < Z.of_nat k ->
  Znth i (sort_third_output_prefix_nat k input s) 0 = choose_sort_third_value i input s.
Proof.
  induction k; intros.
  - simpl in H. lia.
  - rewrite sop_nat_S.
    pose proof (Zlength_sop_nat k input s).
    destruct (Z_lt_le_dec i (Z.of_nat k)).
    + rewrite app_Znth1 by lia. apply IHk. lia.
    + assert (i = Z.of_nat k) by lia. subst i.
      rewrite app_Znth2 by lia. rewrite H0. rewrite Z.sub_diag.
      rewrite Znth0_cons. reflexivity.
Qed.

Lemma Znth_sop : forall n input s i, 0 <= i < n ->
  Znth i (sort_third_output_prefix n input s) 0 = choose_sort_third_value i input s.
Proof.
  intros. unfold sort_third_output_prefix. apply Znth_sop_nat.
  rewrite Z2Nat.id by lia. lia.
Qed.

(* ===== sublist snoc ===== *)

Lemma sublist_snoc : forall i (l : list Z), 0 <= i < Zlength l ->
  sublist 0 (i + 1) l = sublist 0 i l ++ [Znth i l 0].
Proof.
  intros. rewrite (sublist_split 0 (i+1) i) by lia.
  f_equal.
  rewrite (sublist_single 0 i l) by lia. reflexivity.
Qed.

(* ===== choose value lemmas ===== *)

Lemma choose_mul3 : forall i input s, Z.rem i 3 = 0 ->
  choose_sort_third_value i input s = Znth (i ÷ 3) s 0.
Proof. intros. unfold choose_sort_third_value. rewrite H. reflexivity. Qed.

Lemma choose_nonmul3 : forall i input s, Z.rem i 3 <> 0 ->
  choose_sort_third_value i input s = Znth i input 0.
Proof.
  intros. unfold choose_sort_third_value.
  destruct (Z.eqb (Z.rem i 3) 0) eqn:E.
  - apply Z.eqb_eq in E. contradiction.
  - reflexivity.
Qed.

Lemma quot3_eq_div : forall i, 0 <= i -> i ÷ 3 = i / 3.
Proof. intros. apply Z.quot_div_nonneg; lia. Qed.

(* ===== partition permutation (Claim A) ===== *)

Lemma third_partition_perm_nat : forall k input,
  Z.of_nat k <= Zlength input ->
  Permutation (sublist 0 (Z.of_nat k) input)
    (third_values_prefix (third_count (Z.of_nat k)) input ++ nonthird_values_prefix (Z.of_nat k) input).
Proof.
  induction k; intros input Hk.
  - change (Z.of_nat 0) with 0.
    rewrite third_count_0, tvp_zero, nvp_zero, app_nil_r.
    assert (sublist 0 0 input = []) as Es by (unfold sublist; reflexivity).
    rewrite Es. apply Permutation_refl.
  - pose proof (Zle_0_nat k) as Hpos.
    replace (Z.of_nat (S k)) with (Z.of_nat k + 1) in * by lia.
    remember (Z.of_nat k) as i.
    assert (Hi : 0 <= i < Zlength input) by lia.
    rewrite sublist_snoc by lia.
    assert (IH : Permutation (sublist 0 i input)
      (third_values_prefix (third_count i) input ++ nonthird_values_prefix i input)) by (apply IHk; lia).
    pose proof (tc_bounds i ltac:(lia)) as Htcb.
    destruct (Z.eq_dec (Z.rem i 3) 0) as [e | n0].
    + (* i % 3 = 0 *)
      rewrite (tc_step_mul3 i ltac:(lia) e).
      rewrite tvp_snoc by lia.
      assert (H3tc : 3 * third_count i = i).
      { pose proof (tc_div3 i ltac:(lia) e). pose proof (rem3_divide i ltac:(lia) e). lia. }
      rewrite H3tc.
      rewrite nvp_snoc by lia.
      assert (Z.rem i 3 =? 0 = true) as -> by (apply Z.eqb_eq; exact e).
      rewrite app_nil_r.
      (* Permutation (A ++ [x]) ((T ++ [x]) ++ Nn) *)
      transitivity ((third_values_prefix (third_count i) input ++ nonthird_values_prefix i input) ++ [Znth i input 0]).
      * apply Permutation_app_tail. exact IH.
      * rewrite <- !app_assoc. apply Permutation_app_head. apply Permutation_app_comm.
    + (* i % 3 <> 0 *)
      rewrite (tc_step_nonmul3 i ltac:(lia) n0).
      rewrite nvp_snoc by lia.
      assert (Z.rem i 3 =? 0 = false) as -> by (apply Z.eqb_neq; exact n0).
      rewrite app_assoc. apply Permutation_app_tail. exact IH.
Qed.

Lemma third_partition_perm : forall i input,
  0 <= i -> i <= Zlength input ->
  Permutation (sublist 0 i input)
    (third_values_prefix (third_count i) input ++ nonthird_values_prefix i input).
Proof.
  intros. rewrite <- (Z2Nat.id i) by lia. apply third_partition_perm_nat. rewrite Z2Nat.id by lia. lia.
Qed.

(* ===== output partition permutation (Claim B) ===== *)

Lemma output_partition_perm_nat : forall k input s,
  Z.of_nat k <= Zlength input ->
  third_count (Z.of_nat k) <= Zlength s ->
  Permutation (sort_third_output_prefix (Z.of_nat k) input s)
    (sublist 0 (third_count (Z.of_nat k)) s ++ nonthird_values_prefix (Z.of_nat k) input).
Proof.
  induction k; intros input s Hk Hs.
  - change (Z.of_nat 0) with 0.
    rewrite third_count_0, sop_zero, nvp_zero, app_nil_r.
    assert (sublist 0 0 s = []) as Es by (unfold sublist; reflexivity).
    rewrite Es. apply Permutation_refl.
  - pose proof (Zle_0_nat k) as Hpos.
    replace (Z.of_nat (S k)) with (Z.of_nat k + 1) in * by lia.
    remember (Z.of_nat k) as i.
    assert (Hi : 0 <= i < Zlength input) by lia.
    rewrite sop_snoc by lia.
    pose proof (tc_bounds i ltac:(lia)) as Htcb.
    pose proof (tc_mono i (i+1) ltac:(lia)) as Htcmono.
    destruct (Z.eq_dec (Z.rem i 3) 0) as [e | n0].
    + (* i % 3 = 0 *)
      assert (IH : Permutation (sort_third_output_prefix i input s)
        (sublist 0 (third_count i) s ++ nonthird_values_prefix i input)) by (apply IHk; lia).
      rewrite (choose_mul3 i input s e).
      rewrite quot3_eq_div by lia.
      rewrite (tc_div3 i ltac:(lia) e).
      rewrite (tc_step_mul3 i ltac:(lia) e).
      rewrite sublist_snoc by (pose proof (tc_step_mul3 i ltac:(lia) e); lia).
      rewrite nvp_snoc by lia.
      assert (Z.rem i 3 =? 0 = true) as -> by (apply Z.eqb_eq; exact e).
      rewrite app_nil_r.
      transitivity ((sublist 0 (third_count i) s ++ nonthird_values_prefix i input) ++ [Znth (third_count i) s 0]).
      * apply Permutation_app_tail. exact IH.
      * rewrite <- !app_assoc. apply Permutation_app_head. apply Permutation_app_comm.
    + (* i % 3 <> 0 *)
      assert (IH : Permutation (sort_third_output_prefix i input s)
        (sublist 0 (third_count i) s ++ nonthird_values_prefix i input)) by (apply IHk; lia).
      rewrite (choose_nonmul3 i input s n0).
      rewrite (tc_step_nonmul3 i ltac:(lia) n0).
      rewrite nvp_snoc by lia.
      assert (Z.rem i 3 =? 0 = false) as -> by (apply Z.eqb_neq; exact n0).
      rewrite app_assoc. apply Permutation_app_tail. exact IH.
Qed.

Lemma output_partition_perm : forall i input s,
  0 <= i -> i <= Zlength input -> third_count i <= Zlength s ->
  Permutation (sort_third_output_prefix i input s)
    (sublist 0 (third_count i) s ++ nonthird_values_prefix i input).
Proof.
  intros. rewrite <- (Z2Nat.id i) by lia. apply output_partition_perm_nat; rewrite Z2Nat.id by lia; lia.
Qed.

(* ===== sorted_int_list_by unwrap ===== *)

Lemma sorted_by_1 : forall l, sorted_int_list_by 1 l -> sorted_ascending l.
Proof. intros. unfold sorted_int_list_by in H. simpl in H. exact H. Qed.

(* ===== final spec ===== *)

Lemma sort_third_correct : forall input s,
  third_count (Zlength input) = Zlength s ->
  sorted_ascending s ->
  Permutation (third_values_prefix (third_count (Zlength input)) input) s ->
  problem_33_spec input (sort_third_output_prefix (Zlength input) input s).
Proof.
  intros input s HT Hsorted Hperm.
  pose proof (Zlength_nonneg input) as HN.
  remember (Zlength input) as N eqn:HNeq.
  remember (third_count N) as T eqn:HTeq.
  unfold problem_33_spec.
  split; [| split].
  - (* Permutation input output *)
    assert (HA : Permutation input (third_values_prefix T input ++ nonthird_values_prefix N input)).
    { pose proof (third_partition_perm N input HN ltac:(lia)) as HAA.
      rewrite (sublist_self input N) in HAA by lia.
      rewrite <- HTeq in HAA. exact HAA. }
    assert (HB : Permutation (sort_third_output_prefix N input s) (s ++ nonthird_values_prefix N input)).
    { pose proof (output_partition_perm N input s HN ltac:(lia) ltac:(lia)) as HBB.
      rewrite <- HTeq in HBB.
      rewrite (sublist_self s T) in HBB by lia. exact HBB. }
    apply Permutation_sym in HB.
    eapply Permutation_trans. exact HA.
    eapply Permutation_trans. 2: exact HB.
    apply Permutation_app_tail. exact Hperm.
  - (* non-third preservation *)
    intros i Hi Hrem.
    rewrite Znth_sop by lia.
    rewrite choose_nonmul3 by exact Hrem. reflexivity.
  - (* third-index sortedness *)
    intros i j (Hi & Hj & Hri & Hrj & Hij).
    rewrite Zlength_sop in Hi, Hj by lia.
    rewrite Znth_sop by lia. rewrite Znth_sop by lia.
    rewrite (choose_mul3 i input s Hri).
    rewrite (choose_mul3 j input s Hrj).
    rewrite !quot3_eq_div by lia.
    apply Hsorted.
    + split.
      * apply Z.div_pos; lia.
      * pose proof (rem3_divide i ltac:(lia) Hri).
        pose proof (rem3_divide j ltac:(lia) Hrj). lia.
    + rewrite (tc_div3 j ltac:(lia) Hrj).
      pose proof (tc_mono (j+1) N ltac:(lia)).
      pose proof (tc_step_mul3 j ltac:(lia) Hrj). lia.
Qed.

Local Open Scope sac.

Lemma proof_of_p033_sort_third_entail_wit_1 : p033_sort_third_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_3 l_size_pre).
  rewrite (IntArray.seg_empty retval_3 0 0).
  entailer!.
Qed.

Lemma proof_of_p033_sort_third_entail_wit_2 : p033_sort_third_entail_wit_2.
Proof.
  pre_process.
  Exists (app tl_2 (cons (Znth (i * 3) input_l 0) nil)).
  entailer!.
  - rewrite Zlength_app_cons. lia.
  - rewrite (tvp_snoc i input_l ltac:(lia)).
    replace (i * 3) with (3 * i) by lia.
    f_equal. assumption.
Qed.

Lemma proof_of_p033_sort_third_entail_wit_3 : p033_sort_third_entail_wit_3.
Proof.
  pre_process.
  assert (Hie : third_size = i).
  { symmetry. rewrite H3. apply loop1_exit; lia. }
  rewrite Hie.
  Exists tl_2.
  entailer!.
Qed.

Lemma proof_of_p033_sort_third_entail_wit_4 : p033_sort_third_entail_wit_4.
Proof.
  pre_process.
  subst tl.
  Exists (@nil Z) sorted_full_l_2 sorted_l_2.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg data l_size_pre).
  entailer!.
  rewrite (IntArray.full_empty data 0).
  entailer!.
Qed.

Lemma proof_of_p033_sort_third_entail_wit_5_1 : p033_sort_third_entail_wit_5_1.
Proof.
  pre_process.
  assert (Hj3 : j < third_size).
  { rewrite H14. rewrite H4.
    pose proof (tc_step_mul3 i ltac:(lia) H).
    pose proof (tc_mono (i+1) l_size_pre ltac:(lia)). lia. }
  assert (Hje : Znth j sorted_full_l_2 0 = Znth (i ÷ 3) sorted_l_2 0).
  { rewrite quot3_eq_div by lia.
    rewrite (tc_div3 i ltac:(lia) H).
    rewrite <- H14.
    rewrite <- H9.
    rewrite Znth_sublist0 by lia.
    reflexivity. }
  Exists (app dl_2 (cons (Znth j sorted_full_l_2 0) nil)) sorted_full_l_2 sorted_l_2.
  entailer!.
  all: try (rewrite Zlength_app_cons; lia).
  all: try (rewrite (tc_step_mul3 i ltac:(lia) H); lia).
  all: try (rewrite (sop_snoc i input_l sorted_l_2 ltac:(lia));
            rewrite <- H17; rewrite (choose_mul3 i input_l sorted_l_2 H);
            rewrite <- Hje; reflexivity).
Qed.

Lemma proof_of_p033_sort_third_entail_wit_5_2 : p033_sort_third_entail_wit_5_2.
Proof.
  pre_process.
  Exists (app dl_2 (cons (Znth i input_l 0) nil)) sorted_full_l_2 sorted_l_2.
  entailer!.
  all: try (rewrite Zlength_app_cons; lia).
  all: try (rewrite (tc_step_nonmul3 i ltac:(lia) H); lia).
  all: try (rewrite (sop_snoc i input_l sorted_l_2 ltac:(lia));
            rewrite <- H17; rewrite (choose_nonmul3 i input_l sorted_l_2 H);
            reflexivity).
  all: try lia.
Qed.

Lemma proof_of_p033_sort_third_return_wit_1 : p033_sort_third_return_wit_1.
Proof.
  pre_process.
  assert (Hil : i = l_size_pre) by lia.
  assert (Hspec : problem_33_spec input_l dl).
  { rewrite H16, Hil, H2. apply sort_third_correct.
    - rewrite <- H2, <- H3. exact H6.
    - apply sorted_by_1. exact H9.
    - rewrite <- H2, <- H3. exact H10. }
  Exists dl l_size_pre data_2.
  entailer!.
  rewrite Hil. cancel.
Qed.

