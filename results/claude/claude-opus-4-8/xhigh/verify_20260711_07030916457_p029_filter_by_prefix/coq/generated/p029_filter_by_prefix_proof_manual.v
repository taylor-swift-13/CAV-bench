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
From SimpleC.EE.CAV.verify_20260711_07030916457_p029_filter_by_prefix Require Import p029_filter_by_prefix_goal.
From SimpleC.EE.CAV.verify_20260711_07030916457_p029_filter_by_prefix Require Import p029_filter_by_prefix_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p029_filter_by_prefix.
Import ListNotations.
Local Open Scope sac.

(* ================= mathematical helper lemmas ================= *)

Lemma aoz_inj : forall c d,
  0 <= c <= 127 -> 0 <= d <= 127 ->
  ascii_of_z_29 c = ascii_of_z_29 d -> c = d.
Proof.
  intros c d Hc Hd Heq.
  unfold ascii_of_z_29 in Heq.
  assert (H2 : nat_of_ascii (ascii_of_nat (Z.to_nat c)) = nat_of_ascii (ascii_of_nat (Z.to_nat d)))
    by (rewrite Heq; reflexivity).
  rewrite (nat_ascii_embedding (Z.to_nat c)) in H2 by lia.
  rewrite (nat_ascii_embedding (Z.to_nat d)) in H2 by lia.
  lia.
Qed.

Lemma Znth_default_irrel : forall {A} (l:list A) i (d1 d2:A),
  0 <= i < Zlength l -> Znth i l d1 = Znth i l d2.
Proof.
  intros. unfold Znth. apply nth_indep.
  rewrite Zlength_correct in H. lia.
Qed.

Lemma rows_wf_at : forall rows n i,
  rows_well_formed_29 rows n -> 0 <= i < n ->
  Znth i rows nil = c_string (row_payload_z_29 (Znth i rows nil)) /\
  valid_string (row_payload_z_29 (Znth i rows nil)) /\
  string_length (row_payload_z_29 (Znth i rows nil)) < INT_MAX.
Proof.
  intros rows n i [Hlen Hforall] Hi.
  specialize (Hforall i Hi). exact Hforall.
Qed.

Lemma strncmp_prefix_z : forall a b ret,
  valid_string a -> valid_string b ->
  strncmp_result a b (string_length b) ret ->
  (ret = 0 <-> (Zlength b <= Zlength a /\
                (forall k, 0 <= k < Zlength b -> Znth k a 0 = Znth k b 0))).
Proof.
  intros a b ret [Ha_ascii Ha_nul] [Hb_ascii Hb_nul] Hstr.
  unfold strncmp_result in Hstr.
  destruct Hstr as [i [Hi_le [Hia [Hib [Hpre Hdisj]]]]].
  unfold string_length in *.
  split.
  - intros Hret. subst ret.
    destruct Hdisj as [[Hi_eq _] | [Hi_lt [Hret_eq Hcase]]].
    + subst i. split; [lia|].
      intros k Hk.
      specialize (Hpre k ltac:(lia)).
      rewrite c_string_Znth_inside in Hpre by (unfold string_length; lia).
      rewrite c_string_Znth_inside in Hpre by (unfold string_length; lia).
      exact Hpre.
    + assert (Znth i (c_string a) 0 = Znth i (c_string b) 0) by lia.
      destruct Hcase as [Hz | Hne]; [| lia].
      rewrite (c_string_Znth_inside b i 0) in H by (unfold string_length; lia).
      specialize (Hb_nul i ltac:(lia)).
      rewrite Hz in H. lia.
  - intros [Hlen Hpref].
    destruct Hdisj as [[Hi_eq Hret0] | [Hi_lt [Hret_eq Hcase]]].
    + exact Hret0.
    + exfalso.
      specialize (Hpref i ltac:(lia)).
      rewrite <- (c_string_Znth_inside a i 0) in Hpref by (unfold string_length; lia).
      rewrite <- (c_string_Znth_inside b i 0) in Hpref by (unfold string_length; lia).
      destruct Hcase as [Hz | Hne].
      * rewrite (c_string_Znth_inside b i 0) in Hpref by (unfold string_length; lia).
        specialize (Hb_nul i ltac:(lia)).
        rewrite <- Hpref in Hb_nul.
        congruence.
      * apply Hne. exact Hpref.
Qed.

Lemma all_ascii_head : forall x l, all_ascii (x :: l) -> 0 <= x <= 127.
Proof.
  intros x l H. specialize (H 0).
  unfold Znth in H. simpl in H. apply H.
  rewrite Zlength_cons. pose proof (Zlength_nonneg l). lia.
Qed.

Lemma all_ascii_tail : forall x l, all_ascii (x :: l) -> all_ascii l.
Proof.
  intros x l H k Hk. specialize (H (k+1)).
  unfold Znth in *. replace (Z.to_nat (k+1)) with (S (Z.to_nat k)) in H by lia.
  simpl in H. apply H. rewrite Zlength_cons. lia.
Qed.

Lemma Znth_zero_cons_z : forall (x:Z) l, Znth 0 (x :: l) 0 = x.
Proof. intros. unfold Znth. reflexivity. Qed.

Lemma Znth_pos_cons_z : forall (x:Z) l k, 0 < k -> Znth k (x :: l) 0 = Znth (k-1) l 0.
Proof.
  intros. unfold Znth.
  replace (Z.to_nat k) with (S (Z.to_nat (k-1))) by lia.
  reflexivity.
Qed.

Lemma prefix_cond_cons : forall ca a' cb b',
  (forall k, 0 <= k < Zlength (cb::b') -> Znth k (ca::a') 0 = Znth k (cb::b') 0) <->
  (ca = cb /\ (forall k, 0 <= k < Zlength b' -> Znth k a' 0 = Znth k b' 0)).
Proof.
  intros. split.
  - intros H. split.
    + specialize (H 0). rewrite !Znth_zero_cons_z in H. apply H.
      rewrite Zlength_cons. pose proof (Zlength_nonneg b'). lia.
    + intros k Hk. specialize (H (k+1)).
      rewrite !Znth_pos_cons_z in H by lia.
      replace (k + 1 - 1) with k in H by lia.
      apply H. rewrite Zlength_cons. lia.
  - intros [Hhd Htl] k Hk.
    destruct (Z.eq_dec k 0).
    + subst k. rewrite !Znth_zero_cons_z. exact Hhd.
    + rewrite !Znth_pos_cons_z by lia.
      apply Htl. rewrite Zlength_cons in Hk. lia.
Qed.

Lemma prefix_bridge_str : forall (b a : list Z),
  all_ascii a -> all_ascii b ->
  (String.prefix (string_of_list_z_29 b) (string_of_list_z_29 a) = true <->
   (Zlength b <= Zlength a /\
    (forall k, 0 <= k < Zlength b -> Znth k a 0 = Znth k b 0))).
Proof.
  induction b as [|cb b' IHb]; intros a Ha Hb.
  - split.
    + intros _. split.
      * rewrite Zlength_nil. apply Zlength_nonneg.
      * intros k Hk. rewrite Zlength_nil in Hk. lia.
    + intros _. simpl string_of_list_z_29.
      destruct (string_of_list_z_29 a); reflexivity.
  - destruct a as [|ca a'].
    + simpl. split.
      * intros H. discriminate.
      * intros [Hlen _]. rewrite Zlength_cons, Zlength_nil in Hlen.
        pose proof (Zlength_nonneg b'). lia.
    + assert (Hca : 0 <= ca <= 127) by (apply (all_ascii_head ca a'); auto).
      assert (Hcb : 0 <= cb <= 127) by (apply (all_ascii_head cb b'); auto).
      assert (Ha' : all_ascii a') by (apply (all_ascii_tail ca a'); auto).
      assert (Hb' : all_ascii b') by (apply (all_ascii_tail cb b'); auto).
      simpl string_of_list_z_29.
      unfold String.prefix. fold String.prefix.
      destruct (Ascii.ascii_dec (ascii_of_z_29 cb) (ascii_of_z_29 ca)) as [Heq | Hne].
      * assert (Hcbca : cb = ca) by (apply aoz_inj; auto).
        rewrite (IHb a' Ha' Hb').
        rewrite prefix_cond_cons.
        split.
        -- intros [Hlen Hcond]. split.
           ++ rewrite !Zlength_cons. lia.
           ++ split; [lia | exact Hcond].
        -- intros [Hlen [_ Hcond]]. rewrite !Zlength_cons in Hlen.
           split; [lia | exact Hcond].
      * split.
        -- intros H. discriminate.
        -- intros [Hlen Hcond].
           exfalso. apply Hne. f_equal.
           specialize (Hcond 0).
           rewrite Znth_zero_cons_z, Znth_zero_cons_z in Hcond.
           symmetry. apply Hcond.
           rewrite Zlength_cons. pose proof (Zlength_nonneg b'). lia.
Qed.

Lemma strncmp_prefix_bridge : forall a b ret,
  valid_string a -> valid_string b ->
  strncmp_result a b (string_length b) ret ->
  (String.prefix (string_of_list_z_29 b) (string_of_list_z_29 a) = true <-> ret = 0).
Proof.
  intros a b ret Va Vb Hstr.
  destruct Va as [Ha_ascii Ha_nul]. destruct Vb as [Hb_ascii Hb_nul].
  rewrite (prefix_bridge_str b a Ha_ascii Hb_ascii).
  symmetry.
  apply (strncmp_prefix_z a b ret (conj Ha_ascii Ha_nul) (conj Hb_ascii Hb_nul) Hstr).
Qed.

Lemma firstn_snoc_nth : forall (A:Type) (l:list A) n (d:A),
  (n < length l)%nat -> firstn (S n) l = firstn n l ++ [nth n l d].
Proof.
  induction l as [|a l IH]; intros n d Hn; simpl in *.
  - lia.
  - destruct n as [|n']; simpl.
    + reflexivity.
    + f_equal. apply IH. lia.
Qed.

Lemma firstn_snoc_Z : forall (rows : list (list Z)) k,
  0 <= k < Zlength rows ->
  firstn (Z.to_nat (k+1)) rows = firstn (Z.to_nat k) rows ++ [Znth k rows nil].
Proof.
  intros rows k Hk.
  replace (Z.to_nat (k+1)) with (S (Z.to_nat k)) by lia.
  unfold Znth. apply firstn_snoc_nth.
  rewrite Zlength_correct in Hk. lia.
Qed.

Lemma firstn_all_Z : forall {A} (l:list A), firstn (Z.to_nat (Zlength l)) l = l.
Proof. intros. rewrite Zlength_correct, Nat2Z.id. apply firstn_all. Qed.

Lemma filter_prefix_rows_app : forall rows1 rows2 prefix,
  filter_prefix_rows_29 (rows1 ++ rows2) prefix =
  filter_prefix_rows_29 rows1 prefix ++ filter_prefix_rows_29 rows2 prefix.
Proof.
  induction rows1 as [|r rows1 IH]; intros; simpl.
  - reflexivity.
  - destruct (String.prefix (string_of_list_z_29 prefix) (row_string_z_29 r));
    rewrite IH; reflexivity.
Qed.

Lemma filter_prefix_prefix_step : forall rows prefix k,
  0 <= k < Zlength rows ->
  filter_prefix_prefix_29 rows prefix (k+1) =
  filter_prefix_prefix_29 rows prefix k ++
  (if String.prefix (string_of_list_z_29 prefix) (row_string_z_29 (Znth k rows nil))
   then [Znth k rows nil] else []).
Proof.
  intros rows prefix k Hk.
  unfold filter_prefix_prefix_29.
  rewrite firstn_snoc_Z by lia.
  rewrite filter_prefix_rows_app.
  reflexivity.
Qed.

Lemma filter_prefix_rows_eq_filter : forall rows prefix,
  filter_prefix_rows_29 rows prefix =
  filter (fun row => String.prefix (string_of_list_z_29 prefix) (row_string_z_29 row)) rows.
Proof.
  induction rows as [|r rows IH]; intros; simpl.
  - reflexivity.
  - rewrite IH.
    destruct (String.prefix (string_of_list_z_29 prefix) (row_string_z_29 r)); reflexivity.
Qed.

Lemma is_subsequence_cons_r : forall {A} (l ys : list A) y,
  is_subsequence l ys -> is_subsequence l (y :: ys).
Proof.
  intros A l ys y H. destruct l as [|x xs].
  - exact I.
  - simpl. right. exact H.
Qed.

Lemma is_subsequence_map_filter : forall (rows : list (list Z)) p,
  is_subsequence (map row_string_z_29 (filter p rows)) (map row_string_z_29 rows).
Proof.
  induction rows as [|r rows IH]; intros p.
  - simpl. exact I.
  - simpl. destruct (p r) eqn:E; simpl.
    + left. split; [reflexivity | apply IH].
    + apply is_subsequence_cons_r. apply IH.
Qed.

Lemma In_map_filter_prefix : forall (rows : list (list Z)) prefix s,
  In s (map row_string_z_29 (filter (fun row => String.prefix (string_of_list_z_29 prefix) (row_string_z_29 row)) rows)) <->
  (In s (map row_string_z_29 rows) /\ String.prefix (string_of_list_z_29 prefix) s = true).
Proof.
  induction rows as [|r rows IH]; intros prefix s; simpl.
  - split; [intros [] | intros [[] _]].
  - destruct (String.prefix (string_of_list_z_29 prefix) (row_string_z_29 r)) eqn:E; simpl.
    + split.
      * intros [Hs | Hin].
        -- subst s. split; [left; reflexivity | exact E].
        -- rewrite IH in Hin. destruct Hin as [Hin Hp]. split; [right; exact Hin | exact Hp].
      * intros [[Hs | Hin] Hp].
        -- left. exact Hs.
        -- right. rewrite IH. split; [exact Hin | exact Hp].
    + split.
      * intros Hin. rewrite IH in Hin. destruct Hin as [Hin Hp].
        split; [right; exact Hin | exact Hp].
      * intros [[Hs | Hin] Hp].
        -- subst s. rewrite E in Hp. discriminate.
        -- rewrite IH. split; [exact Hin | exact Hp].
Qed.

Lemma problem_29_spec_filter : forall rows prefix,
  problem_29_spec_z rows prefix (filter_prefix_rows_29 rows prefix).
Proof.
  intros rows prefix.
  unfold problem_29_spec_z, problem_29_spec.
  unfold rows_to_strings_z_29.
  rewrite filter_prefix_rows_eq_filter.
  split.
  - apply is_subsequence_map_filter.
  - intros s. apply In_map_filter_prefix.
Qed.

(* ================= separation-logic helper ================= *)

Lemma ptr_seg_snoc : forall data k l a,
  0 <= k ->
  ((data + k * sizeof(PTR)) # Ptr |-> a) ** PtrArray.seg data 0 k l
  |-- PtrArray.seg data 0 (k+1) (l ++ (a :: nil)).
Proof.
  intros data k l a Hk.
  rewrite sizeof_ptr.
  assert (H : (data + k * 4) # Ptr |-> a |-- PtrArray.seg data k (k+1) (a :: nil)).
  { apply (PtrArray.seg_single data k a). }
  sep_apply H.
  sep_apply (PtrArray.seg_merge_to_seg data 0 k (k+1) l (a :: nil) ltac:(lia)).
  entailer!.
Qed.

(* ================= verification conditions ================= *)

Lemma proof_of_filter_by_prefix_entail_wit_1 : filter_by_prefix_entail_wit_1.
Proof.
  right. intros strings_size_pre prefix_l rows retval retval_2 retval_3
    PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10.
  Exists (@nil (list Z)).
  assert (Hfp : filter_prefix_state_29 rows prefix_l 0 nil).
  { unfold filter_prefix_state_29. split.
    - pose proof (Zlength_nonneg rows). lia.
    - unfold filter_prefix_prefix_29. reflexivity. }
  entailer!.
Qed.

Lemma proof_of_filter_by_prefix_entail_wit_2_1 : filter_by_prefix_entail_wit_2_1.
Proof.
  right. intros strings_size_pre prefix_l rows data output_ptrs_2 output_rows_2 plen out
    output_size i row_ptr retval
    PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13
    PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22.
  pose proof PreH18 as PreH18b. destruct PreH18b as [Hrows_len _].
  pose proof (rows_wf_at rows strings_size_pre i PreH18 ltac:(lia)) as [Hrow [Hvalid Hlen]].
  rewrite PreH13 in PreH4.
  assert (Hpref : String.prefix (string_of_list_z_29 prefix_l) (row_string_z_29 (Znth i rows nil)) = true).
  { unfold row_string_z_29.
    apply (proj2 (strncmp_prefix_bridge (row_payload_z_29 (Znth i rows nil)) prefix_l retval Hvalid PreH19 PreH4)).
    exact PreH1. }
  destruct PreH22 as [Hk Hout].
  assert (Hstep : filter_prefix_prefix_29 rows prefix_l (i+1) = output_rows_2 ++ (Znth i rows nil :: nil)).
  { rewrite (filter_prefix_prefix_step rows prefix_l i ltac:(lia)).
    rewrite Hpref. rewrite <- Hout. reflexivity. }
  assert (HZr : Zlength (output_rows_2 ++ (Znth i rows nil :: nil)) = output_size + 1).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil. lia. }
  assert (HZp : Zlength (output_ptrs_2 ++ (row_ptr :: nil)) = output_size + 1).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil. lia. }
  assert (Hfps : filter_prefix_state_29 rows prefix_l (i+1) (output_rows_2 ++ (Znth i rows nil :: nil))).
  { unfold filter_prefix_state_29. split; [lia | symmetry; exact Hstep]. }
  Exists (output_ptrs_2 ++ (row_ptr :: nil)) (output_rows_2 ++ (Znth i rows nil :: nil)).
  sep_apply (ptr_seg_snoc data output_size output_ptrs_2 row_ptr ltac:(lia)).
  entailer!.
Qed.

Lemma proof_of_filter_by_prefix_entail_wit_2_2 : filter_by_prefix_entail_wit_2_2.
Proof.
  right. intros strings_size_pre prefix_l rows output_ptrs_2 output_rows_2 plen out
    output_size i retval
    PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13
    PreH14 PreH15 PreH16 PreH17 PreH18 PreH19 PreH20 PreH21 PreH22.
  pose proof PreH18 as PreH18b. destruct PreH18b as [Hrows_len _].
  pose proof (rows_wf_at rows strings_size_pre i PreH18 ltac:(lia)) as [Hrow [Hvalid Hlen]].
  rewrite PreH13 in PreH4.
  assert (Hpref : String.prefix (string_of_list_z_29 prefix_l) (row_string_z_29 (Znth i rows nil)) = false).
  { destruct (String.prefix (string_of_list_z_29 prefix_l) (row_string_z_29 (Znth i rows nil))) eqn:E;
      [| reflexivity].
    exfalso. apply PreH1.
    unfold row_string_z_29 in E.
    apply (proj1 (strncmp_prefix_bridge (row_payload_z_29 (Znth i rows nil)) prefix_l retval Hvalid PreH19 PreH4)).
    exact E. }
  destruct PreH22 as [Hk Hout].
  assert (Hstep : filter_prefix_prefix_29 rows prefix_l (i+1) = output_rows_2).
  { rewrite (filter_prefix_prefix_step rows prefix_l i ltac:(lia)).
    rewrite Hpref.
    replace (if false then (Znth i rows nil :: nil) else (@nil (list Z))) with (@nil (list Z)) by reflexivity.
    rewrite app_nil_r. symmetry. exact Hout. }
  assert (Hfps : filter_prefix_state_29 rows prefix_l (i+1) output_rows_2).
  { unfold filter_prefix_state_29. split; [lia | symmetry; exact Hstep]. }
  Exists output_rows_2.
  entailer!.
Qed.

Lemma proof_of_filter_by_prefix_return_wit_1 : filter_by_prefix_return_wit_1.
Proof.
  right. intros strings_size_pre prefix_l rows data_2 output_ptrs_2 output_rows_2 plen out
    output_size_2 i
    PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13
    PreH14 PreH15 PreH16 PreH17.
  assert (Hspec : problem_29_spec_z rows prefix_l output_rows_2).
  { destruct PreH17 as [Hk Hout]. destruct PreH13 as [Hrows_len _].
    assert (Hieq : i = Zlength rows) by lia.
    rewrite Hout. unfold filter_prefix_prefix_29. rewrite Hieq, firstn_all_Z.
    apply problem_29_spec_filter. }
  Exists output_ptrs_2 output_rows_2.
  rewrite <- PreH9.
  entailer!.
Qed.

Lemma proof_of_filter_by_prefix_partial_solve_wit_5_pure_split_goal_1 : filter_by_prefix_partial_solve_wit_5_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_filter_by_prefix_partial_solve_wit_5_pure_split_goal_2 : filter_by_prefix_partial_solve_wit_5_pure_split_goal_2.
Proof. Abort.

Lemma proof_of_filter_by_prefix_partial_solve_wit_5_pure_split_goal_3 : filter_by_prefix_partial_solve_wit_5_pure_split_goal_3.
Proof. Abort.

Lemma proof_of_filter_by_prefix_partial_solve_wit_5_pure_split_goal_4 : filter_by_prefix_partial_solve_wit_5_pure_split_goal_4.
Proof. Abort.

Lemma proof_of_filter_by_prefix_partial_solve_wit_5_pure : filter_by_prefix_partial_solve_wit_5_pure.
Proof.
  left. intros prefix_pre strings_size_pre strings_pre prefix_l rows cmp_v data output_ptrs
    output_rows plen out output_size i row_ptr
    PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13
    PreH14 PreH15 PreH16 PreH17.
  pose proof (rows_wf_at rows strings_size_pre i PreH13 ltac:(lia)) as [Hrow [Hvalid Hlen]].
  pose proof (string_length_nonneg prefix_l) as Hnn.
  entailer!.
Qed.

Lemma proof_of_filter_by_prefix_which_implies_wit_1_split_goal_spatial : filter_by_prefix_which_implies_wit_1_split_goal_spatial.
Proof. Abort.

Lemma proof_of_filter_by_prefix_which_implies_wit_1 : filter_by_prefix_which_implies_wit_1.
Proof.
  right. intros rows i strings_size row_ptr_2 dflt PreH1 PreH2 PreH3 PreH4.
  pose proof PreH4 as PreH4b. destruct PreH4b as [Hrows_len _].
  pose proof (rows_wf_at rows strings_size i PreH4 ltac:(lia)) as [Hrow [Hvalid Hlen]].
  assert (Hdef : Znth i rows dflt = c_string (row_payload_z_29 (Znth i rows nil))).
  { rewrite (Znth_default_irrel rows i dflt nil) by lia. exact Hrow. }
  assert (Hzlen : Zlength (Znth i rows dflt) = string_length (row_payload_z_29 (Znth i rows nil)) + 1).
  { rewrite Hdef. unfold c_string, string_length. rewrite Zlength_app, Zlength_cons, Zlength_nil. lia. }
  rewrite Hzlen, Hdef. entailer!.
Qed.

Lemma proof_of_filter_by_prefix_which_implies_wit_2_split_goal_spatial : filter_by_prefix_which_implies_wit_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_filter_by_prefix_which_implies_wit_2 : filter_by_prefix_which_implies_wit_2.
Proof.
  right. intros rows row_ptr i strings_size strings PreH1 PreH2 PreH3 PreH4.
  pose proof PreH4 as PreH4b. destruct PreH4b as [Hrows_len _].
  pose proof (rows_wf_at rows strings_size i PreH4 ltac:(lia)) as [Hrow [Hvalid Hlen]].
  assert (Hzlen : Zlength (Znth i rows nil) = string_length (row_payload_z_29 (Znth i rows nil)) + 1).
  { rewrite Hrow at 1. unfold c_string, string_length. rewrite Zlength_app, Zlength_cons, Zlength_nil. lia. }
  rewrite <- Hzlen, <- Hrow.
  pose proof (CharPtrArray2.missing_i_merge_to_full strings i strings_size row_ptr rows (Znth i rows nil)) as Hmerge.
  change (CharPtrArray2.ElemArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil))
    with (CharArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil)) in Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  rewrite sizeof_ptr.
  sep_apply (Hmerge ltac:(lia)).
  rewrite replace_Znth_Znth by lia.
  entailer!.
Qed.
