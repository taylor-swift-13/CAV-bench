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
From SimpleC.EE.CAV.verify_20260707_1614124939_p029_filter_by_prefix Require Import p029_filter_by_prefix_goal.
From SimpleC.EE.CAV.verify_20260707_1614124939_p029_filter_by_prefix Require Import p029_filter_by_prefix_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p029_filter_by_prefix.
Local Open Scope sac.

(* Helper: firstn (length prefix) l = prefix from Znth equality *)
Lemma firstn_Znth_eq {A : Type} (prefix l : list A) (d : A) :
  (length prefix <= length l)%nat ->
  (forall k, 0 <= k < Zlength prefix -> Znth k l d = Znth k prefix d) ->
  firstn (length prefix) l = prefix.
Proof.
  revert l; induction prefix as [|a prefix IH]; intros l0 Hlen Heq.
  - reflexivity.
  - destruct l0 as [|b l0'].
    + simpl in Hlen. lia.
    + simpl.
      f_equal.
      * assert (H0 : 0 <= 0 < Zlength (a :: prefix)).
        { rewrite Zlength_cons. pose proof (Zlength_nonneg prefix). lia. }
        specialize (Heq 0 H0).
        rewrite Znth0_cons in Heq.
        exact Heq.
      * apply IH.
        -- simpl in Hlen. lia.
        -- intros k Hk.
           assert (Hk' : 0 <= k + 1 < Zlength (a :: prefix)).
           { rewrite Zlength_cons in *. pose proof (Zlength_nonneg prefix). lia. }
           specialize (Heq (k + 1) Hk').
           rewrite Znth_cons in Heq by lia.
           rewrite Znth_cons in Heq by lia.
           replace (k + 1 - 1) with k in Heq by lia.
           exact Heq.
Qed.

(* Helper: EmptyString is a prefix of any string *)
Lemma prefix_empty_l : forall s, String.prefix EmptyString s = true.
Proof. induction s; simpl; auto. Qed.

(* Helper: string_of_list_z_29 preserves prefix *)
Lemma string_of_list_z_29_prefix_aux :
  forall prefix l,
    Zlength prefix <= Zlength l ->
    sublist 0 (Zlength prefix) l = prefix ->
    String.prefix (string_of_list_z_29 prefix) (string_of_list_z_29 l) = true.
Proof.
  intros prefix l Hlen Hsub.
  unfold sublist in Hsub.
  simpl in Hsub.
  assert (Hfirstn : firstn (length prefix) l = prefix).
  {
    replace (length prefix) with (Z.to_nat (Zlength prefix)).
    - exact Hsub.
    - rewrite Zlength_correct. rewrite Nat2Z.id. reflexivity.
  }
  clear Hsub.
  revert l Hlen Hfirstn.
  induction prefix as [|c prefix IH]; intros l Hlen Hfirstn.
  - rewrite prefix_empty_l. reflexivity.
  - destruct l as [|h l'].
    + simpl in Hfirstn. discriminate.
    + simpl string_of_list_z_29.
      simpl in Hfirstn.
      injection Hfirstn as Hch Heq_tail.
      subst h.
      replace (string_of_list_z_29 (firstn (Datatypes.length prefix) l')) with (string_of_list_z_29 prefix).
      * simpl. destruct (ascii_dec (ascii_of_z_29 c) (ascii_of_z_29 c)) as [_ | Hcontra].
        -- apply IH.
           ++ rewrite !Zlength_cons in Hlen. pose proof (Zlength_nonneg prefix). lia.
           ++ exact Heq_tail.
        -- contradiction.
      * rewrite Heq_tail. reflexivity.
Qed.

(* Helper: prefix_match from strncmp_result = 0 *)
Lemma prefix_match_from_strncmp_zero :
  forall payload prefix_l plen,
    valid_string payload ->
    valid_string prefix_l ->
    plen = string_length prefix_l ->
    strncmp_result payload prefix_l plen 0 ->
    String.prefix (string_of_list_z_29 prefix_l) (string_of_list_z_29 payload) = true.
Proof.
  intros payload prefix_l plen Hvalid_p Hvalid_pref Hplen Hstrncmp.
  unfold strncmp_result in Hstrncmp.
  destruct Hstrncmp as [j [Hj1 [Hj2 [Hj3 [Hj4 Hj5]]]]].
  subst plen.
  assert (Hj_eq : j = string_length prefix_l).
  {
    destruct Hj5 as [[Hjn Hret0] | [Hjlt [Hretdiff Hjdiff]]].
    - exact Hjn.
    - symmetry in Hretdiff. rewrite Z.sub_move_0_r in Hretdiff.
      destruct Hjdiff as [Hpayload0 | Hdiff].
      + rewrite Hpayload0 in Hretdiff.
        assert (Hj_bound : 0 <= j < Zlength prefix_l).
        { destruct Hj1 as [Hj_low _]. split. exact Hj_low. unfold string_length in Hjlt. exact Hjlt. }
        assert (Hprefix0 : Znth j (c_string prefix_l) 0 <> 0).
        { unfold c_string.
          rewrite app_Znth1 with (l := prefix_l) (l' := (0 :: nil)%list) (i := j) by exact Hj_bound.
          unfold valid_string, no_inner_nul in Hvalid_pref.
          destruct Hvalid_pref as [_ Hno].
          apply Hno.
          exact Hj_bound. }
        symmetry in Hretdiff. exfalso. apply Hprefix0. exact Hretdiff.
      + exfalso. apply Hdiff. exact Hretdiff.
  }
  subst j.
  apply string_of_list_z_29_prefix_aux.
  - unfold string_length in Hj2 |- *. exact Hj2.
  - assert (Hfirstn : firstn (length prefix_l) payload = prefix_l).
    { apply (firstn_Znth_eq _ _ 0).
      + apply Nat2Z.inj_le. rewrite <- !Zlength_correct. unfold string_length in Hj2. exact Hj2.
      + intros k Hk.
        assert (Hk_payload : 0 <= k < Zlength payload).
        { destruct Hk as [Hk_low Hk_high]. split. exact Hk_low.
          apply Z.lt_le_trans with (m := Zlength prefix_l).
          - exact Hk_high.
          - unfold string_length in Hj2. exact Hj2. }
        assert (Hc_string_eq : forall s k0, 0 <= k0 < Zlength s -> Znth k0 (c_string s) 0 = Znth k0 s 0).
        { intros s k0 Hk0. apply c_string_Znth_inside. unfold string_length. exact Hk0. }
        assert (Hchars : Znth k (c_string payload) 0 = Znth k (c_string prefix_l) 0).
        { apply Hj4. unfold string_length. exact Hk. }
        rewrite Hc_string_eq in Hchars by exact Hk_payload.
        rewrite Hc_string_eq in Hchars by exact Hk.
        exact Hchars. }
    unfold sublist. simpl.
    replace (Z.to_nat (Zlength prefix_l)) with (length prefix_l).
    + exact Hfirstn.
    + symmetry. rewrite Zlength_correct. apply Nat2Z.id.
Qed.

(* Helper: ascii_of_z_29 is injective on ASCII codes *)
Lemma ascii_of_z_29_inj :
  forall x y,
    0 <= x <= 127 ->
    0 <= y <= 127 ->
    ascii_of_z_29 x = ascii_of_z_29 y ->
    x = y.
Proof.
  intros x y Hx Hy Heq.
  unfold ascii_of_z_29 in Heq.
  assert (Htx : (Z.to_nat x <= 127)%nat).
  { destruct Hx as [Hx_low Hx_high]. rewrite Z2Nat.inj_le in Hx_high; [ | exact Hx_low | apply Zle_is_le_bool; reflexivity].
    replace (Z.to_nat 127) with 127%nat in Hx_high by reflexivity. exact Hx_high. }
  assert (Hty : (Z.to_nat y <= 127)%nat).
  { destruct Hy as [Hy_low Hy_high]. rewrite Z2Nat.inj_le in Hy_high; [ | exact Hy_low | apply Zle_is_le_bool; reflexivity].
    replace (Z.to_nat 127) with 127%nat in Hy_high by reflexivity. exact Hy_high. }
  assert (Hn : Z.to_nat x = Z.to_nat y).
  { apply (f_equal nat_of_ascii) in Heq.
    rewrite nat_ascii_embedding in Heq by lia.
    rewrite nat_ascii_embedding in Heq by lia.
    exact Heq. }
  apply Z2Nat.inj; lia.
Qed.

Lemma valid_string_head_bound :
  forall s h t, s = h :: t -> valid_string s -> 0 <= h <= 127.
Proof.
  intros s h t Hs Hvalid. subst s.
  unfold valid_string, all_ascii in Hvalid.
  destruct Hvalid as [Hascii _].
  specialize (Hascii 0).
  assert (Hbounds : 0 <= 0 < Zlength (h :: t)).
  { split. apply Z.le_refl. rewrite Zlength_cons. apply Zle_lt_succ. apply Zlength_nonneg. }
  apply Hascii in Hbounds.
  exact Hbounds.
Qed.

(* Helper: if String.prefix of string_of_list_z_29 is true, then the
   corresponding Z-lists agree up to the prefix length. *)
Lemma prefix_match_implies_chars_eq :
  forall payload prefix_l,
    valid_string payload ->
    valid_string prefix_l ->
    String.prefix (string_of_list_z_29 prefix_l) (string_of_list_z_29 payload) = true ->
    forall k,
      0 <= k < string_length prefix_l ->
      Znth k (c_string payload) 0 = Znth k (c_string prefix_l) 0.
Proof.
  intros payload0 prefix_l Hvalid_p Hvalid_pref Hpref k Hk.
  revert payload0 Hvalid_p Hvalid_pref Hpref k Hk.
  induction prefix_l as [|c prefix IH]; intros payload0 Hvalid_p Hvalid_pref Hpref k Hk.
  - simpl in Hpref. unfold string_length in Hk. simpl in Hk.
    destruct Hk as [Hk_low Hk_high]. apply Zlt_not_le in Hk_high. contradiction.
  - destruct payload0 as [|h t].
    + simpl in Hpref. discriminate.
    + simpl in Hpref.
      destruct (ascii_dec (ascii_of_z_29 c) (ascii_of_z_29 h)) eqn:Hdec.
      * assert (Hhc : h = c).
        { apply ascii_of_z_29_inj.
          - apply (valid_string_head_bound (h :: t) h t); auto.
          - apply (valid_string_head_bound (c :: prefix) c prefix); auto.
          - exact (eq_sym e). }
        subst h.
        destruct (Z.eq_dec k 0) as [Hk0 | Hkpos].
        -- subst k. simpl. reflexivity.
        -- assert (Hk' : 0 <= k - 1 < string_length prefix).
           { unfold string_length in Hk. rewrite Zlength_cons in Hk.
             destruct Hk as [Hk_low Hk_high].
             assert (Hkpos' : 0 < k).
             { apply Zle_lt_or_eq in Hk_low. destruct Hk_low; [auto | subst; contradiction]. }
             split.
             - apply (Z.le_0_sub k 1). apply (Zlt_le_succ 0 k). exact Hkpos'.
             - apply Z.lt_le_trans with (m := k).
               + apply Z.lt_pred_l.
               + apply (proj1 (Z.lt_succ_r k (Zlength prefix))). exact Hk_high. }
           rewrite Znth_cons by lia. rewrite Znth_cons by lia.
           replace (k - 1 + 1) with k by lia.
           apply (IH t).
           ++ exact Hvalid_p.
           ++ unfold valid_string in Hvalid_pref. destruct Hvalid_pref as [Hascii Hno]. split.
              ** intros i Hi. specialize (Hascii (i + 1)). unfold string_length in Hascii. rewrite Zlength_cons in Hascii. assert (0 <= i + 1 < Zlength (c :: prefix)) by lia. apply Hascii in H. simpl in H. lia.
              ** intros i Hi. specialize (Hno (i + 1)). unfold string_length in Hno. rewrite Zlength_cons in Hno. assert (0 <= i + 1 < Zlength (c :: prefix)) by lia. apply Hno in H. simpl in H. lia.
           ++ simpl in Hpref. rewrite e in Hpref. simpl in Hpref. exact Hpref.
           ++ exact Hk'.
      * discriminate.
Qed.

(* Helper: ~prefix_match from strncmp_result <> 0 *)
Lemma prefix_match_from_strncmp_nonzero :
  forall payload prefix_l plen ret,
    valid_string payload ->
    valid_string prefix_l ->
    plen = string_length prefix_l ->
    ret <> 0 ->
    strncmp_result payload prefix_l plen ret ->
    String.prefix (string_of_list_z_29 prefix_l) (string_of_list_z_29 payload) = false.
Proof.
  intros payload prefix_l plen ret Hvalid_p Hvalid_pref Hplen Hret Hstrncmp.
  destruct (String.prefix (string_of_list_z_29 prefix_l) (string_of_list_z_29 payload)) eqn:Heq.
  - exfalso.
    assert (Hstrncmp0 : strncmp_result payload prefix_l plen 0).
    { subst plen. unfold strncmp_result.
      exists (string_length prefix_l). repeat split.
      - apply string_length_nonneg.
      - unfold string_length. lia.
      - unfold string_length. lia.
      - intros k Hk. apply prefix_match_implies_chars_eq; auto.
      - left. auto. }
    unfold strncmp_result in Hstrncmp, Hstrncmp0.
    destruct Hstrncmp as [j [Hj1 [Hj2 [Hj3 [Hj4 Hj5]]]]].
    destruct Hstrncmp0 as [j0 [Hj01 [Hj02 [Hj03 [Hj04 Hj05]]]]].
    subst plen.
    destruct Hj5 as [[Hjn Hret0] | [Hjlt [Hretdiff Hjdiff]]].
    + subst j. subst ret. contradiction.
    + destruct Hj05 as [[Hj0n Hret00] | [Hj0lt [Hretdiff0 Hjdiff0]]].
      * subst j0.
        assert (Hchars : Znth j (c_string payload) 0 = Znth j (c_string prefix_l) 0).
        { apply Hj03. lia. }
        destruct Hjdiff as [Hpayload0 | Hdiff].
        -- rewrite Hpayload0 in Hchars.
           assert (Hprefix0 : Znth j (c_string prefix_l) 0 <> 0).
           { rewrite c_string_Znth_inside by (unfold string_length in Hjlt; lia).
             unfold valid_string, no_inner_nul in Hvalid_pref.
             destruct Hvalid_pref as [_ Hno].
             apply Hno.
             unfold string_length in Hjlt. lia. }
           symmetry in Hchars. contradiction.
        -- contradiction.
      * lia.
  - reflexivity.
Qed.

(* Helper: filter_prefix_rows_29 on app with single element *)
Lemma filter_prefix_rows_29_app_snoc :
  forall l prefix x,
    filter_prefix_rows_29 (l ++ [x]) prefix =
      filter_prefix_rows_29 l prefix ++
      (if String.prefix (string_of_list_z_29 prefix) (row_string_z_29 x) then [x] else nil).
Proof.
  intros l prefix x.
  induction l as [|h t IH]; simpl.
  - destruct (String.prefix (string_of_list_z_29 prefix) (row_string_z_29 x)); simpl; reflexivity.
  - rewrite IH. simpl. destruct (String.prefix (string_of_list_z_29 prefix) (row_string_z_29 h)); simpl; reflexivity.
Qed.

(* Helper: filter_prefix_prefix_29 update on i -> i+1 when match *)
Lemma filter_prefix_prefix_29_step_match :
  forall rows prefix i,
    0 <= i < Zlength rows ->
    String.prefix (string_of_list_z_29 prefix) (row_string_z_29 (Znth i rows nil)) = true ->
    filter_prefix_prefix_29 rows prefix (i + 1) =
      filter_prefix_prefix_29 rows prefix i ++ [Znth i rows nil].
Proof.
  intros rows prefix i Hi Hmatch.
  unfold filter_prefix_prefix_29.
  assert (Hfirstn : firstn (Z.to_nat (i + 1)) rows = firstn (Z.to_nat i) rows ++ [Znth i rows nil]).
  {
    rewrite Z.to_nat_add.
    assert (Z.to_nat 1 = 1%nat) by reflexivity.
    rewrite H.
    assert (Hi_nat : Z.to_nat i < Zlength rows).
    { pose proof (Zlength_nonneg rows). unfold Zlength. rewrite Zlength_correct. lia. }
    pose proof (firstn_snoc (Z.to_nat i) rows (Znth i rows nil) Hi_nat) as Hsnoc.
    rewrite Nat.add_1_r in Hsnoc.
    exact Hsnoc.
  }
  rewrite Hfirstn.
  rewrite filter_prefix_rows_29_app_snoc.
  rewrite Hmatch.
  simpl.
  reflexivity.
Qed.

(* Helper: filter_prefix_prefix_29 update on i -> i+1 when no match *)
Lemma filter_prefix_prefix_29_step_no_match :
  forall rows prefix i,
    0 <= i < Zlength rows ->
    String.prefix (string_of_list_z_29 prefix) (row_string_z_29 (Znth i rows nil)) = false ->
    filter_prefix_prefix_29 rows prefix (i + 1) =
      filter_prefix_prefix_29 rows prefix i.
Proof.
  intros rows prefix i Hi Hnomatch.
  unfold filter_prefix_prefix_29.
  assert (Hfirstn : firstn (Z.to_nat (i + 1)) rows = firstn (Z.to_nat i) rows ++ [Znth i rows nil]).
  {
    rewrite Z.to_nat_add.
    assert (Z.to_nat 1 = 1%nat) by reflexivity.
    rewrite H.
    assert (Hi_nat : Z.to_nat i < Zlength rows).
    { pose proof (Zlength_nonneg rows). unfold Zlength. rewrite Zlength_correct. lia. }
    pose proof (firstn_snoc (Z.to_nat i) rows (Znth i rows nil) Hi_nat) as Hsnoc.
    rewrite Nat.add_1_r in Hsnoc.
    exact Hsnoc.
  }
  rewrite Hfirstn.
  rewrite filter_prefix_rows_29_app_snoc.
  rewrite Hnomatch.
  simpl.
  reflexivity.
Qed.

(* Helper: problem_29_spec_z holds for filter_prefix_rows_29 *)
Lemma filter_prefix_spec_correct :
  forall rows prefix,
    problem_29_spec_z rows prefix (filter_prefix_rows_29 rows prefix).
Proof.
  intros rows prefix.
  unfold problem_29_spec_z, problem_29_spec.
  assert (Hmain :
    forall rows,
      is_subsequence (rows_to_strings_z_29 (filter_prefix_rows_29 rows prefix)) (rows_to_strings_z_29 rows) /\
      (forall s, In s (rows_to_strings_z_29 (filter_prefix_rows_29 rows prefix)) <->
        (In s (rows_to_strings_z_29 rows) /\ String.prefix (string_of_list_z_29 prefix) s = true))).
  { induction rows as [|r rs IH]; simpl.
    - split; auto.
      intros s. split; [intros [] | intros [_ H]]; contradiction.
    - destruct (String.prefix (string_of_list_z_29 prefix) (row_string_z_29 r)) eqn:Hp; simpl.
      + destruct IH as [Hsub Hiff]. split.
        * unfold is_subsequence. simpl. right. exact Hsub.
        * intros s. simpl. split.
          -- intros [Heq | Hin].
             ++ subst s. split; [left; reflexivity | exact Hp].
             ++ apply Hiff in Hin. destruct Hin as [Hin1 Hin2]. split; [right; exact Hin1 | exact Hin2].
          -- intros [Hin1 Hin2]. destruct Hin1 as [Heq | Hin1].
             ++ subst s. left. reflexivity.
             ++ right. apply Hiff. split; [exact Hin1 | exact Hin2].
      + destruct IH as [Hsub Hiff]. split.
        * exact Hsub.
        * intros s. simpl. split.
          -- intros Hin. apply Hiff in Hin. destruct Hin as [Hin1 Hin2]. split; [right; exact Hin1 | exact Hin2].
          -- intros [Hin1 Hin2]. destruct Hin1 as [Heq | Hin1].
             ++ subst s. rewrite Hp in Hin2. contradiction.
             ++ right. apply Hiff. split; [exact Hin1 | exact Hin2]. }
  destruct Hmain as [Hsub Hiff].
  split; auto.
Qed.

Lemma proof_of_filter_by_prefix_entail_wit_1 : filter_by_prefix_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z).
  Exists (@nil (@list Z)).
  sep_apply PtrArray.undef_full_to_undef_seg.
  rewrite (PtrArray.seg_empty retval_3 0 0).
  unfold store_string.
  split_pure_spatial.
  - cancel (PtrArray.undef_seg retval_3 0 strings_size_pre).
    cancel (CharPtrArray2.full strings_pre strings_size_pre rows).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact PreH5.
    + dump_pre_spatial. exact PreH6.
    + dump_pre_spatial. exact PreH3.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact PreH1.
    + dump_pre_spatial. exact PreH2.
    + dump_pre_spatial. exact PreH7.
    + dump_pre_spatial. exact PreH8.
    + dump_pre_spatial. exact PreH9.
    + dump_pre_spatial. exact PreH10.
    + dump_pre_spatial.
      unfold filter_prefix_state_29.
      split.
      * pose proof PreH7. unfold rows_well_formed_29 in H.
        destruct H as [Hlen _]. lia.
      * unfold filter_prefix_prefix_29.
        rewrite Z.to_nat_0.
        simpl.
        reflexivity.
    + dump_pre_spatial. exact PreH2.
Qed.

Lemma proof_of_filter_by_prefix_entail_wit_2 : filter_by_prefix_entail_wit_2.
Proof.
  pre_process.
  sep_apply_l_atomic (CharPtrArray2.full_split_to_missing_i strings_pre i strings_size_pre rows).
  Exists output_ptrs_2.
  Exists output_rows_2.
  unfold store_string.
  split_pure_spatial.
  - cancel (PtrArray.seg data 0 output_size output_ptrs_2).
    cancel (PtrArray.undef_seg data output_size strings_size_pre).
    cancel (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows).
    cancel (store_string prefix_pre prefix_l).
  - split_pures.
    + dump_pre_spatial. exact PreH2.
    + dump_pre_spatial. exact PreH1.
    + dump_pre_spatial. exact PreH4.
    + dump_pre_spatial. exact PreH5.
    + dump_pre_spatial. exact PreH6.
    + dump_pre_spatial. exact PreH7.
    + dump_pre_spatial. exact PreH8.
    + dump_pre_spatial. exact PreH9.
    + dump_pre_spatial. exact PreH10.
    + dump_pre_spatial. exact PreH11.
    + dump_pre_spatial. exact PreH12.
    + dump_pre_spatial. exact PreH13.
    + dump_pre_spatial. exact PreH14.
    + dump_pre_spatial. exact PreH15.
Qed.

Lemma proof_of_filter_by_prefix_entail_wit_3 : filter_by_prefix_entail_wit_3.
Proof.
  pre_process.
  Exists (row_payload_z_29 (Znth i rows nil)).
  Exists output_ptrs_2.
  Exists output_rows_2.
  unfold store_string.
  split_pure_spatial.
  - cancel (PtrArray.seg data 0 output_size output_ptrs_2).
    cancel (PtrArray.undef_seg data output_size strings_size_pre).
    cancel (CharPtrArray2.missing_i strings_pre strings_size_pre i row_ptr rows).
    cancel (store_string prefix_pre prefix_l).
  - split_pures.
    + dump_pre_spatial. reflexivity.
    + dump_pre_spatial. exact PreH1.
    + dump_pre_spatial. exact PreH2.
    + dump_pre_spatial. exact PreH3.
    + dump_pre_spatial. exact PreH4.
    + dump_pre_spatial. exact PreH5.
    + dump_pre_spatial. exact PreH6.
    + dump_pre_spatial. exact PreH7.
    + dump_pre_spatial. exact PreH8.
    + dump_pre_spatial. exact PreH9.
    + dump_pre_spatial. exact PreH10.
    + dump_pre_spatial. exact PreH11.
    + dump_pre_spatial. exact PreH12.
    + dump_pre_spatial. exact PreH13.
    + dump_pre_spatial. exact PreH14.
    + dump_pre_spatial.
      pose proof PreH11. unfold rows_well_formed_29 in H.
      destruct H as [_ Hwf].
      specialize (Hwf i).
      assert (0 <= i < strings_size_pre) by (split; auto).
      apply Hwf in H0.
      unfold row_payload_z_29 in H0.
      destruct H0 as [Hrow _ _].
      exact Hrow.
    + dump_pre_spatial.
      pose proof PreH11. unfold rows_well_formed_29 in H.
      destruct H as [_ Hwf].
      specialize (Hwf i).
      assert (0 <= i < strings_size_pre) by (split; auto).
      apply Hwf in H0.
      destruct H0 as [_ [Hval _] _].
      exact Hval.
    + dump_pre_spatial.
      pose proof PreH11. unfold rows_well_formed_29 in H.
      destruct H as [_ Hwf].
      specialize (Hwf i).
      assert (0 <= i < strings_size_pre) by (split; auto).
      apply Hwf in H0.
      destruct H0 as [_ [_ Hlen] _].
      exact Hlen.
    + dump_pre_spatial.
      pose proof PreH11. unfold rows_well_formed_29 in H.
      destruct H as [_ Hwf].
      specialize (Hwf i).
      assert (0 <= i < strings_size_pre) by (split; auto).
      apply Hwf in H0.
      destruct H0 as [Hrow _ _].
      unfold row_payload_z_29.
      rewrite Hrow.
      unfold c_string.
      rewrite Zlength_app.
      simpl.
      lia.
    + dump_pre_spatial. exact PreH15.
Qed.

Lemma proof_of_filter_by_prefix_entail_wit_4_1 : filter_by_prefix_entail_wit_4_1.
Proof.
  pre_process.
  Exists (app output_ptrs_2 (cons row_ptr nil)).
  Exists (app output_rows_2 (cons (Znth i rows nil) nil)).
  unfold store_string.
  split_pure_spatial.
  - rewrite replace_Znth_Znth by lia.
    sep_apply (CharPtrArray2.missing_i_merge_to_full strings_pre i strings_size_pre row_ptr rows (Znth i rows nil));
    try lia.
    rewrite replace_Znth_Znth by lia.
    cancel (CharPtrArray2.full strings_pre strings_size_pre rows).
    cancel (PtrArray.undef_seg data (output_size + 1) strings_size_pre).
    cancel (store_string prefix_pre prefix_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact PreH4.
    + dump_pre_spatial. exact PreH5.
    + dump_pre_spatial. exact PreH6.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. rewrite Zlength_app. simpl. rewrite PreH9. lia.
    + dump_pre_spatial. rewrite Zlength_app. simpl. rewrite PreH10. lia.
    + dump_pre_spatial.
      unfold filter_prefix_state_29.
      split.
      * pose proof PreH11. unfold rows_well_formed_29 in H.
        destruct H as [Hlen _]. lia.
      * assert (Hmatch : String.prefix (string_of_list_z_29 prefix_l) (row_string_z_29 (Znth i rows nil)) = true).
        { apply prefix_match_from_strncmp_zero.
          - exact PreH13.
          - exact PreH12.
          - exact PreH6.
          - exact PreH2. }
        pose proof PreH11. unfold rows_well_formed_29 in H.
        destruct H as [_ Hwf].
        specialize (Hwf i).
        assert (0 <= i < strings_size_pre) by (split; auto).
        apply Hwf in H0.
        destruct H0 as [Hrow _ _].
        pose proof PreH15. unfold filter_prefix_state_29 in H0.
        destruct H0 as [_ Hstate].
        rewrite Hstate.
        apply filter_prefix_prefix_29_step_match; auto.
        split; auto.
    + dump_pre_spatial. exact PreH12.
    + dump_pre_spatial. exact PreH13.
    + dump_pre_spatial. exact PreH14.
    + dump_pre_spatial. exact PreH15.
    + dump_pre_spatial. exact PreH16.
    + dump_pre_spatial. exact PreH17.
    + dump_pre_spatial. exact PreH18.
    + dump_pre_spatial. exact PreH19.
Qed.

Lemma proof_of_filter_by_prefix_entail_wit_4_2 : filter_by_prefix_entail_wit_4_2.
Proof.
  pre_process.
  Exists output_ptrs_2.
  Exists output_rows_2.
  unfold store_string.
  split_pure_spatial.
  - rewrite replace_Znth_Znth by lia.
    sep_apply (CharPtrArray2.missing_i_merge_to_full strings_pre i strings_size_pre row_ptr rows (Znth i rows nil));
    try lia.
    rewrite replace_Znth_Znth by lia.
    cancel (CharPtrArray2.full strings_pre strings_size_pre rows).
    cancel (PtrArray.undef_seg data output_size strings_size_pre).
    cancel (PtrArray.seg data 0 output_size output_ptrs_2).
    cancel (store_string prefix_pre prefix_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact PreH4.
    + dump_pre_spatial. exact PreH5.
    + dump_pre_spatial. exact PreH6.
    + dump_pre_spatial. exact PreH7.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact PreH9.
    + dump_pre_spatial. exact PreH10.
    + dump_pre_spatial.
      unfold filter_prefix_state_29.
      split.
      * pose proof PreH11. unfold rows_well_formed_29 in H.
        destruct H as [Hlen _]. lia.
      * assert (Hnomatch : String.prefix (string_of_list_z_29 prefix_l) (row_string_z_29 (Znth i rows nil)) = false).
        { apply prefix_match_from_strncmp_nonzero.
          - exact PreH13.
          - exact PreH12.
          - exact PreH6.
          - exact PreH1.
          - exact PreH2. }
        pose proof PreH15. unfold filter_prefix_state_29 in H.
        destruct H as [_ Hstate].
        rewrite Hstate.
        pose proof PreH11. unfold rows_well_formed_29 in H0.
        destruct H0 as [_ Hwf].
        specialize (Hwf i).
        assert (0 <= i < strings_size_pre) by (split; auto).
        apply Hwf in H0.
        destruct H0 as [Hrow _ _].
        symmetry.
        apply filter_prefix_prefix_29_step_no_match; auto.
        split; auto.
    + dump_pre_spatial. exact PreH12.
    + dump_pre_spatial. exact PreH13.
    + dump_pre_spatial. exact PreH14.
    + dump_pre_spatial. exact PreH15.
    + dump_pre_spatial. exact PreH16.
    + dump_pre_spatial. exact PreH17.
    + dump_pre_spatial. exact PreH18.
    + dump_pre_spatial. exact PreH19.
Qed.

Lemma proof_of_filter_by_prefix_return_wit_1 : filter_by_prefix_return_wit_1.
Proof.
  pre_process.
  Exists data_2.
  Exists output_ptrs_2.
  Exists output_rows_2.
  Exists output_size_2.
  unfold store_string.
  split_pure_spatial.
  - cancel (CharPtrArray2.full strings_pre strings_size_pre rows).
    cancel (PtrArray.seg data_2 0 output_size_2 output_ptrs_2).
    cancel (PtrArray.undef_seg data_2 output_size_2 strings_size_pre).
  - split_pures.
    + dump_pre_spatial. exact PreH15.
    + dump_pre_spatial. exact PreH7.
    + dump_pre_spatial. exact PreH8.
    + dump_pre_spatial. exact PreH9.
    + dump_pre_spatial. exact PreH10.
    + dump_pre_spatial.
      assert (Hi : i = strings_size_pre) by lia.
      subst i.
      pose proof PreH11. unfold filter_prefix_state_29 in H.
      destruct H as [_ Hstate].
      rewrite Hstate.
      assert (Hfirstn : firstn (Z.to_nat strings_size_pre) rows = rows).
      { pose proof PreH12. unfold rows_well_formed_29 in H0.
        destruct H0 as [Hlen _].
        rewrite <- Hlen. rewrite firstn_all. reflexivity. }
      rewrite Hfirstn.
      apply filter_prefix_spec_correct.
Qed.
