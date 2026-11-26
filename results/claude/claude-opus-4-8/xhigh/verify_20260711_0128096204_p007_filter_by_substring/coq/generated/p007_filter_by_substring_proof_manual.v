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
From SimpleC.EE.CAV.verify_20260711_0128096204_p007_filter_by_substring Require Import p007_filter_by_substring_goal.
From SimpleC.EE.CAV.verify_20260711_0128096204_p007_filter_by_substring Require Import p007_filter_by_substring_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p007_filter_by_substring.
Local Open Scope sac.
Local Open Scope list_scope.

(* ================================================================= *)
(* Pure math bridge lemmas (proved from scratch)                     *)
(* ================================================================= *)

Notation f := string_of_list_z_7.

Lemma f_nil : f nil = EmptyString.
Proof. reflexivity. Qed.

Lemma f_cons : forall c l, f (c :: l) = String (ascii_of_z_7 c) (f l).
Proof. reflexivity. Qed.

Lemma prefix_empty : forall s, String.prefix "" s = true.
Proof. destruct s; reflexivity. Qed.

Lemma contains_nil : forall sub,
  contains_substring (f nil) sub = (if (sub =? "")%string then true else false).
Proof. reflexivity. Qed.

Lemma contains_f_cons : forall c l sub,
  contains_substring (f (c :: l)) sub =
  (if String.prefix sub (f (c :: l)) then true else contains_substring (f l) sub).
Proof. intros. rewrite f_cons. reflexivity. Qed.

Lemma ascii_z7_inj : forall a b,
  0 <= a <= 127 -> 0 <= b <= 127 ->
  ascii_of_z_7 a = ascii_of_z_7 b -> a = b.
Proof.
  intros a b Ha Hb Heq.
  unfold ascii_of_z_7 in Heq.
  apply (f_equal nat_of_ascii) in Heq.
  rewrite (nat_ascii_embedding (Z.to_nat a)) in Heq by lia.
  rewrite (nat_ascii_embedding (Z.to_nat b)) in Heq by lia.
  lia.
Qed.

Lemma prefix_true_of_match : forall sub str,
  Zlength sub <= Zlength str ->
  (forall k, 0 <= k < Zlength sub -> Znth k str 0 = Znth k sub 0) ->
  String.prefix (f sub) (f str) = true.
Proof.
  induction sub as [|a sub' IH]; intros str Hlen Hmatch.
  - rewrite f_nil. apply prefix_empty.
  - destruct str as [|b str'].
    { rewrite Zlength_nil in Hlen. rewrite Zlength_cons in Hlen.
      pose proof (Zlength_nonneg sub'). lia. }
    rewrite !f_cons. simpl.
    assert (Hb : b = a).
    { assert (H0 : 0 <= 0 < Zlength (a :: sub')).
      { rewrite Zlength_cons. pose proof (Zlength_nonneg sub'). lia. }
      specialize (Hmatch 0 H0). rewrite !Znth0_cons in Hmatch. exact Hmatch. }
    subst b.
    destruct (ascii_dec (ascii_of_z_7 a) (ascii_of_z_7 a)) as [_ | Hne]; [| congruence].
    apply IH.
    + rewrite !Zlength_cons in Hlen. lia.
    + intros k Hk.
      specialize (Hmatch (k + 1)).
      rewrite (Znth_cons 0 (k+1) a str') in Hmatch by lia.
      rewrite (Znth_cons 0 (k+1) a sub') in Hmatch by lia.
      replace (k + 1 - 1) with k in Hmatch by lia.
      apply Hmatch. rewrite Zlength_cons. lia.
Qed.

Lemma match_of_prefix_true : forall sub str,
  all_ascii sub -> all_ascii str ->
  String.prefix (f sub) (f str) = true ->
  Zlength sub <= Zlength str /\
  (forall k, 0 <= k < Zlength sub -> Znth k str 0 = Znth k sub 0).
Proof.
  induction sub as [|a sub' IH]; intros str Hasub Hastr Hpre.
  - split.
    + rewrite Zlength_nil. pose proof (Zlength_nonneg str). lia.
    + intros k Hk. rewrite Zlength_nil in Hk. lia.
  - destruct str as [|b str'].
    { rewrite f_cons in Hpre. rewrite f_nil in Hpre. simpl in Hpre. discriminate. }
    rewrite !f_cons in Hpre. simpl in Hpre.
    destruct (ascii_dec (ascii_of_z_7 a) (ascii_of_z_7 b)) as [Heq | Hne]; [| discriminate].
    assert (Hab : a = b).
    { apply ascii_z7_inj; auto.
      - specialize (Hasub 0). rewrite Znth0_cons in Hasub. apply Hasub.
        rewrite Zlength_cons. pose proof (Zlength_nonneg sub'). lia.
      - specialize (Hastr 0). rewrite Znth0_cons in Hastr. apply Hastr.
        rewrite Zlength_cons. pose proof (Zlength_nonneg str'). lia. }
    assert (Hasub' : all_ascii sub').
    { intros i Hi. specialize (Hasub (i + 1)).
      rewrite (Znth_cons 0 (i+1) a sub') in Hasub by lia.
      replace (i + 1 - 1) with i in Hasub by lia.
      apply Hasub. rewrite Zlength_cons. lia. }
    assert (Hastr' : all_ascii str').
    { intros i Hi. specialize (Hastr (i + 1)).
      rewrite (Znth_cons 0 (i+1) b str') in Hastr by lia.
      replace (i + 1 - 1) with i in Hastr by lia.
      apply Hastr. rewrite Zlength_cons. lia. }
    specialize (IH str' Hasub' Hastr' Hpre) as [Hlen' Hmatch'].
    split.
    + rewrite !Zlength_cons. lia.
    + intros k Hk.
      destruct (Z.eq_dec k 0) as [Hk0 | Hk0].
      * subst k. rewrite !Znth0_cons. congruence.
      * rewrite (Znth_cons 0 k b str') by lia.
        rewrite (Znth_cons 0 k a sub') by lia.
        apply Hmatch'. rewrite Zlength_cons in Hk. lia.
Qed.

Lemma substring_at_cons : forall c str' sub p,
  0 <= p ->
  (substring_at (c :: str') sub (p + 1) <-> substring_at str' sub p).
Proof.
  intros c str' sub p Hp.
  unfold substring_at, string_length.
  rewrite Zlength_cons.
  split.
  - intros [H1 [H2 H3]]. split; [lia | split; [lia |]].
    intros k Hk. specialize (H3 k Hk).
    rewrite (Znth_cons 0 ((p+1)+k) c str') in H3 by lia.
    replace ((p + 1) + k - 1) with (p + k) in H3 by lia.
    exact H3.
  - intros [H1 [H2 H3]]. split; [lia | split; [lia |]].
    intros k Hk. specialize (H3 k Hk).
    rewrite (Znth_cons 0 ((p+1)+k) c str') by lia.
    replace ((p + 1) + k - 1) with (p + k) by lia.
    exact H3.
Qed.

Lemma substring_at_0 : forall str sub,
  substring_at str sub 0 <->
  (Zlength sub <= Zlength str /\
   (forall k, 0 <= k < Zlength sub -> Znth k str 0 = Znth k sub 0)).
Proof.
  intros str sub. unfold substring_at, string_length.
  split.
  - intros [H1 [H2 H3]]. split.
    + lia.
    + intros k Hk. specialize (H3 k Hk).
      replace (0 + k) with k in H3 by lia. exact H3.
  - intros [H1 H2]. split; [| split].
    + pose proof (Zlength_nonneg str). lia.
    + lia.
    + intros k Hk. replace (0 + k) with k by lia. apply H2. exact Hk.
Qed.

Lemma contains_true_of_substring_at : forall str sub p,
  substring_at str sub p -> contains_substring (f str) (f sub) = true.
Proof.
  induction str as [|c str' IH]; intros sub p Hsat.
  - destruct sub as [|x sub'].
    + rewrite contains_nil. rewrite f_nil. reflexivity.
    + exfalso. unfold substring_at, string_length in Hsat.
      rewrite Zlength_nil in Hsat. rewrite Zlength_cons in Hsat.
      pose proof (Zlength_nonneg sub'). lia.
  - destruct (Z.eq_dec p 0) as [Hp0 | Hp0].
    + subst p. rewrite substring_at_0 in Hsat. destruct Hsat as [Hlen Hmatch].
      rewrite contains_f_cons.
      rewrite (prefix_true_of_match sub (c :: str') Hlen Hmatch).
      reflexivity.
    + assert (Hp : 0 <= p) by (unfold substring_at in Hsat; lia).
      assert (Hp1 : 0 <= p - 1) by lia.
      assert (Hsat' : substring_at str' sub (p - 1)).
      { rewrite <- (substring_at_cons c str' sub (p-1) Hp1).
        replace (p - 1 + 1) with p by lia. exact Hsat. }
      specialize (IH sub (p-1) Hsat').
      rewrite contains_f_cons. rewrite IH.
      destruct (String.prefix (f sub) (f (c :: str'))); reflexivity.
Qed.

Lemma contains_false_of_no_substring_at : forall str sub,
  all_ascii str -> all_ascii sub ->
  (forall p, 0 <= p <= Zlength str -> ~ substring_at str sub p) ->
  contains_substring (f str) (f sub) = false.
Proof.
  induction str as [|c str' IH]; intros sub Hastr Hasub Hno.
  - destruct sub as [|x sub'].
    + exfalso. apply (Hno 0).
      * rewrite Zlength_nil. lia.
      * rewrite substring_at_0. split.
        -- rewrite !Zlength_nil. lia.
        -- intros k Hk. rewrite Zlength_nil in Hk. lia.
    + rewrite contains_nil. rewrite f_cons. reflexivity.
  - assert (Hprefix_false : String.prefix (f sub) (f (c :: str')) = false).
    { destruct (String.prefix (f sub) (f (c :: str'))) eqn:Hpre; [| reflexivity].
      exfalso.
      pose proof (match_of_prefix_true sub (c :: str') Hasub Hastr Hpre) as [Hlen Hmatch].
      apply (Hno 0).
      - rewrite Zlength_cons. pose proof (Zlength_nonneg str'). lia.
      - rewrite substring_at_0. split; auto. }
    rewrite contains_f_cons. rewrite Hprefix_false.
    apply IH.
    + intros i Hi. specialize (Hastr (i + 1)).
      rewrite (Znth_cons 0 (i+1) c str') in Hastr by lia.
      replace (i + 1 - 1) with i in Hastr by lia.
      apply Hastr. rewrite Zlength_cons. lia.
    + exact Hasub.
    + intros p Hp Hsat.
      assert (Hp0 : 0 <= p) by lia.
      apply (Hno (p + 1)).
      * rewrite Zlength_cons. lia.
      * rewrite (substring_at_cons c str' sub p Hp0). exact Hsat.
Qed.

Lemma strstr_hit_contains : forall str sub ret s,
  strstr_result str sub ret s -> ret <> 0 ->
  contains_substring (f str) (f sub) = true.
Proof.
  intros str sub ret s Hres Hret.
  destruct Hres as [[i [Hsat _]] | [_ Hret0]].
  - apply (contains_true_of_substring_at str sub i Hsat).
  - congruence.
Qed.

Lemma strstr_miss_notcontains : forall str sub ret s,
  all_ascii str -> all_ascii sub ->
  strstr_result str sub ret s -> ret = 0 ->
  contains_substring (f str) (f sub) = false.
Proof.
  intros str sub ret s Hastr Hasub Hres Hret.
  destruct Hres as [[i [_ [_ [_ Hne]]]] | [Hno _]].
  - congruence.
  - apply contains_false_of_no_substring_at; auto.
Qed.

Lemma filter_rows_app : forall l1 l2 sub,
  filter_substring_rows_7 (l1 ++ l2) sub =
  filter_substring_rows_7 l1 sub ++ filter_substring_rows_7 l2 sub.
Proof.
  induction l1 as [|r l1' IH]; intros l2 sub.
  - reflexivity.
  - simpl. rewrite IH.
    destruct (contains_substring (row_string_z_7 r) (string_of_list_z_7 sub)); reflexivity.
Qed.

Lemma rows_to_strings_filter : forall rows sub,
  map row_string_z_7 (filter_substring_rows_7 rows sub) =
  filter_by_substring_impl (map row_string_z_7 rows) (f sub).
Proof.
  induction rows as [|r rows' IH]; intros sub.
  - reflexivity.
  - simpl.
    destruct (contains_substring (row_string_z_7 r) (string_of_list_z_7 sub)) eqn:Hc.
    + simpl. rewrite IH. reflexivity.
    + rewrite IH. reflexivity.
Qed.

Lemma firstn_S_snoc : forall {A} (l : list A) n (d:A),
  (n < length l)%nat ->
  firstn (S n) l = firstn n l ++ (nth n l d :: nil).
Proof.
  induction l as [|x l' IH]; intros n d Hn.
  - simpl in Hn. lia.
  - destruct n as [|n'].
    + reflexivity.
    + simpl in Hn.
      replace (firstn (S (S n')) (x :: l')) with (x :: firstn (S n') l') by reflexivity.
      replace (firstn (S n') (x :: l')) with (x :: firstn n' l') by reflexivity.
      replace (nth (S n') (x :: l') d) with (nth n' l' d) by reflexivity.
      rewrite (IH n' d) by lia. reflexivity.
Qed.

Lemma filter_prefix_step : forall rows sub i,
  0 <= i < Zlength rows ->
  filter_substring_prefix_7 rows sub (i + 1) =
  filter_substring_prefix_7 rows sub i ++
  (if contains_substring (row_string_z_7 (Znth i rows nil)) (f sub)
   then (Znth i rows nil) :: nil else nil).
Proof.
  intros rows sub i Hi.
  unfold filter_substring_prefix_7.
  assert (Hnat : Z.to_nat (i + 1) = S (Z.to_nat i)) by lia.
  rewrite Hnat.
  rewrite (firstn_S_snoc rows (Z.to_nat i) nil).
  2: { rewrite Zlength_correct in Hi. lia. }
  rewrite filter_rows_app.
  f_equal.
Qed.

(* ---------- memory conversion helpers ---------- *)
Lemma Zlength_c_string : forall s, Zlength (c_string s) = string_length s + 1.
Proof.
  intros. unfold c_string, string_length.
  rewrite Zlength_app. rewrite Zlength_cons. rewrite Zlength_nil. lia.
Qed.

Lemma charfull_to_store_string : forall p row payload,
  row = c_string payload ->
  CharArray.full p (Zlength row) row |-- store_string p payload.
Proof.
  intros p row payload Heq. subst row. unfold store_string.
  rewrite Zlength_c_string. entailer!.
Qed.

Lemma store_string_to_charfull : forall p row payload,
  row = c_string payload ->
  store_string p payload |-- CharArray.full p (Zlength row) row.
Proof.
  intros p row payload Heq. subst row. unfold store_string.
  rewrite Zlength_c_string. entailer!.
Qed.

(* ================================================================= *)
(* Manual verification obligations                                   *)
(* ================================================================= *)

Lemma proof_of_filter_by_substring_entail_wit_1 : filter_by_substring_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z) (@nil (list Z)).
  unfold store_string.
  sep_apply (PtrArray.undef_full_to_undef_seg retval_2 strings_size_pre).
  rewrite (PtrArray.seg_empty retval_2 0 0).
  entailer!.
  unfold filter_substring_state_7, filter_substring_prefix_7. simpl.
  split; [pose proof (Zlength_nonneg rows); lia | reflexivity].
Qed.

Lemma proof_of_filter_by_substring_entail_wit_2 : filter_by_substring_entail_wit_2.
Proof.
  pre_process.
  sep_apply_l_atomic (CharPtrArray2.full_split_to_missing_i strings_pre i strings_size_pre rows).
  - dump_pre_spatial; lia.
  - Intros row_ptr.
    Exists row_ptr output_ptrs_2 output_rows_i_2.
    unfold StorePtrAsElement.storeA.
    rewrite sizeof_ptr.
    change (CharPtrArray2.ElemArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil)) with
           (CharArray.full row_ptr (Zlength (Znth i rows nil)) (Znth i rows nil)).
    pose proof PreH7 as Hwf. unfold rows_well_formed_7 in Hwf.
    destruct Hwf as [Hrlen Hrow].
    destruct (Hrow i ltac:(lia)) as [Heq [Hvalid Hlt]].
    sep_apply (charfull_to_store_string row_ptr (Znth i rows nil) (row_payload_z_7 (Znth i rows nil)) Heq).
    entailer!.
Qed.

Lemma proof_of_filter_by_substring_entail_wit_3 : filter_by_substring_entail_wit_3.
Proof.
  pre_process.
  Exists output_ptrs_2 output_rows_i_2.
  pose proof PreH9 as Hwf. unfold rows_well_formed_7 in Hwf.
  destruct Hwf as [Hrlen Hrow].
  destruct (Hrow i ltac:(lia)) as [Heq [Hvalid Hlt]].
  sep_apply (store_string_to_charfull row_ptr (Znth i rows nil) (row_payload_z_7 (Znth i rows nil)) Heq).
  entailer!.
Qed.

Lemma proof_of_filter_by_substring_entail_wit_5_1 : filter_by_substring_entail_wit_5_1.
Proof.
  pre_process.
  pose proof PreH6 as Hwf. unfold rows_well_formed_7 in Hwf. destruct Hwf as [Hrlen Hrow].
  assert (Hi_len : 0 <= i < Zlength rows) by lia.
  pose proof (strstr_hit_contains (row_payload_z_7 (Znth i rows nil)) substring_l hit cur PreH14 PreH15) as Hcontains.
  destruct PreH11 as [Hklen Hpref].
  assert (Hpref_step : filter_substring_prefix_7 rows substring_l (i + 1) = output_rows_i_2 ++ (Znth i rows nil :: nil)).
  { rewrite (filter_prefix_step rows substring_l i Hi_len).
    unfold row_string_z_7. rewrite Hcontains. rewrite <- Hpref. reflexivity. }
  Exists (output_ptrs_2 ++ (cur :: nil)) (output_rows_i_2 ++ (Znth i rows nil :: nil)).
  pose proof (CharPtrArray2.missing_i_merge_to_full strings_pre i strings_size_pre cur rows (Znth i rows nil)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  rewrite sizeof_ptr.
  change (CharPtrArray2.ElemArray.full cur (Zlength (Znth i rows nil)) (Znth i rows nil)) with
         (CharArray.full cur (Zlength (Znth i rows nil)) (Znth i rows nil)) in Hmerge.
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  change (((data + output_size * 4)) # Ptr |-> cur) with (StorePtrAsElement.storeA data output_size cur).
  sep_apply (PtrArray.seg_single data output_size cur).
  sep_apply (PtrArray.seg_merge_to_seg data 0 output_size (output_size + 1) output_ptrs_2 (cur :: nil)); [| lia].
  entailer!.
  all: first
    [ unfold filter_substring_state_7; split; [lia | rewrite Hpref_step; reflexivity]
    | rewrite Zlength_app, Zlength_cons, Zlength_nil; lia ].
Qed.

Lemma proof_of_filter_by_substring_entail_wit_5_2 : filter_by_substring_entail_wit_5_2.
Proof.
  pre_process.
  pose proof PreH7 as Hwf. unfold rows_well_formed_7 in Hwf. destruct Hwf as [Hrlen Hrow].
  assert (Hi_len : 0 <= i < Zlength rows) by lia.
  destruct (Hrow i ltac:(lia)) as [Heq [Hvalid Hlt]].
  pose proof PreH8 as Hvs.
  destruct Hvalid as [Hap Hnp]. destruct Hvs as [Has Hns].
  pose proof (strstr_miss_notcontains (row_payload_z_7 (Znth i rows nil)) substring_l hit cur Hap Has PreH15 PreH1) as Hnc.
  destruct PreH12 as [Hklen Hpref].
  assert (Hpref_step : filter_substring_prefix_7 rows substring_l (i + 1) = output_rows_i_2).
  { rewrite (filter_prefix_step rows substring_l i Hi_len).
    unfold row_string_z_7. rewrite Hnc. cbv iota. rewrite app_nil_r. congruence. }
  Exists output_ptrs_2 output_rows_i_2.
  pose proof (CharPtrArray2.missing_i_merge_to_full strings_pre i strings_size_pre cur rows (Znth i rows nil)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  rewrite sizeof_ptr.
  change (CharPtrArray2.ElemArray.full cur (Zlength (Znth i rows nil)) (Znth i rows nil)) with
         (CharArray.full cur (Zlength (Znth i rows nil)) (Znth i rows nil)) in Hmerge.
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  entailer!.
  unfold filter_substring_state_7. split; [lia | rewrite Hpref_step; reflexivity].
Qed.

Lemma proof_of_filter_by_substring_return_wit_1 : filter_by_substring_return_wit_1.
Proof.
  pre_process.
  Exists data_2 output_ptrs_2 output_rows_i output_size_2.
  destruct PreH12 as [Hklen Hpref].
  pose proof PreH7 as Hwf. unfold rows_well_formed_7 in Hwf. destruct Hwf as [Hrlen _].
  assert (Hieq : i = Zlength rows) by lia.
  assert (Hspec : problem_7_spec_z rows substring_l output_rows_i).
  { unfold problem_7_spec_z, problem_7_spec, rows_to_strings_z_7.
    rewrite Hpref. unfold filter_substring_prefix_7. rewrite Hieq.
    rewrite firstn_all2 by (rewrite Zlength_correct, Nat2Z.id; lia).
    apply rows_to_strings_filter. }
  entailer!.
Qed.
