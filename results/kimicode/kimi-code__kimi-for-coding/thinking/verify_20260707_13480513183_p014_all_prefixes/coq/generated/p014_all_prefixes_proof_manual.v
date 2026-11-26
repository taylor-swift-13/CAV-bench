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
From SimpleC.EE.CAV.verify_20260707_13480513183_p014_all_prefixes Require Import p014_all_prefixes_goal.
From SimpleC.EE.CAV.verify_20260707_13480513183_p014_all_prefixes Require Import p014_all_prefixes_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import ListNotations.
Import naive_C_Rules.
Require Import SimpleC.StdLib.string_lib.
Require Import p014_all_prefixes.
Local Open Scope sac.

(* ---------- basic facts about c_string and string_of_list_z_14 ---------- *)

Lemma c_string_Zlength_14 :
  forall s, Zlength (c_string s) = Zlength s + 1.
Proof.
  intros. unfold c_string. rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
Qed.

Lemma c_string_sublist_prefix_14 :
  forall s i,
    0 <= i <= Zlength s ->
    sublist 0 i (c_string s) = sublist 0 i s.
Proof.
  intros s i Hi.
  unfold sublist.
  rewrite firstn_app.
  replace (Z.to_nat i - length s)%nat with (Z.to_nat i - length s)%nat by reflexivity.
  assert (Z.to_nat i <= length s)%nat.
  { rewrite <- Zlength_correct. apply Z2Nat.inj_le; lia. }
  rewrite Nat.min_l by lia.
  rewrite firstn_O. rewrite app_nil_r. reflexivity.
Qed.

Lemma string_of_list_z_14_length_14 :
  forall l, String.length (string_of_list_z_14 l) = Z.to_nat (Zlength l).
Proof.
  induction l as [|c l IH]; simpl.
  - reflexivity.
  - rewrite IH. rewrite Zlength_cons.
    rewrite Z2Nat.inj_add by (apply Zlength_nonneg).
    simpl. lia.
Qed.

(* ---------- all_ascii facts ---------- *)

Lemma all_ascii_sublist_14 :
  forall s lo hi,
    all_ascii s ->
    0 <= lo <= hi ->
    hi <= Zlength s ->
    all_ascii (sublist lo hi s).
Proof.
  unfold all_ascii. intros s lo hi Ha Hr Hlen i Hi.
  rewrite Zlength_sublist in Hi by lia.
  rewrite Znth_sublist by lia.
  apply Ha. lia.
Qed.

Lemma all_ascii_c_string_prefix_14 :
  forall s i,
    0 <= i <= Zlength s ->
    all_ascii s ->
    all_ascii (sublist 0 i (c_string s)).
Proof.
  intros s i Hi Ha.
  rewrite c_string_sublist_prefix_14 by lia.
  apply all_ascii_sublist_14; auto. lia.
Qed.

(* ---------- prefix_rows_14 facts ---------- *)

Lemma prefix_payloads_nat_14_length_nat :
  forall s n, length (prefix_payloads_nat_14 s n) = n.
Proof.
  induction n; simpl; auto.
  intros. rewrite app_length. simpl. lia.
Qed.

Lemma prefix_payloads_nat_14_length_14 :
  forall s n,
    0 <= n ->
    Zlength (prefix_payloads_nat_14 s (Z.to_nat n)) = n.
Proof.
  intros. rewrite Zlength_correct. rewrite prefix_payloads_nat_14_length_nat.
  apply Z2Nat.id. lia.
Qed.

Lemma prefix_rows_14_length_14 :
  forall s n,
    0 <= n ->
    Zlength (prefix_rows_14 s n) = n.
Proof.
  intros. unfold prefix_rows_14. rewrite Zlength_map. apply prefix_payloads_nat_14_length_14. lia.
Qed.

Lemma Znth_prefix_payloads_nat_14 :
  forall s n i,
    0 <= n ->
    0 <= i < n ->
    Znth i (prefix_payloads_nat_14 s (Z.to_nat n)) nil = firstn (Z.to_nat (i + 1)) s.
Proof.
  intros s n. pattern (Z.to_nat n).
  apply natlike_ind with (x := n); try lia.
  - intros. lia.
  - intros m Hm IH Hi1 Hi2.
    simpl. destruct (Z.eq_dec i m).
      + subst i. rewrite Znth_app2.
        * rewrite prefix_payloads_nat_14_length_nat. simpl.
          replace (Z.to_nat (m + 1) - m)%nat with 0%nat by lia.
          reflexivity.
        * rewrite prefix_payloads_nat_14_length_nat.
          replace (Z.to_nat (m + 1))%nat with (S (Z.to_nat m)) by (symmetry; apply Z2Nat.inj_add; lia).
          simpl. lia.
      + rewrite Znth_app1.
        * apply IH; lia.
        * rewrite prefix_payloads_nat_14_length_nat.
          replace (Z.to_nat (m + 1))%nat with (S (Z.to_nat m)) by (symmetry; apply Z2Nat.inj_add; lia).
          simpl. lia.
Qed.

Lemma Znth_prefix_rows_14 :
  forall s n i,
    0 <= n ->
    0 <= i < n ->
    Znth i (prefix_rows_14 s n) nil = prefix_row_14 s i.
Proof.
  intros. unfold prefix_rows_14.
  rewrite Znth_map by (rewrite prefix_payloads_nat_14_length_14; lia).
  rewrite Znth_prefix_payloads_nat_14 by lia.
  unfold prefix_row_14, prefix_row_payload_14.
  f_equal.
  apply c_string_sublist_prefix_14. lia.
Qed.

Lemma prefix_rows_14_S_14 :
  forall s i,
    0 <= i < string_length s ->
    prefix_rows_14 s (i + 1) = prefix_rows_14 s i ++ [prefix_row_14 s i].
Proof.
  intros s i Hi.
  unfold prefix_rows_14, prefix_row_14, prefix_row_payload_14.
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by (symmetry; apply Z2Nat.inj_add; lia).
  simpl. rewrite map_app. simpl.
  f_equal. f_equal.
  apply c_string_sublist_prefix_14. lia.
Qed.

Lemma prefix_rows_state_14_S_14 :
  forall s i rows,
    0 <= i < string_length s ->
    prefix_rows_state_14 s i rows ->
    prefix_rows_state_14 s (i + 1) (rows ++ [prefix_row_14 s i]).
Proof.
  intros s i rows Hi Hstate.
  unfold prefix_rows_state_14 in *.
  destruct Hstate as [Hir Hrows].
  split.
  - lia.
  - rewrite prefix_rows_14_S_14 by lia.
    rewrite Hrows. reflexivity.
Qed.

(* ---------- prefix_rows_heap_14 facts ---------- *)

Lemma prefix_rows_heap_14_app_snoc_14 :
  forall ps rs p r,
    prefix_rows_heap_14 ps rs ** CharArray.full p (Zlength r) r |--
    prefix_rows_heap_14 (ps ++ [p]) (rs ++ [r]).
Proof.
  induction ps as [|p1 ps IH]; destruct rs as [|r1 rs]; simpl; intros p r.
  - cancel (CharArray.full p (Zlength r) r). cancel emp.
  - cancel (CharArray.full p (Zlength r) r). cancel emp.
  - cancel (CharArray.full p (Zlength r) r). cancel emp.
  - sep_apply (IH p r).
    cancel (CharArray.full p1 (Zlength r1) r1).
Qed.

(* ---------- connection to String.prefix ---------- *)

Lemma string_of_list_z_14_prefix_aux_14 :
  forall prefix l,
    Zlength prefix <= Zlength l ->
    sublist 0 (Zlength prefix) l = prefix ->
    String.prefix (string_of_list_z_14 prefix) (string_of_list_z_14 l) = true.
Proof.
  induction prefix as [|c prefix IH]; intros l Hlen Hsub.
  - simpl. reflexivity.
  - destruct l as [|h l'].
    + simpl in Hlen. lia.
    + simpl in Hsub. simpl.
      rewrite Zlength_cons in Hsub.
      unfold sublist in Hsub.
      rewrite Nat.add_1_r in Hsub.
      simpl in Hsub.
      inversion Hsub. subst.
      apply IH.
      * simpl in Hlen. rewrite Zlength_cons, Zlength_cons in Hlen. lia.
      * rewrite Zlength_cons.
        unfold sublist.
        rewrite Nat.add_1_r.
        reflexivity.
Qed.

Lemma row_string_z_14_prefix_row_14 :
  forall s i,
    0 <= i < string_length s ->
    row_string_z_14 (prefix_row_14 s i) = string_of_list_z_14 (sublist 0 (i + 1) s).
Proof.
  intros. unfold row_string_z_14, row_payload_z_14, prefix_row_14, prefix_row_payload_14.
  rewrite Zlength_sublist by lia.
  replace (i + 1 - 1) with i by lia.
  rewrite firstn_sublist by (try lia; rewrite c_string_Zlength_14; lia).
  replace (0 + 0) with 0 by lia.
  replace (i + 1 - 1) with i by lia.
  reflexivity.
Qed.

Lemma problem_14_spec_z_from_prefix_rows_state_14 :
  forall s rows,
    prefix_rows_state_14 s (string_length s) rows ->
    problem_14_spec_z s rows.
Proof.
  intros s rows Hstate.
  unfold problem_14_spec_z, problem_14_spec, rows_to_strings_z_14, prefix_rows_state_14 in *.
  destruct Hstate as [Hir Hrows].
  destruct (Z.eq_dec (string_length s) 0).
  - left. split.
    + auto.
    + rewrite Hrows. unfold prefix_rows_14.
      replace (Z.to_nat 0) with 0%nat by auto. simpl. reflexivity.
  - right.
    rewrite Hrows.
    repeat split.
    + rewrite map_length. rewrite prefix_payloads_nat_14_length_nat.
      rewrite Z2Nat.id; lia.
    + intros i Hi.
      rewrite map_length in Hi. rewrite prefix_payloads_nat_14_length_nat in Hi.
      rewrite Znth_map by (rewrite prefix_payloads_nat_14_length_14; try lia; rewrite Z2Nat.id; lia).
      rewrite Znth_prefix_payloads_nat_14 by (try lia; rewrite Z2Nat.id; lia).
      rewrite row_string_z_14_prefix_row_14 by lia.
      split.
      * rewrite string_of_list_z_14_length_14.
        rewrite Zlength_sublist by lia. reflexivity.
      * apply string_of_list_z_14_prefix_aux_14.
        -- rewrite string_of_list_z_14_length_14. rewrite Zlength_sublist by lia. lia.
        -- rewrite Zlength_sublist by lia.
           rewrite firstn_sublist by (try lia; rewrite c_string_Zlength_14; lia).
           replace (0 + 0) with 0 by lia.
           replace (i + 1 - 1) with i by lia.
           reflexivity.
Qed.

(* ---------- manual VC proofs ---------- *)

Lemma proof_of_all_prefixes_entail_wit_1 : all_prefixes_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z) (@nil (list Z)).
  split_pure_spatial.
  - simpl. sep_apply_l_atomic (PtrArray.undef_full_to_undef_seg retval_3 retval).
    + dump_pre_spatial. lia.
    + cancel (PtrArray.undef_seg retval_3 0 retval).
      rewrite (PtrArray.seg_empty retval_3 0 0).
      cancel (CharArray.full str_pre (string_length str_l + 1) (c_string str_l)).
      cancel emp.
  - split_pures; dump_pre_spatial; tauto.
Qed.

Lemma proof_of_all_prefixes_entail_wit_2 : all_prefixes_entail_wit_2.
Proof.
  pre_process.
  Exists (sublist (i + 1) (string_length str_l + 1) (c_string str_l))
         (sublist 0 (i + 1) (c_string str_l))
         output_ptrs_2 output_rows_2.
  split_pure_spatial.
  - sep_apply_l_atomic (CharArray.full_split_to_full str_pre (i + 1) (string_length str_l + 1) (c_string str_l)).
    + dump_pre_spatial. lia.
    + sep_apply_l_atomic (CharArray.undef_full_to_undef_seg retval (i + 2)).
      * dump_pre_spatial. lia.
      * sep_apply_l_atomic (CharArray.undef_seg_split_to_undef_seg retval 0 (i + 1) (i + 2)).
        -- dump_pre_spatial. lia.
        -- sep_apply_l_atomic (CharArray.undef_seg_to_undef_full retval 0 (i + 1)).
           ++ dump_pre_spatial. lia.
           ++ cancel (CharArray.full str_pre (i + 1) (sublist 0 (i + 1) (c_string str_l))).
              cancel (CharArray.full (str_pre + (i + 1) * sizeof(CHAR)) (string_length str_l - i) (sublist (i + 1) (string_length str_l + 1) (c_string str_l))).
              cancel (CharArray.undef_full retval (i + 1)).
              cancel (CharArray.undef_seg retval (i + 1) (i + 2)).
              cancel (PtrArray.seg data 0 i output_ptrs_2).
              cancel (PtrArray.undef_seg data i n).
              cancel ((&((out) # "<anonymous struct>" ->ₛ "data") # Ptr |-> data)).
              cancel ((&((out) # "<anonymous struct>" ->ₛ "size") # Int |-> n)).
              cancel (prefix_rows_heap_14 output_ptrs_2 output_rows_2).
              cancel emp.
  - split_pures; dump_pre_spatial; try tauto; try lia.
    + apply all_ascii_c_string_prefix_14; lia.
    + rewrite Zlength_sublist; try lia; rewrite c_string_Zlength_14; lia.
    + rewrite Zlength_sublist; try lia; rewrite c_string_Zlength_14; lia.
Qed.

Lemma proof_of_all_prefixes_entail_wit_3 : all_prefixes_entail_wit_3.
Proof.
  pre_process.
  Exists suffix_bytes_2 row_bytes_2 output_ptrs_2 output_rows_2.
  split_pure_spatial.
  - rewrite (CharArray.undef_seg_empty cur (i + 2) (i + 2)) by lia.
    cancel (CharArray.full cur (i + 2) (c_string row_bytes_2)).
    cancel (CharArray.full str_pre (i + 1) row_bytes_2).
    cancel (CharArray.full (str_pre + (i + 1) * sizeof(CHAR)) (n - i) suffix_bytes_2).
    cancel (PtrArray.seg data 0 i output_ptrs_2).
    cancel (PtrArray.undef_seg data i n).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data") # Ptr |-> data)).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size") # Int |-> n)).
    cancel (prefix_rows_heap_14 output_ptrs_2 output_rows_2).
    cancel emp.
  - split_pures; dump_pre_spatial; try tauto; try lia.
Qed.

Lemma proof_of_all_prefixes_entail_wit_4 : all_prefixes_entail_wit_4.
Proof.
  pre_process.
  Exists (app output_ptrs_2 (cons cur (@nil Z)))
         (app output_rows_2 (cons (c_string row_bytes) (@nil (list Z)))).
  split_pure_spatial.
  - sep_apply_l_atomic (CharArray.full_merge_to_full str_pre (i + 1) (string_length str_l + 1) row_bytes suffix_bytes).
    + dump_pre_spatial. lia.
    + assert (Hrow : c_string row_bytes = prefix_row_14 str_l i).
      { unfold prefix_row_14, prefix_row_payload_14.
        rewrite c_string_sublist_prefix_14 by lia.
        subst row_bytes. reflexivity. }
      rewrite Hrow.
      sep_apply (prefix_rows_heap_14_app_snoc_14 output_ptrs_2 output_rows_2 cur (prefix_row_14 str_l i)).
      cancel (CharArray.full str_pre (string_length str_l + 1) (c_string str_l)).
      cancel (PtrArray.seg data 0 (i + 1) (app output_ptrs_2 (cons cur (@nil Z)))).
      cancel (PtrArray.undef_seg data (i + 1) n).
      cancel ((&((out) # "<anonymous struct>" ->ₛ "data") # Ptr |-> data)).
      cancel ((&((out) # "<anonymous struct>" ->ₛ "size") # Int |-> n)).
      cancel (prefix_rows_heap_14 (app output_ptrs_2 (cons cur (@nil Z))) (app output_rows_2 (cons (prefix_row_14 str_l i) (@nil (list Z))))).
      cancel emp.
  - split_pures; dump_pre_spatial; try tauto; try lia.
    + rewrite app_length. simpl. lia.
    + rewrite app_length. simpl. lia.
    + apply prefix_rows_state_14_S_14; auto. lia.
Qed.

Lemma proof_of_all_prefixes_return_wit_1 : all_prefixes_return_wit_1.
Proof.
  pre_process.
  Exists output_ptrs_2 output_rows_2 data_2.
  split_pure_spatial.
  - rewrite (PtrArray.undef_seg_empty data_2 n n) by lia.
    cancel (PtrArray.seg data_2 0 n output_ptrs_2).
    cancel (store_string str_pre str_l).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "data") # Ptr |-> data_2)).
    cancel ((&((out) # "<anonymous struct>" ->ₛ "size") # Int |-> n)).
    cancel (prefix_rows_heap_14 output_ptrs_2 output_rows_2).
    cancel emp.
  - split_pures; dump_pre_spatial; try tauto; try lia.
    + apply problem_14_spec_z_from_prefix_rows_state_14.
      unfold prefix_rows_state_14. split; try lia. auto.
Qed.

Lemma proof_of_all_prefixes_partial_solve_wit_3_pure_split_goal_1 : all_prefixes_partial_solve_wit_3_pure_split_goal_1.
Proof.
  pre_process.
  dump_pre_spatial. lia.
Qed.

Lemma proof_of_all_prefixes_partial_solve_wit_3_pure : all_prefixes_partial_solve_wit_3_pure.
Proof. Admitted.
