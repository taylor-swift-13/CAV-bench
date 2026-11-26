Require Import Coq.ZArith.ZArith.
Require Import Coq.NArith.NArith.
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
From SimpleC.EE.CAV.verify_20260711_21485315833_p095_check_dict_case Require Import p095_check_dict_case_goal.
From SimpleC.EE.CAV.verify_20260711_21485315833_p095_check_dict_case Require Import p095_check_dict_case_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p095_check_dict_case.
Local Open Scope sac.

(* ================================================================= *)
(*  Helper lemmas: ASCII/string/dictionary/scan-state number theory  *)
(*  (all discharged with genuine proofs, no admits)                  *)
(* ================================================================= *)
(* ===== ASCII bridges ===== *)
Lemma leb_char_N : forall a b, Ascii.leb a b = (N_of_ascii a <=? N_of_ascii b)%N.
Proof.
  intros. unfold Ascii.leb, Ascii.compare.
  destruct (N_of_ascii a ?= N_of_ascii b)%N eqn:E.
  - apply N.compare_eq in E. rewrite E. symmetry. apply N.leb_le. lia.
  - rewrite N.compare_lt_iff in E. symmetry. apply N.leb_le. lia.
  - rewrite N.compare_gt_iff in E. symmetry. apply N.leb_gt. lia.
Qed.
Lemma Nofascii_of_z : forall z, 0 <= z < 256 -> N_of_ascii (ascii_of_z z) = Z.to_N z.
Proof.
  intros z Hz. unfold ascii_of_z.
  assert (Hn: (Z.to_nat z < 256)%nat).
  { replace 256%nat with (Z.to_nat 256) by reflexivity. apply Z2Nat.inj_lt; lia. }
  pose proof (nat_ascii_embedding (Z.to_nat z) Hn) as H.
  unfold nat_of_ascii in H.
  apply (f_equal N.of_nat) in H. rewrite N2Nat.id in H. rewrite H. lia.
Qed.
Lemma char_leb_z : forall lo z, 0 <= lo < 256 -> 0 <= z < 256 ->
  (Ascii.leb (ascii_of_z lo) (ascii_of_z z) = true <-> lo <= z).
Proof.
  intros. rewrite leb_char_N. rewrite !Nofascii_of_z by lia. rewrite N.leb_le. lia.
Qed.
Lemma a_eq : ("a"%char) = ascii_of_z 97. Proof. reflexivity. Qed.
Lemma z_eq : ("z"%char) = ascii_of_z 122. Proof. reflexivity. Qed.
Lemma A_eq : ("A"%char) = ascii_of_z 65. Proof. reflexivity. Qed.
Lemma Z_eq : ("Z"%char) = ascii_of_z 90. Proof. reflexivity. Qed.
Lemma lower_pred_iff : forall z, 0 <= z <= 127 ->
  (((("a" <=? ascii_of_z z)%char && (ascii_of_z z <=? "z")%char)%bool = true) <-> lower_char_z z).
Proof.
  intros z Hz. unfold lower_char_z. rewrite a_eq, z_eq.
  rewrite andb_true_iff. rewrite !char_leb_z by lia. lia.
Qed.
Lemma upper_pred_iff : forall z, 0 <= z <= 127 ->
  (((("A" <=? ascii_of_z z)%char && (ascii_of_z z <=? "Z")%char)%bool = true) <-> upper_char_z z).
Proof.
  intros z Hz. unfold upper_char_z. rewrite A_eq, Z_eq.
  rewrite andb_true_iff. rewrite !char_leb_z by lia. lia.
Qed.
Lemma list_ascii_string_of_list_z : forall l,
  list_ascii_of_string (string_of_list_z l) = map ascii_of_z l.
Proof. induction l; simpl; auto. rewrite IHl. reflexivity. Qed.

(* ===== list helpers ===== *)
Lemma Forall_Znth_iff : forall (A:Type) (d:A) (P:A->Prop) (l:list A),
  Forall P l <-> (forall i, 0 <= i < Zlength l -> P (Positional.Znth i l d)).
Proof.
  intros A d P l. rewrite Forall_forall. split; intros H i Hi.
  - apply H. unfold Positional.Znth. apply nth_In.
    rewrite Zlength_correct in Hi. lia.
  - apply In_nth with (d:=d) in Hi. destruct Hi as [n [Hn Heq]].
    specialize (H (Z.of_nat n)).
    unfold Positional.Znth in H. rewrite Nat2Z.id in H.
    rewrite Heq in H. apply H. rewrite Zlength_correct. lia.
Qed.
Lemma In_Znth_iff : forall (A:Type) (d:A) (l:list A) (x:A),
  In x l <-> exists i, 0 <= i < Zlength l /\ Positional.Znth i l d = x.
Proof.
  intros A d l x. split.
  - intros Hin. apply In_nth with (d:=d) in Hin. destruct Hin as [n [Hn Heq]].
    exists (Z.of_nat n). split. rewrite Zlength_correct. lia.
    unfold Positional.Znth. rewrite Nat2Z.id. exact Heq.
  - intros [i [Hi Heq]]. rewrite <- Heq. unfold Positional.Znth. apply nth_In.
    rewrite Zlength_correct in Hi. lia.
Qed.
Lemma row_payload_sublist : forall row,
  row_payload_z row = Positional.sublist 0 (Zlength row - 1) row.
Proof.
  intros. unfold row_payload_z, Positional.sublist. simpl.
  replace (Zlength row - 1 - 0) with (Zlength row - 1) by lia. reflexivity.
Qed.
Lemma Forall_sublist0_Znth : forall (A:Type) (d:A) (P:A->Prop) (n:Z) (l:list A),
  0 <= n <= Zlength l ->
  (Forall P (Positional.sublist 0 n l) <-> forall i, 0 <= i < n -> P (Positional.Znth i l d)).
Proof.
  intros A d P n l Hn.
  rewrite (Forall_Znth_iff A d).
  rewrite Length.Zlength_sublist0 by lia.
  split; intros H i Hi.
  - specialize (H i Hi). rewrite Length.Znth_sublist_lt in H by lia.
    replace (0 + i) with i in H by lia. exact H.
  - rewrite Length.Znth_sublist_lt by lia. replace (0 + i) with i by lia. apply H; lia.
Qed.

(* ===== per-row bridges ===== *)
Lemma is_lower_string_iff : forall row,
  0 < Zlength row ->
  (forall i, 0 <= i < Zlength row - 1 -> 0 <= Positional.Znth i row 0 <= 127) ->
  (is_lowercase (string_of_list_z (row_payload_z row)) <-> row_all_lower_z row).
Proof.
  intros row Hlen Hbnd. unfold is_lowercase.
  rewrite list_ascii_string_of_list_z, Forall_map.
  rewrite row_payload_sublist.
  rewrite (Forall_sublist0_Znth Z 0) by lia.
  unfold row_all_lower_z, payload_index_z.
  split; intros H i Hi; specialize (H i Hi); specialize (Hbnd i Hi).
  - apply (lower_pred_iff _ Hbnd). exact H.
  - apply (lower_pred_iff _ Hbnd). exact H.
Qed.
Lemma is_upper_string_iff : forall row,
  0 < Zlength row ->
  (forall i, 0 <= i < Zlength row - 1 -> 0 <= Positional.Znth i row 0 <= 127) ->
  (is_uppercase (string_of_list_z (row_payload_z row)) <-> row_all_upper_z row).
Proof.
  intros row Hlen Hbnd. unfold is_uppercase.
  rewrite list_ascii_string_of_list_z, Forall_map.
  rewrite row_payload_sublist.
  rewrite (Forall_sublist0_Znth Z 0) by lia.
  unfold row_all_upper_z, payload_index_z.
  split; intros H i Hi; specialize (H i Hi); specialize (Hbnd i Hi).
  - apply (upper_pred_iff _ Hbnd). exact H.
  - apply (upper_pred_iff _ Hbnd). exact H.
Qed.

(* ===== dictionary bridges ===== *)
Lemma dict_lower_bridge : forall rows dict_size,
  rows_well_formed_z rows dict_size ->
  (dictionary_all_lower_z rows <-> rows_all_lower_z rows).
Proof.
  intros rows ds Hwf. pose proof Hwf as Hwf'. unfold rows_well_formed_z in Hwf'.
  destruct Hwf' as [Hlen Hrow].
  unfold dictionary_all_lower_z, rows_all_lower_z. split.
  - intros H k Hk.
    assert (0 <= k < ds) as Hkds by lia.
    pose proof (Hrow k Hkds) as Hrk. destruct Hrk as [Hlen1 [Hlast Hnz]].
    apply (is_lower_string_iff (Positional.Znth k rows nil)).
    + lia.
    + intros i Hi. specialize (Hnz i). unfold payload_index_z in Hnz.
      destruct (Hnz Hi) as [Hb _]. exact Hb.
    + apply (H (KeyString (string_of_list_z (row_payload_z (Positional.Znth k rows nil)))) EmptyString).
      unfold rows_to_dictionary_z. apply in_map_iff.
      exists (Positional.Znth k rows nil). split. reflexivity.
      rewrite (In_Znth_iff _ nil). exists k. split; [exact Hk | reflexivity].
  - intros H k v Hmem.
    unfold rows_to_dictionary_z in Hmem. apply in_map_iff in Hmem.
    destruct Hmem as [row [Heq Hin]]. inversion Heq. subst k. clear Heq.
    rewrite (In_Znth_iff _ nil) in Hin. destruct Hin as [kk [Hkk Hznth]]. subst row.
    assert (0 <= kk < ds) as Hkds by lia.
    pose proof (Hrow kk Hkds) as Hrk. destruct Hrk as [Hlen1 [Hlast Hnz]].
    apply (is_lower_string_iff (Positional.Znth kk rows nil)).
    + lia.
    + intros i Hi. specialize (Hnz i). unfold payload_index_z in Hnz.
      destruct (Hnz Hi) as [Hb _]. exact Hb.
    + apply H. lia.
Qed.
Lemma dict_upper_bridge : forall rows dict_size,
  rows_well_formed_z rows dict_size ->
  (dictionary_all_upper_z rows <-> rows_all_upper_z rows).
Proof.
  intros rows ds Hwf. pose proof Hwf as Hwf'. unfold rows_well_formed_z in Hwf'.
  destruct Hwf' as [Hlen Hrow].
  unfold dictionary_all_upper_z, rows_all_upper_z. split.
  - intros H k Hk.
    assert (0 <= k < ds) as Hkds by lia.
    pose proof (Hrow k Hkds) as Hrk. destruct Hrk as [Hlen1 [Hlast Hnz]].
    apply (is_upper_string_iff (Positional.Znth k rows nil)).
    + lia.
    + intros i Hi. specialize (Hnz i). unfold payload_index_z in Hnz.
      destruct (Hnz Hi) as [Hb _]. exact Hb.
    + apply (H (KeyString (string_of_list_z (row_payload_z (Positional.Znth k rows nil)))) EmptyString).
      unfold rows_to_dictionary_z. apply in_map_iff.
      exists (Positional.Znth k rows nil). split. reflexivity.
      rewrite (In_Znth_iff _ nil). exists k. split; [exact Hk | reflexivity].
  - intros H k v Hmem.
    unfold rows_to_dictionary_z in Hmem. apply in_map_iff in Hmem.
    destruct Hmem as [row [Heq Hin]]. inversion Heq. subst k. clear Heq.
    rewrite (In_Znth_iff _ nil) in Hin. destruct Hin as [kk [Hkk Hznth]]. subst row.
    assert (0 <= kk < ds) as Hkds by lia.
    pose proof (Hrow kk Hkds) as Hrk. destruct Hrk as [Hlen1 [Hlast Hnz]].
    apply (is_upper_string_iff (Positional.Znth kk rows nil)).
    + lia.
    + intros i Hi. specialize (Hnz i). unfold payload_index_z in Hnz.
      destruct (Hnz Hi) as [Hb _]. exact Hb.
    + apply H. lia.
Qed.

(* ===== spec bridge ===== *)
Lemma rows_dict_nonempty : forall rows, 0 < Zlength rows -> rows_to_dictionary_z rows <> nil.
Proof.
  intros rows Hlen. unfold rows_to_dictionary_z. destruct rows.
  - rewrite Zlength_nil in Hlen. lia.
  - simpl. discriminate.
Qed.
Lemma problem_95_spec_nonempty : forall rows ret,
  rows_to_dictionary_z rows <> nil ->
  (problem_95_spec_z rows ret <->
   ((dictionary_all_lower_z rows \/ dictionary_all_upper_z rows) <-> bool_of_z ret = true)).
Proof.
  intros rows ret Hne. unfold problem_95_spec_z, problem_95_spec,
    dictionary_all_lower_z, dictionary_all_upper_z.
  destruct (rows_to_dictionary_z rows) eqn:E.
  - contradiction.
  - tauto.
Qed.
Lemma spec_z_char : forall rows dict_size ret,
  rows_well_formed_z rows dict_size ->
  0 < Zlength rows ->
  (problem_95_spec_z rows ret <->
   ((rows_all_lower_z rows \/ rows_all_upper_z rows) <-> bool_of_z ret = true)).
Proof.
  intros rows ds ret Hwf Hlen.
  rewrite problem_95_spec_nonempty by (apply rows_dict_nonempty; lia).
  rewrite (dict_lower_bridge rows ds) by exact Hwf.
  rewrite (dict_upper_bridge rows ds) by exact Hwf.
  reflexivity.
Qed.

(* ===== scan conclusions ===== *)
Lemma uniform_from_scan_end : forall rows dict_size islower isupper,
  rows_well_formed_z rows dict_size ->
  scan_state_z rows dict_size 0 islower isupper ->
  rows_all_lower_z rows \/ rows_all_upper_z rows.
Proof.
  intros rows ds il iu Hwf Hscan.
  pose proof Hwf as Hwf'. unfold rows_well_formed_z in Hwf'. destruct Hwf' as [Hlen Hrow].
  unfold scan_state_z in Hscan.
  destruct Hscan as [Hletters [Hlo [Hup [Hlr [Hur Hsum]]]]].
  assert (Hcase: iu = 0 \/ il = 0) by lia.
  assert (Hscanned: forall k i, 0 <= k < Zlength rows -> 0 <= i < Zlength (Positional.Znth k rows nil) - 1 ->
            scanned_char_z rows ds 0 k i).
  { intros k i Hk Hi. unfold scanned_char_z, scanned_position_z. split; [lia|]. split; [left; lia | lia]. }
  destruct Hcase as [Hiu0 | Hil0].
  - (* iu=0 -> no scanned upper -> all lower *)
    left. unfold rows_all_lower_z, row_all_lower_z, payload_index_z. intros k Hk i Hi.
    pose proof (Hscanned k i Hk Hi) as Hsc.
    assert (Hlet: letter_char_z (Positional.Znth i (Positional.Znth k rows nil) 0)) by (apply Hletters; exact Hsc).
    assert (Hnup: ~ upper_char_z (Positional.Znth i (Positional.Znth k rows nil) 0)).
    { intro Hu. assert (iu = 1). { apply Hup. unfold scanned_has_upper_z. exists k, i. split; [exact Hsc | exact Hu]. } lia. }
    unfold letter_char_z in Hlet. destruct Hlet; [contradiction | exact H].
  - (* il=0 -> no scanned lower -> all upper *)
    right. unfold rows_all_upper_z, row_all_upper_z, payload_index_z. intros k Hk i Hi.
    pose proof (Hscanned k i Hk Hi) as Hsc.
    assert (Hlet: letter_char_z (Positional.Znth i (Positional.Znth k rows nil) 0)) by (apply Hletters; exact Hsc).
    assert (Hnlo: ~ lower_char_z (Positional.Znth i (Positional.Znth k rows nil) 0)).
    { intro Hl. assert (il = 1). { apply Hlo. unfold scanned_has_lower_z. exists k, i. split; [exact Hsc | exact Hl]. } lia. }
    unfold letter_char_z in Hlet. destruct Hlet; [exact H | contradiction].
Qed.

Lemma notuniform_from_invalid : forall rows dict_size k i,
  rows_well_formed_z rows dict_size ->
  invalid_char_seen_z rows k i ->
  ~ (rows_all_lower_z rows \/ rows_all_upper_z rows).
Proof.
  intros rows ds k i Hwf Hinv.
  unfold invalid_char_seen_z in Hinv. destruct Hinv as [Hk [Hpi Hnl]].
  intro Huni. destruct Huni as [Hall | Hall].
  - apply Hnl. unfold rows_all_lower_z, row_all_lower_z in Hall.
    right. apply Hall; [exact Hk | exact Hpi].
  - apply Hnl. unfold rows_all_upper_z, row_all_upper_z in Hall.
    left. apply Hall; [exact Hk | exact Hpi].
Qed.

(* ===== scanned has-both monotonicity/add ===== *)
Lemma scanned_char_mono : forall rows k i i' r j,
  scanned_char_z rows k i r j -> i <= i' -> scanned_char_z rows k i' r j.
Proof.
  intros rows k i i' r j Hsc Hle. unfold scanned_char_z, scanned_position_z in *.
  destruct Hsc as [Hr [Hpos Hj]]. split; [exact Hr|]. split; [| exact Hj].
  destruct Hpos as [Hp | Hp]; [left; lia | right; lia].
Qed.
Lemma scanned_has_lower_mono : forall rows k i i',
  scanned_has_lower_z rows k i -> i <= i' -> scanned_has_lower_z rows k i'.
Proof.
  intros rows k i i' [r [j [Hsc Hl]]] Hle. exists r, j. split; [eapply scanned_char_mono; eauto | exact Hl].
Qed.
Lemma scanned_has_upper_mono : forall rows k i i',
  scanned_has_upper_z rows k i -> i <= i' -> scanned_has_upper_z rows k i'.
Proof.
  intros rows k i i' [r [j [Hsc Hu]]] Hle. exists r, j. split; [eapply scanned_char_mono; eauto | exact Hu].
Qed.
Lemma scanned_has_lower_add : forall rows k i,
  0 <= k < Zlength rows -> 0 <= i < Zlength (Positional.Znth k rows nil) - 1 ->
  lower_char_z (Positional.Znth i (Positional.Znth k rows nil) 0) -> scanned_has_lower_z rows k (i+1).
Proof.
  intros rows k i Hk Hi Hl. exists k, i. split; [| exact Hl].
  unfold scanned_char_z, scanned_position_z. split; [lia|]. split; [right; lia | lia].
Qed.
Lemma scanned_has_upper_add : forall rows k i,
  0 <= k < Zlength rows -> 0 <= i < Zlength (Positional.Znth k rows nil) - 1 ->
  upper_char_z (Positional.Znth i (Positional.Znth k rows nil) 0) -> scanned_has_upper_z rows k (i+1).
Proof.
  intros rows k i Hk Hi Hu. exists k, i. split; [| exact Hu].
  unfold scanned_char_z, scanned_position_z. split; [lia|]. split; [right; lia | lia].
Qed.
Lemma notuniform_from_has_both : forall rows k i,
  scanned_has_lower_z rows k i -> scanned_has_upper_z rows k i ->
  ~ (rows_all_lower_z rows \/ rows_all_upper_z rows).
Proof.
  intros rows k i Hlo Hup.
  destruct Hlo as [rl [jl [Hscl Hlower]]]. destruct Hup as [ru [ju [Hscu Hupper]]].
  intro Huni. destruct Huni as [Hall | Hall].
  - unfold scanned_char_z, scanned_position_z in Hscu. destruct Hscu as [Hru [Hpos Hju]].
    unfold rows_all_lower_z, row_all_lower_z, payload_index_z in Hall.
    assert (Hlc: lower_char_z (Positional.Znth ju (Positional.Znth ru rows nil) 0)).
    { apply Hall; [exact Hru |]. split; [destruct Hpos; lia | exact Hju]. }
    unfold lower_char_z in Hlc. unfold upper_char_z in Hupper. lia.
  - unfold scanned_char_z, scanned_position_z in Hscl. destruct Hscl as [Hrl [Hpos Hjl]].
    unfold rows_all_upper_z, row_all_upper_z, payload_index_z in Hall.
    assert (Huc: upper_char_z (Positional.Znth jl (Positional.Znth rl rows nil) 0)).
    { apply Hall; [exact Hrl |]. split; [destruct Hpos; lia | exact Hjl]. }
    unfold lower_char_z in Hlower. unfold upper_char_z in Huc. lia.
Qed.

(* ===== transition & init ===== *)
Lemma scanned_char_transition : forall rows k r j,
  0 <= k < Zlength rows ->
  (scanned_char_z rows (k+1) 0 r j <->
   scanned_char_z rows k (Zlength (Positional.Znth k rows nil) - 1) r j).
Proof.
  intros rows k r j Hk. unfold scanned_char_z, scanned_position_z.
  split; intros [Hr [Hpos Hj]]; (split; [exact Hr|]); (split; [| exact Hj]).
  - destruct Hpos as [[H1 H2]|[H1 H2]]; [| lia].
    destruct (Z.eq_dec r k).
    + right. subst r. lia.
    + left. lia.
  - left. destruct Hpos as [[H1 H2]|[H1 H2]]; lia.
Qed.
Lemma scan_state_transition : forall rows k il iu,
  0 <= k < Zlength rows ->
  scan_state_z rows k (Zlength (Positional.Znth k rows nil) - 1) il iu ->
  scan_state_z rows (k+1) 0 il iu.
Proof.
  intros rows k il iu Hk H. unfold scan_state_z in *.
  destruct H as [Hletters [Hlo [Hup [Hlr [Hur Hsum]]]]].
  split; [| split; [| split; [| split; [| split]]]]; try lia.
  - unfold scanned_all_letters_z in *. intros r j Hsc.
    apply Hletters. apply (scanned_char_transition rows k r j Hk). exact Hsc.
  - split; intro H'.
    + apply Hlo in H'. destruct H' as [r [j [Hsc Hl]]]. exists r, j.
      split; [apply (scanned_char_transition rows k r j Hk); exact Hsc | exact Hl].
    + apply Hlo. destruct H' as [r [j [Hsc Hl]]]. exists r, j.
      split; [apply (scanned_char_transition rows k r j Hk); exact Hsc | exact Hl].
  - split; intro H'.
    + apply Hup in H'. destruct H' as [r [j [Hsc Hl]]]. exists r, j.
      split; [apply (scanned_char_transition rows k r j Hk); exact Hsc | exact Hl].
    + apply Hup. destruct H' as [r [j [Hsc Hl]]]. exists r, j.
      split; [apply (scanned_char_transition rows k r j Hk); exact Hsc | exact Hl].
Qed.
Lemma scan_state_init : forall rows, scan_state_z rows 0 0 0 0.
Proof.
  intros rows.
  assert (Hno: forall r j, ~ scanned_char_z rows 0 0 r j).
  { intros r j. unfold scanned_char_z, scanned_position_z. intros [_ [Hpos _]].
    destruct Hpos as [[H1 H2]|[H1 H2]]; lia. }
  unfold scan_state_z. split; [| split; [| split; [| split; [| split]]]]; try lia.
  - unfold scanned_all_letters_z. intros r j Hsc. exfalso. apply (Hno r j Hsc).
  - split; intro H. exfalso; lia. exfalso. destruct H as [r [j [Hsc _]]]. apply (Hno r j Hsc).
  - split; intro H. exfalso; lia. exfalso. destruct H as [r [j [Hsc _]]]. apply (Hno r j Hsc).
Qed.

(* ===== spec true/false ===== *)
Lemma spec_z_false : forall rows dict_size,
  rows_well_formed_z rows dict_size -> 0 < Zlength rows ->
  ~ (rows_all_lower_z rows \/ rows_all_upper_z rows) ->
  problem_95_spec_z rows 0.
Proof.
  intros rows ds Hwf Hlen Hnu.
  rewrite (spec_z_char rows ds 0 Hwf Hlen).
  split; intro H.
  - exfalso. apply Hnu. exact H.
  - unfold bool_of_z in H. simpl in H. discriminate H.
Qed.
Lemma spec_z_true : forall rows dict_size,
  rows_well_formed_z rows dict_size -> 0 < Zlength rows ->
  (rows_all_lower_z rows \/ rows_all_upper_z rows) ->
  problem_95_spec_z rows 1.
Proof.
  intros rows ds Hwf Hlen Hu.
  rewrite (spec_z_char rows ds 1 Hwf Hlen).
  split; intro H.
  - unfold bool_of_z. reflexivity.
  - exact Hu.
Qed.

(* ===== scan step ===== *)
Lemma scanned_char_split : forall rows k i r j,
  0 <= i -> scanned_char_z rows k (i+1) r j ->
  scanned_char_z rows k i r j \/ (r = k /\ j = i).
Proof.
  intros rows k i r j Hi Hsc. unfold scanned_char_z, scanned_position_z in *.
  destruct Hsc as [Hr [Hpos Hj]].
  destruct Hpos as [[H1 H2] | [H1 H2]].
  - left. split; [exact Hr|]. split; [left; lia | exact Hj].
  - destruct (Z.eq_dec j i).
    + right. split; [exact H1 | exact e].
    + left. split; [exact Hr|]. split; [right; lia | exact Hj].
Qed.
Lemma scan_state_step_lower : forall rows k i il,
  0 <= k < Zlength rows -> 0 <= i < Zlength (Positional.Znth k rows nil) - 1 ->
  lower_char_z (Positional.Znth i (Positional.Znth k rows nil) 0) ->
  scan_state_z rows k i il 0 ->
  scan_state_z rows k (i+1) 1 0.
Proof.
  intros rows k i il Hk Hi Hlow Hscan.
  unfold scan_state_z in Hscan. destruct Hscan as [Hlet [Hlo [Hup [Hbil [Hbiu Hsum]]]]].
  assert (Hnup: ~ scanned_has_upper_z rows k i). { intro Hc. apply Hup in Hc. lia. }
  unfold scan_state_z. split; [| split; [| split; [| split; [| split]]]]; try lia.
  - unfold scanned_all_letters_z in *. intros r j Hsc.
    apply (scanned_char_split rows k i r j ltac:(lia)) in Hsc.
    destruct Hsc as [Hold | [Hrk Hji]].
    + apply Hlet. exact Hold.
    + subst r j. unfold letter_char_z. right. exact Hlow.
  - split; intro H'.
    + apply (scanned_has_lower_add rows k i Hk Hi Hlow).
    + reflexivity.
  - split; intro H'.
    + lia.
    + exfalso. destruct H' as [r [j [Hsc Hu]]].
      apply (scanned_char_split rows k i r j ltac:(lia)) in Hsc.
      destruct Hsc as [Hold | [Hrk Hji]].
      * apply Hnup. exists r, j. split; [exact Hold | exact Hu].
      * subst r j. unfold upper_char_z in Hu. unfold lower_char_z in Hlow. lia.
Qed.
Lemma scan_state_step_upper : forall rows k i iu,
  0 <= k < Zlength rows -> 0 <= i < Zlength (Positional.Znth k rows nil) - 1 ->
  upper_char_z (Positional.Znth i (Positional.Znth k rows nil) 0) ->
  scan_state_z rows k i 0 iu ->
  scan_state_z rows k (i+1) 0 1.
Proof.
  intros rows k i iu Hk Hi Hup Hscan.
  unfold scan_state_z in Hscan. destruct Hscan as [Hlet [Hlo [Hupp [Hbil [Hbiu Hsum]]]]].
  assert (Hnlo: ~ scanned_has_lower_z rows k i). { intro Hc. apply Hlo in Hc. lia. }
  unfold scan_state_z. split; [| split; [| split; [| split; [| split]]]]; try lia.
  - unfold scanned_all_letters_z in *. intros r j Hsc.
    apply (scanned_char_split rows k i r j ltac:(lia)) in Hsc.
    destruct Hsc as [Hold | [Hrk Hji]].
    + apply Hlet. exact Hold.
    + subst r j. unfold letter_char_z. left. exact Hup.
  - split; intro H'.
    + lia.
    + exfalso. destruct H' as [r [j [Hsc Hl]]].
      apply (scanned_char_split rows k i r j ltac:(lia)) in Hsc.
      destruct Hsc as [Hold | [Hrk Hji]].
      * apply Hnlo. exists r, j. split; [exact Hold | exact Hl].
      * subst r j. unfold upper_char_z in Hup. unfold lower_char_z in Hl. lia.
  - split; intro H'.
    + apply (scanned_has_upper_add rows k i Hk Hi Hup).
    + reflexivity.
Qed.

Lemma nonzero_is_payload : forall rows dict_size k i,
  rows_well_formed_z rows dict_size -> 0 <= k < Zlength rows ->
  0 <= i < Zlength (Positional.Znth k rows nil) ->
  Positional.Znth i (Positional.Znth k rows nil) 0 <> 0 ->
  0 <= i < Zlength (Positional.Znth k rows nil) - 1.
Proof.
  intros rows ds k i Hwf Hk Hi Hnz.
  unfold rows_well_formed_z in Hwf. destruct Hwf as [Hlen Hrow].
  assert (Hkd: 0 <= k < ds) by lia.
  destruct (Hrow k Hkd) as [Hlen1 [Hlast _]].
  split; [lia|].
  destruct (Z.eq_dec i (Zlength (Positional.Znth k rows nil) - 1)) as [Heq|Hne].
  - exfalso. apply Hnz. rewrite Heq. exact Hlast.
  - lia.
Qed.

(* ================================================================= *)
(*  Manual verification-condition proofs                             *)
(* ================================================================= *)

Lemma proof_of_check_dict_case_safety_wit_39_split_goal_1 : check_dict_case_safety_wit_39_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_safety_wit_39_split_goal_2 : check_dict_case_safety_wit_39_split_goal_2.
Proof. Abort.

Lemma proof_of_check_dict_case_safety_wit_39 : check_dict_case_safety_wit_39.
Proof.
  pre_process_default.
  match goal with H : rows_well_formed_z _ _ |- _ =>
    pose proof H as Hwf; unfold rows_well_formed_z in Hwf; destruct Hwf as [Hlen Hrow] end.
  match goal with Hi : (_ < Zlength (Znth ?k ?rows nil)) |- _ =>
    destruct (Hrow k ltac:(lia)) as [Hlk _] end.
  entailer!; lia.
Qed.

Lemma proof_of_check_dict_case_safety_wit_40_split_goal_1 : check_dict_case_safety_wit_40_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_safety_wit_40_split_goal_2 : check_dict_case_safety_wit_40_split_goal_2.
Proof. Abort.

Lemma proof_of_check_dict_case_safety_wit_40 : check_dict_case_safety_wit_40.
Proof.
  pre_process_default.
  match goal with H : rows_well_formed_z _ _ |- _ =>
    pose proof H as Hwf; unfold rows_well_formed_z in Hwf; destruct Hwf as [Hlen Hrow] end.
  match goal with Hi : (_ < Zlength (Znth ?k ?rows nil)) |- _ =>
    destruct (Hrow k ltac:(lia)) as [Hlk _] end.
  entailer!; lia.
Qed.

Lemma proof_of_check_dict_case_entail_wit_1_split_goal_1 : check_dict_case_entail_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_1_split_goal_2 : check_dict_case_entail_wit_1_split_goal_2.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_1 : check_dict_case_entail_wit_1.
Proof.
  pre_process_default.
  match goal with H : rows_well_formed_z ?rows _ |- _ =>
    pose proof H as Hwf; unfold rows_well_formed_z in Hwf; destruct Hwf as [Hlen Hrow];
    assert (Hscan: scan_state_z rows 0 0 0 0) by apply scan_state_init end.
  entailer!; try lia; try assumption.
Qed.

Lemma proof_of_check_dict_case_entail_wit_2_split_goal_spatial : check_dict_case_entail_wit_2_split_goal_spatial.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_2 : check_dict_case_entail_wit_2.
Proof.
  left.
  pre_process_default.
  sep_apply_l_atomic (CharPtrArray2.full_split_to_missing_i keys_pre k dict_size_pre rows).
  - dump_pre_spatial; lia.
  - Intros row_ptr. Exists row_ptr. unfold StorePtrAsElement.storeA. rewrite sizeof_ptr.
    change (CharPtrArray2.ElemArray.full row_ptr (Zlength (Znth k rows nil)) (Znth k rows nil)) with
      (CharArray.full row_ptr (Zlength (Znth k rows nil)) (Znth k rows nil)).
    entailer!.
Qed.

Lemma proof_of_check_dict_case_entail_wit_4_split_goal_1 : check_dict_case_entail_wit_4_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_4 : check_dict_case_entail_wit_4.
Proof.
  pre_process_default.
  match goal with H : rows_well_formed_z _ _ |- _ =>
    pose proof H as Hwf; unfold rows_well_formed_z in Hwf; destruct Hwf as [Hlen Hrow] end.
  match goal with |- context [Znth ?k ?rows nil] =>
    destruct (Hrow k ltac:(lia)) as [Hlk _] end.
  entailer!.
Qed.

Lemma proof_of_check_dict_case_entail_wit_5_1_split_goal_1 : check_dict_case_entail_wit_5_1_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_5_1_split_goal_2 : check_dict_case_entail_wit_5_1_split_goal_2.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_5_1 : check_dict_case_entail_wit_5_1.
Proof.
  pre_process_default.
  match goal with Hwf : rows_well_formed_z ?rows ?ds |- _ =>
  match goal with Hs : scan_state_z ?rows2 ?k ?i ?il ?iu |- _ =>
    assert (Hkr: 0 <= k < Zlength rows) by
      (pose proof Hwf as Hl; unfold rows_well_formed_z in Hl; destruct Hl as [Hlen _]; lia);
    assert (Hipay: 0 <= i < Zlength (Znth k rows nil) - 1) by
      (apply (nonzero_is_payload rows ds k i Hwf Hkr); [lia | assumption]);
    assert (Hlow: lower_char_z (Znth i (Znth k rows nil) 0)) by (unfold lower_char_z; lia);
    assert (Hstep: scan_state_z rows k (i+1) 1 iu) by
      (assert (Hiu0: iu = 0) by lia; rewrite Hiu0;
       apply (scan_state_step_lower rows k i il Hkr Hipay Hlow);
       rewrite <- Hiu0; assumption)
  end end.
  entailer!; try lia.
Qed.

Lemma proof_of_check_dict_case_entail_wit_5_2_split_goal_1 : check_dict_case_entail_wit_5_2_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_5_2_split_goal_2 : check_dict_case_entail_wit_5_2_split_goal_2.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_5_2 : check_dict_case_entail_wit_5_2.
Proof.
  pre_process_default.
  match goal with Hwf : rows_well_formed_z ?rows ?ds |- _ =>
  match goal with Hs : scan_state_z ?rows2 ?k ?i ?il ?iu |- _ =>
    assert (Hkr: 0 <= k < Zlength rows) by
      (pose proof Hwf as Hl; unfold rows_well_formed_z in Hl; destruct Hl as [Hlen _]; lia);
    assert (Hipay: 0 <= i < Zlength (Znth k rows nil) - 1) by
      (apply (nonzero_is_payload rows ds k i Hwf Hkr); [lia | assumption]);
    assert (Hup: upper_char_z (Znth i (Znth k rows nil) 0)) by (unfold upper_char_z; lia);
    assert (Hstep: scan_state_z rows k (i+1) il 1) by
      (assert (Hil0: il = 0) by lia; rewrite Hil0;
       apply (scan_state_step_upper rows k i iu Hkr Hipay Hup);
       rewrite <- Hil0; assumption)
  end end.
  entailer!; try lia.
Qed.

Lemma proof_of_check_dict_case_entail_wit_6_split_goal_1 : check_dict_case_entail_wit_6_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_6_split_goal_spatial : check_dict_case_entail_wit_6_split_goal_spatial.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_6 : check_dict_case_entail_wit_6.
Proof.
  pre_process_default.
  match goal with Hwf : rows_well_formed_z ?rows ?ds |- _ =>
  match goal with Hs : scan_state_z ?rows2 ?k ?i ?il ?iu |- _ =>
    assert (Hkr: 0 <= k < Zlength rows) by
      (pose proof Hwf as Hl; unfold rows_well_formed_z in Hl; destruct Hl as [Hlen _]; lia);
    assert (Hilast: Zlength (Znth k rows nil) - 1 = i) by
      (pose proof Hwf as Hl; unfold rows_well_formed_z in Hl; destruct Hl as [Hlen Hrow];
       destruct (Hrow k ltac:(lia)) as [Hl1 [Hl0 Hnz]];
       destruct (Z.eq_dec i (Zlength (Znth k rows nil) - 1)) as [Heq|Hne]; [lia|];
       exfalso; assert (Hpi: payload_index_z (Znth k rows nil) i) by (unfold payload_index_z; lia);
       destruct (Hnz i Hpi) as [_ Hne0]; apply Hne0; assumption);
    assert (Hstep: scan_state_z rows (k+1) 0 il iu) by
      (apply (scan_state_transition rows k il iu Hkr); rewrite Hilast; assumption)
  end end.
  match goal with |- context [CharPtrArray2.missing_i ?keys ?ds ?k ?rp ?rows] =>
    pose proof (CharPtrArray2.missing_i_merge_to_full keys k ds rp rows (Znth k rows nil)) as Hmerge end.
  unfold StorePtrAsElement.storeA in Hmerge. rewrite sizeof_ptr.
  match goal with Hmerge : context [CharPtrArray2.ElemArray.full ?rp ?len ?row] |- _ =>
    change (CharPtrArray2.ElemArray.full rp len row) with (CharArray.full rp len row) in Hmerge end.
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  entailer!.
Qed.

Lemma proof_of_check_dict_case_return_wit_1 : check_dict_case_return_wit_1.
Proof.
  pre_process_default.
  match goal with Hwf : rows_well_formed_z ?rows ?ds |- _ =>
  match goal with Hs : scan_state_z ?rows2 ?k 0 ?il ?iu |- _ =>
    assert (Hkeq: k = ds) by
      (pose proof Hwf as Hl; unfold rows_well_formed_z in Hl; destruct Hl as [Hlen _]; lia);
    assert (Hspec: problem_95_spec_z rows 1) by
      (apply (spec_z_true rows ds Hwf);
       [ pose proof Hwf as Hl; unfold rows_well_formed_z in Hl; destruct Hl as [Hlen _]; lia
       | apply (uniform_from_scan_end rows ds il iu Hwf); rewrite <- Hkeq; assumption ])
  end end.
  Right.
  entailer!.
Qed.

Lemma proof_of_check_dict_case_return_wit_2 : check_dict_case_return_wit_2.
Proof.
  pre_process_default.
  match goal with Hwf : rows_well_formed_z ?rows ?ds |- _ =>
  match goal with Hs : scan_state_z ?rows2 ?k ?i ?il ?iu |- _ =>
    assert (Hkr: 0 <= k < Zlength rows) by
      (pose proof Hwf as Hl; unfold rows_well_formed_z in Hl; destruct Hl as [Hlen _]; lia);
    assert (Hipay: 0 <= i < Zlength (Znth k rows nil) - 1) by
      (apply (nonzero_is_payload rows ds k i Hwf Hkr); [lia | assumption]);
    assert (Hlow: lower_char_z (Znth i (Znth k rows nil) 0)) by (unfold lower_char_z; lia);
    assert (Hhaslo: scanned_has_lower_z rows k (i+1)) by
      (apply (scanned_has_lower_add rows k i Hkr Hipay Hlow));
    assert (Hhasup: scanned_has_upper_z rows k (i+1)) by
      (apply (scanned_has_upper_mono rows k i (i+1));
       [ unfold scan_state_z in Hs; destruct Hs as [_ [_ [Hu _]]]; apply (proj1 Hu); lia | lia ]);
    assert (Hspec: problem_95_spec_z rows 0) by
      (apply (spec_z_false rows ds Hwf);
       [ pose proof Hwf as Hl; unfold rows_well_formed_z in Hl; destruct Hl as [Hlen _]; lia
       | apply (notuniform_from_has_both rows k (i+1) Hhaslo Hhasup) ])
  end end.
  Left.
  match goal with |- context [CharPtrArray2.missing_i ?keys ?ds ?k ?rp ?rows] =>
    pose proof (CharPtrArray2.missing_i_merge_to_full keys k ds rp rows (Znth k rows nil)) as Hmerge end.
  unfold StorePtrAsElement.storeA in Hmerge. rewrite sizeof_ptr.
  match goal with Hmerge : context [CharPtrArray2.ElemArray.full ?rp ?len ?row] |- _ =>
    change (CharPtrArray2.ElemArray.full rp len row) with (CharArray.full rp len row) in Hmerge end.
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  entailer!.
Qed.

Lemma proof_of_check_dict_case_return_wit_3 : check_dict_case_return_wit_3.
Proof.
  pre_process_default.
  match goal with Hwf : rows_well_formed_z ?rows ?ds |- _ =>
  match goal with Hs : scan_state_z ?rows2 ?k ?i ?il ?iu |- _ =>
    assert (Hkr: 0 <= k < Zlength rows) by
      (pose proof Hwf as Hl; unfold rows_well_formed_z in Hl; destruct Hl as [Hlen _]; lia);
    assert (Hipay: 0 <= i < Zlength (Znth k rows nil) - 1) by
      (apply (nonzero_is_payload rows ds k i Hwf Hkr); [lia | assumption]);
    assert (Hup: upper_char_z (Znth i (Znth k rows nil) 0)) by (unfold upper_char_z; lia);
    assert (Hhasup: scanned_has_upper_z rows k (i+1)) by
      (apply (scanned_has_upper_add rows k i Hkr Hipay Hup));
    assert (Hhaslo: scanned_has_lower_z rows k (i+1)) by
      (apply (scanned_has_lower_mono rows k i (i+1));
       [ unfold scan_state_z in Hs; destruct Hs as [_ [Hlo _]]; apply (proj1 Hlo); lia | lia ]);
    assert (Hspec: problem_95_spec_z rows 0) by
      (apply (spec_z_false rows ds Hwf);
       [ pose proof Hwf as Hl; unfold rows_well_formed_z in Hl; destruct Hl as [Hlen _]; lia
       | apply (notuniform_from_has_both rows k (i+1) Hhaslo Hhasup) ])
  end end.
  Left.
  match goal with |- context [CharPtrArray2.missing_i ?keys ?ds ?k ?rp ?rows] =>
    pose proof (CharPtrArray2.missing_i_merge_to_full keys k ds rp rows (Znth k rows nil)) as Hmerge end.
  unfold StorePtrAsElement.storeA in Hmerge. rewrite sizeof_ptr.
  match goal with Hmerge : context [CharPtrArray2.ElemArray.full ?rp ?len ?row] |- _ =>
    change (CharPtrArray2.ElemArray.full rp len row) with (CharArray.full rp len row) in Hmerge end.
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  entailer!.
Qed.

Lemma proof_of_check_dict_case_return_wit_4 : check_dict_case_return_wit_4.
Proof.
  pre_process_default.
  match goal with Hwf : rows_well_formed_z ?rows ?ds |- _ =>
  match goal with Hs : scan_state_z ?rows2 ?k ?i ?il ?iu |- _ =>
    assert (Hkr: 0 <= k < Zlength rows) by
      (pose proof Hwf as Hl; unfold rows_well_formed_z in Hl; destruct Hl as [Hlen _]; lia);
    assert (Hipay: 0 <= i < Zlength (Znth k rows nil) - 1) by
      (apply (nonzero_is_payload rows ds k i Hwf Hkr); [lia | assumption]);
    assert (Hinv: invalid_char_seen_z rows k i) by
      (unfold invalid_char_seen_z; split; [lia | split;
       [ unfold payload_index_z; lia | unfold letter_char_z, upper_char_z, lower_char_z; lia ]]);
    assert (Hspec: problem_95_spec_z rows 0) by
      (apply (spec_z_false rows ds Hwf);
       [ pose proof Hwf as Hl; unfold rows_well_formed_z in Hl; destruct Hl as [Hlen _]; lia
       | apply (notuniform_from_invalid rows ds k i Hwf Hinv) ])
  end end.
  Left.
  match goal with |- context [CharPtrArray2.missing_i ?keys ?ds ?k ?rp ?rows] =>
    pose proof (CharPtrArray2.missing_i_merge_to_full keys k ds rp rows (Znth k rows nil)) as Hmerge end.
  unfold StorePtrAsElement.storeA in Hmerge. rewrite sizeof_ptr.
  match goal with Hmerge : context [CharPtrArray2.ElemArray.full ?rp ?len ?row] |- _ =>
    change (CharPtrArray2.ElemArray.full rp len row) with (CharArray.full rp len row) in Hmerge end.
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  entailer!.
Qed.

Lemma proof_of_check_dict_case_return_wit_5 : check_dict_case_return_wit_5.
Proof.
  pre_process_default.
  match goal with Hwf : rows_well_formed_z ?rows ?ds |- _ =>
  match goal with Hs : scan_state_z ?rows2 ?k ?i ?il ?iu |- _ =>
    assert (Hkr: 0 <= k < Zlength rows) by
      (pose proof Hwf as Hl; unfold rows_well_formed_z in Hl; destruct Hl as [Hlen _]; lia);
    assert (Hipay: 0 <= i < Zlength (Znth k rows nil) - 1) by
      (apply (nonzero_is_payload rows ds k i Hwf Hkr); [lia | assumption]);
    assert (Hinv: invalid_char_seen_z rows k i) by
      (unfold invalid_char_seen_z; split; [lia | split;
       [ unfold payload_index_z; lia | unfold letter_char_z, upper_char_z, lower_char_z; lia ]]);
    assert (Hspec: problem_95_spec_z rows 0) by
      (apply (spec_z_false rows ds Hwf);
       [ pose proof Hwf as Hl; unfold rows_well_formed_z in Hl; destruct Hl as [Hlen _]; lia
       | apply (notuniform_from_invalid rows ds k i Hwf Hinv) ])
  end end.
  Left.
  match goal with |- context [CharPtrArray2.missing_i ?keys ?ds ?k ?rp ?rows] =>
    pose proof (CharPtrArray2.missing_i_merge_to_full keys k ds rp rows (Znth k rows nil)) as Hmerge end.
  unfold StorePtrAsElement.storeA in Hmerge. rewrite sizeof_ptr.
  match goal with Hmerge : context [CharPtrArray2.ElemArray.full ?rp ?len ?row] |- _ =>
    change (CharPtrArray2.ElemArray.full rp len row) with (CharArray.full rp len row) in Hmerge end.
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  entailer!.
Qed.

Lemma proof_of_check_dict_case_return_wit_6 : check_dict_case_return_wit_6.
Proof.
  pre_process_default.
  match goal with Hwf : rows_well_formed_z ?rows ?ds |- _ =>
  match goal with Hs : scan_state_z ?rows2 ?k ?i ?il ?iu |- _ =>
    assert (Hkr: 0 <= k < Zlength rows) by
      (pose proof Hwf as Hl; unfold rows_well_formed_z in Hl; destruct Hl as [Hlen _]; lia);
    assert (Hipay: 0 <= i < Zlength (Znth k rows nil) - 1) by
      (apply (nonzero_is_payload rows ds k i Hwf Hkr); [lia | assumption]);
    assert (Hinv: invalid_char_seen_z rows k i) by
      (unfold invalid_char_seen_z; split; [lia | split;
       [ unfold payload_index_z; lia | unfold letter_char_z, upper_char_z, lower_char_z; lia ]]);
    assert (Hspec: problem_95_spec_z rows 0) by
      (apply (spec_z_false rows ds Hwf);
       [ pose proof Hwf as Hl; unfold rows_well_formed_z in Hl; destruct Hl as [Hlen _]; lia
       | apply (notuniform_from_invalid rows ds k i Hwf Hinv) ])
  end end.
  Left.
  match goal with |- context [CharPtrArray2.missing_i ?keys ?ds ?k ?rp ?rows] =>
    pose proof (CharPtrArray2.missing_i_merge_to_full keys k ds rp rows (Znth k rows nil)) as Hmerge end.
  unfold StorePtrAsElement.storeA in Hmerge. rewrite sizeof_ptr.
  match goal with Hmerge : context [CharPtrArray2.ElemArray.full ?rp ?len ?row] |- _ =>
    change (CharPtrArray2.ElemArray.full rp len row) with (CharArray.full rp len row) in Hmerge end.
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  entailer!.
Qed.

Lemma proof_of_check_dict_case_return_wit_7 : check_dict_case_return_wit_7.
Proof.
  pre_process_default.
  match goal with Hwf : rows_well_formed_z ?rows ?ds |- _ =>
    assert (Hnil: rows = nil) by
      (pose proof Hwf as Hl; unfold rows_well_formed_z in Hl; destruct Hl as [Hlen _];
       apply Zlength_nil_inv; lia);
    assert (Hspec: problem_95_spec_z rows 0) by
      (subst rows; unfold problem_95_spec_z, rows_to_dictionary_z, problem_95_spec; simpl; reflexivity)
  end.
  Left.
  entailer!.
Qed.
