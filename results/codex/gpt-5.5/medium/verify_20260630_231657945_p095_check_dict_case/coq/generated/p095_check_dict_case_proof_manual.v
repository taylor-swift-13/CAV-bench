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
From SimpleC.EE.CAV.verify_20260630_231657945_p095_check_dict_case Require Import p095_check_dict_case_goal.
From SimpleC.EE.CAV.verify_20260630_231657945_p095_check_dict_case Require Import p095_check_dict_case_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p095_check_dict_case.
Local Open Scope sac.

Lemma ascii_lower_true_range : forall c,
  0 <= c <= 127 ->
  ((("a" <=? ascii_of_z c)%char && (ascii_of_z c <=? "z")%char)%bool) = true ->
  lower_char_z c.
Proof.
  intros c Hc H.
  apply andb_true_iff in H as [Ha Hz].
  unfold lower_char_z, ascii_of_z, leb, compare in Ha, Hz.
  unfold ascii_of_nat in Ha, Hz.
  rewrite N_ascii_embedding in Ha by lia.
  rewrite N_ascii_embedding in Hz by lia.
  rewrite Z_nat_N in Ha, Hz.
  change (N_of_ascii "a") with (Z.to_N 97) in Ha.
  change (N_of_ascii "z") with (Z.to_N 122) in Hz.
  rewrite (Z2N.inj_compare 97 c) in Ha by lia.
  rewrite (Z2N.inj_compare c 122) in Hz by lia.
  split.
  - destruct (Z_lt_ge_dec c 97) as [Hlt | Hge]; [| lia].
    assert ((97 ?= c)%Z = Gt) as Hcmp by (apply Z.compare_gt_iff; lia).
    rewrite Hcmp in Ha. discriminate.
  - destruct (Z_lt_ge_dec 122 c) as [Hgt | Hle]; [| lia].
    assert ((c ?= 122)%Z = Gt) as Hcmp by (apply Z.compare_gt_iff; lia).
    rewrite Hcmp in Hz. discriminate.
Qed.

Lemma ascii_upper_true_range : forall c,
  0 <= c <= 127 ->
  ((("A" <=? ascii_of_z c)%char && (ascii_of_z c <=? "Z")%char)%bool) = true ->
  upper_char_z c.
Proof.
  intros c Hc H.
  apply andb_true_iff in H as [Ha Hz].
  unfold upper_char_z, ascii_of_z, leb, compare in Ha, Hz.
  unfold ascii_of_nat in Ha, Hz.
  rewrite N_ascii_embedding in Ha by lia.
  rewrite N_ascii_embedding in Hz by lia.
  rewrite Z_nat_N in Ha, Hz.
  change (N_of_ascii "A") with (Z.to_N 65) in Ha.
  change (N_of_ascii "Z") with (Z.to_N 90) in Hz.
  rewrite (Z2N.inj_compare 65 c) in Ha by lia.
  rewrite (Z2N.inj_compare c 90) in Hz by lia.
  split.
  - destruct (Z_lt_ge_dec c 65) as [Hlt | Hge]; [| lia].
    assert ((65 ?= c)%Z = Gt) as Hcmp by (apply Z.compare_gt_iff; lia).
    rewrite Hcmp in Ha. discriminate.
  - destruct (Z_lt_ge_dec 90 c) as [Hgt | Hle]; [| lia].
    assert ((c ?= 90)%Z = Gt) as Hcmp by (apply Z.compare_gt_iff; lia).
    rewrite Hcmp in Hz. discriminate.
Qed.

Lemma ascii_lower_range_true : forall c,
  lower_char_z c ->
  ((("a" <=? ascii_of_z c)%char && (ascii_of_z c <=? "z")%char)%bool) = true.
Proof.
  intros c Hc.
  unfold lower_char_z in Hc.
  apply andb_true_iff; split.
  - unfold ascii_of_z, leb, compare, ascii_of_nat.
    rewrite N_ascii_embedding by lia.
    rewrite Z_nat_N.
    change (N_of_ascii "a") with (Z.to_N 97).
    rewrite (Z2N.inj_compare 97 c) by lia.
    destruct (97 ?= c)%Z eqn:Hcmp; try reflexivity.
    apply Z.compare_gt_iff in Hcmp; lia.
  - unfold ascii_of_z, leb, compare, ascii_of_nat.
    rewrite N_ascii_embedding by lia.
    rewrite Z_nat_N.
    change (N_of_ascii "z") with (Z.to_N 122).
    rewrite (Z2N.inj_compare c 122) by lia.
    destruct (c ?= 122)%Z eqn:Hcmp; try reflexivity.
    apply Z.compare_gt_iff in Hcmp; lia.
Qed.

Lemma ascii_upper_range_true : forall c,
  upper_char_z c ->
  ((("A" <=? ascii_of_z c)%char && (ascii_of_z c <=? "Z")%char)%bool) = true.
Proof.
  intros c Hc.
  unfold upper_char_z in Hc.
  apply andb_true_iff; split.
  - unfold ascii_of_z, leb, compare, ascii_of_nat.
    rewrite N_ascii_embedding by lia.
    rewrite Z_nat_N.
    change (N_of_ascii "A") with (Z.to_N 65).
    rewrite (Z2N.inj_compare 65 c) by lia.
    destruct (65 ?= c)%Z eqn:Hcmp; try reflexivity.
    apply Z.compare_gt_iff in Hcmp; lia.
  - unfold ascii_of_z, leb, compare, ascii_of_nat.
    rewrite N_ascii_embedding by lia.
    rewrite Z_nat_N.
    change (N_of_ascii "Z") with (Z.to_N 90).
    rewrite (Z2N.inj_compare c 90) by lia.
    destruct (c ?= 90)%Z eqn:Hcmp; try reflexivity.
    apply Z.compare_gt_iff in Hcmp; lia.
Qed.

Lemma list_ascii_string_of_list_z : forall l,
  list_ascii_of_string (string_of_list_z l) = map ascii_of_z l.
Proof.
  induction l; simpl; auto.
  rewrite IHl; auto.
Qed.

Lemma Znth_In_Zlength_local {A : Type} :
  forall (l : list A) (default : A) i,
  0 <= i < Zlength l ->
  In (Znth i l default) l.
Proof.
  intros l default i Hi.
  unfold Znth.
  apply nth_In.
  replace (length l) with (Z.to_nat (Zlength l)).
  - apply Z2Nat.inj_lt; lia.
  - rewrite Zlength_correct, Nat2Z.id; reflexivity.
Qed.

Lemma In_Znth_exists_local {A : Type} :
  forall (l : list A) (x default : A),
  In x l ->
  exists i, 0 <= i < Zlength l /\ Znth i l default = x.
Proof.
  intros l x default Hin.
  apply In_nth with (d := default) in Hin as (n & Hn & Hnth).
  exists (Z.of_nat n).
  split.
  - rewrite Zlength_correct; lia.
  - unfold Znth. rewrite Nat2Z.id. exact Hnth.
Qed.

Lemma Zlength_row_payload_pos : forall row,
  0 < Zlength row ->
  Zlength (row_payload_z row) = Zlength row - 1.
Proof.
  intros row Hpos.
  unfold row_payload_z.
  rewrite Zlength_correct.
  rewrite length_firstn.
  rewrite Zlength_correct in Hpos.
  rewrite Nat.min_l.
  - rewrite Zlength_correct.
    rewrite Z2Nat.id by lia.
    lia.
  - replace (length row) with (Z.to_nat (Zlength row)).
    + apply Z2Nat.inj_le.
      * rewrite Zlength_correct; lia.
      * rewrite Zlength_correct; lia.
      * lia.
    + rewrite Zlength_correct, Nat2Z.id; reflexivity.
Qed.

Lemma Znth_row_payload : forall row i d,
  payload_index_z row i ->
  Znth i (row_payload_z row) d = Znth i row d.
Proof.
  intros row i d Hi.
  unfold row_payload_z, payload_index_z, Znth in *.
  rewrite nth_firstn.
  - reflexivity.
  - apply Z2Nat.inj_lt; lia.
Qed.

Lemma payload_ascii_In : forall row i,
  payload_index_z row i ->
  In (ascii_of_z (Znth i row 0))
    (list_ascii_of_string (string_of_list_z (row_payload_z row))).
Proof.
  intros row i Hi.
  rewrite list_ascii_string_of_list_z.
  rewrite <- (Znth_row_payload row i 0 Hi).
  apply in_map.
  apply Znth_In_Zlength_local.
  unfold payload_index_z in Hi.
  rewrite Zlength_row_payload_pos; lia.
Qed.

Lemma row_not_lower_from_bad : forall row i,
  payload_index_z row i ->
  0 <= Znth i row 0 <= 127 ->
  ~ lower_char_z (Znth i row 0) ->
  ~ is_lowercase (string_of_list_z (row_payload_z row)).
Proof.
  intros row i Hi Hbound Hnot Hlower.
  unfold is_lowercase in Hlower.
  rewrite Forall_forall in Hlower.
  specialize (Hlower _ (payload_ascii_In row i Hi)).
  apply Hnot.
  eapply ascii_lower_true_range; eauto.
Qed.

Lemma row_not_upper_from_bad : forall row i,
  payload_index_z row i ->
  0 <= Znth i row 0 <= 127 ->
  ~ upper_char_z (Znth i row 0) ->
  ~ is_uppercase (string_of_list_z (row_payload_z row)).
Proof.
  intros row i Hi Hbound Hnot Hupper.
  unfold is_uppercase in Hupper.
  rewrite Forall_forall in Hupper.
  specialize (Hupper _ (payload_ascii_In row i Hi)).
  apply Hnot.
  eapply ascii_upper_true_range; eauto.
Qed.

Lemma row_not_lower_from_upper : forall row i,
  payload_index_z row i ->
  0 <= Znth i row 0 <= 127 ->
  upper_char_z (Znth i row 0) ->
  ~ is_lowercase (string_of_list_z (row_payload_z row)).
Proof.
  intros row i Hi Hbound Hupper.
  eapply row_not_lower_from_bad; eauto.
  unfold upper_char_z, lower_char_z in *; lia.
Qed.

Lemma row_not_upper_from_lower : forall row i,
  payload_index_z row i ->
  0 <= Znth i row 0 <= 127 ->
  lower_char_z (Znth i row 0) ->
  ~ is_uppercase (string_of_list_z (row_payload_z row)).
Proof.
  intros row i Hi Hbound Hlower.
  eapply row_not_upper_from_bad; eauto.
  unfold upper_char_z, lower_char_z in *; lia.
Qed.

Lemma row_lower_is_lowercase : forall row,
  0 < Zlength row ->
  row_all_lower_z row ->
  is_lowercase (string_of_list_z (row_payload_z row)).
Proof.
  intros row Hpos Hrow.
  unfold is_lowercase.
  rewrite list_ascii_string_of_list_z.
  apply Forall_forall.
  intros c Hc.
  apply in_map_iff in Hc as (z & <- & Hz).
  destruct (In_Znth_exists_local _ z 0 Hz) as (i & Hi & Hzi).
  assert (payload_index_z row i) as Hpayload.
  { unfold payload_index_z. rewrite <- (Zlength_row_payload_pos row Hpos). lia. }
  rewrite <- Hzi.
  rewrite Znth_row_payload by exact Hpayload.
  apply ascii_lower_range_true.
  apply Hrow; exact Hpayload.
Qed.

Lemma row_upper_is_uppercase : forall row,
  0 < Zlength row ->
  row_all_upper_z row ->
  is_uppercase (string_of_list_z (row_payload_z row)).
Proof.
  intros row Hpos Hrow.
  unfold is_uppercase.
  rewrite list_ascii_string_of_list_z.
  apply Forall_forall.
  intros c Hc.
  apply in_map_iff in Hc as (z & <- & Hz).
  destruct (In_Znth_exists_local _ z 0 Hz) as (i & Hi & Hzi).
  assert (payload_index_z row i) as Hpayload.
  { unfold payload_index_z. rewrite <- (Zlength_row_payload_pos row Hpos). lia. }
  rewrite <- Hzi.
  rewrite Znth_row_payload by exact Hpayload.
  apply ascii_upper_range_true.
  apply Hrow; exact Hpayload.
Qed.

Lemma invalid_char_seen_spec0 : forall rows dict_size k i,
  rows_well_formed_z rows dict_size ->
  invalid_char_seen_z rows k i ->
  problem_95_spec_z rows 0.
Proof.
  intros rows dict_size k i Hwf Hbad.
  destruct Hbad as (Hkrows & Hi & Hnot).
  unfold problem_95_spec_z, rows_to_dictionary_z, bool_of_z.
  destruct rows as [| row0 rows'].
  - rewrite Zlength_nil in Hkrows. lia.
  - simpl.
    split; intro H; [| discriminate].
    destruct H as [Hlower | Hupper].
    + assert (Hdict: In
        (KeyString (string_of_list_z (row_payload_z (Znth k (row0 :: rows') nil))),
          EmptyString)
        (map
          (fun row : list Z =>
            (KeyString (string_of_list_z (row_payload_z row)), EmptyString))
          (row0 :: rows'))).
      { apply (in_map
          (fun row : list Z =>
            (KeyString (string_of_list_z (row_payload_z row)), EmptyString))).
        apply Znth_In_Zlength_local. exact Hkrows. }
      specialize (Hlower _ _ Hdict).
      simpl in Hlower.
      destruct Hwf as [Hlen Hwf].
      specialize (Hwf k ltac:(lia)) as (_ & _ & Hbytes).
      specialize (Hbytes i Hi) as [Hbound _].
      exfalso.
      eapply row_not_lower_from_bad; eauto.
      intro Hlo. apply Hnot. right; exact Hlo.
    + assert (Hdict: In
        (KeyString (string_of_list_z (row_payload_z (Znth k (row0 :: rows') nil))),
          EmptyString)
        (map
          (fun row : list Z =>
            (KeyString (string_of_list_z (row_payload_z row)), EmptyString))
          (row0 :: rows'))).
      { apply (in_map
          (fun row : list Z =>
            (KeyString (string_of_list_z (row_payload_z row)), EmptyString))).
        apply Znth_In_Zlength_local. exact Hkrows. }
      specialize (Hupper _ _ Hdict).
      simpl in Hupper.
      destruct Hwf as [Hlen Hwf].
      specialize (Hwf k ltac:(lia)) as (_ & _ & Hbytes).
      specialize (Hbytes i Hi) as [Hbound _].
      exfalso.
      eapply row_not_upper_from_bad; eauto.
      intro Hup. apply Hnot. left; exact Hup.
Qed.

Lemma mixed_case_seen_spec0 : forall rows dict_size k i,
  rows_well_formed_z rows dict_size ->
  mixed_case_seen_z rows k i ->
  problem_95_spec_z rows 0.
Proof.
  intros rows dict_size k i Hwf Hmix.
  destruct Hmix as [(rl & jl & Hscanl & Hlowerc) (ru & ju & Hscanu & Hupperc)].
  unfold problem_95_spec_z, rows_to_dictionary_z, bool_of_z.
  destruct rows as [| row0 rows'].
  - destruct Hscanl as [Hr _]. rewrite Zlength_nil in Hr. lia.
  - simpl.
    split; intro H; [| discriminate].
    destruct H as [Hlower | Hupper].
    + destruct Hscanu as [Hru [Hposu Hju]].
      assert (Hdict: In
        (KeyString (string_of_list_z (row_payload_z (Znth ru (row0 :: rows') nil))),
          EmptyString)
        (map
          (fun row : list Z =>
            (KeyString (string_of_list_z (row_payload_z row)), EmptyString))
          (row0 :: rows'))).
      { apply (in_map
          (fun row : list Z =>
            (KeyString (string_of_list_z (row_payload_z row)), EmptyString))).
        apply Znth_In_Zlength_local. exact Hru. }
      specialize (Hlower _ _ Hdict).
      simpl in Hlower.
      destruct Hwf as [Hlen Hwf].
      specialize (Hwf ru ltac:(lia)) as (_ & _ & Hbytes).
      assert (payload_index_z (Znth ru (row0 :: rows') nil) ju) as Hju_payload
        by (destruct Hposu as [[_ Hju0] | [_ [Hju0 _]]];
            unfold payload_index_z; lia).
      specialize (Hbytes ju Hju_payload) as [Hbound _].
      exfalso.
      eapply row_not_lower_from_upper; eauto.
    + destruct Hscanl as [Hrl [Hposl Hjl]].
      assert (Hdict: In
        (KeyString (string_of_list_z (row_payload_z (Znth rl (row0 :: rows') nil))),
          EmptyString)
        (map
          (fun row : list Z =>
            (KeyString (string_of_list_z (row_payload_z row)), EmptyString))
          (row0 :: rows'))).
      { apply (in_map
          (fun row : list Z =>
            (KeyString (string_of_list_z (row_payload_z row)), EmptyString))).
        apply Znth_In_Zlength_local. exact Hrl. }
      specialize (Hupper _ _ Hdict).
      simpl in Hupper.
      destruct Hwf as [Hlen Hwf].
      specialize (Hwf rl ltac:(lia)) as (_ & _ & Hbytes).
      assert (payload_index_z (Znth rl (row0 :: rows') nil) jl) as Hjl_payload
        by (destruct Hposl as [[_ Hjl0] | [_ [Hjl0 _]]];
            unfold payload_index_z; lia).
      specialize (Hbytes jl Hjl_payload) as [Hbound _].
      exfalso.
      eapply row_not_upper_from_lower; eauto.
Qed.

Lemma rows_uniform_spec1 : forall rows dict_size,
  0 < dict_size ->
  rows_well_formed_z rows dict_size ->
  rows_have_uniform_case_z rows ->
  problem_95_spec_z rows 1.
Proof.
  intros rows dict_size Hdict_pos Hwf Huniform.
  unfold problem_95_spec_z, rows_to_dictionary_z, bool_of_z.
  destruct rows as [| row0 rows'].
  - destruct Hwf as [Hlen _]. rewrite Zlength_nil in Hlen. lia.
  - simpl.
    split.
    + intro Himpl. reflexivity.
    + intro Htrue.
      destruct Huniform as [Hlower_rows | Hupper_rows].
      * left.
        intros key v Hin.
        destruct Hin as [Heq | Hin].
        { inversion Heq; subst key v; clear Heq.
          apply row_lower_is_lowercase.
          - destruct Hwf as [Hlen Hwf].
            specialize (Hwf 0 ltac:(rewrite <- Hlen; rewrite Zlength_cons;
              pose proof (Zlength_nonneg rows'); lia))
              as (Hpos & _).
            rewrite Znth0_cons in Hpos. lia.
          - specialize (Hlower_rows 0 ltac:(rewrite Zlength_cons;
              pose proof (Zlength_nonneg rows'); lia)).
            rewrite Znth0_cons in Hlower_rows. exact Hlower_rows. }
        { apply in_map_iff in Hin as (row & Hrow_eq & Hrow_in).
          inversion Hrow_eq; subst key v; clear Hrow_eq.
          assert (Hrow_full: In row (row0 :: rows')) by (right; exact Hrow_in).
          destruct (In_Znth_exists_local _ row nil Hrow_full)
            as (r & Hr & Hzrow).
          rewrite <- Hzrow.
          apply row_lower_is_lowercase.
          - destruct Hwf as [Hlen Hwf].
            specialize (Hwf r ltac:(lia)) as (Hpos & _).
            lia.
          - apply Hlower_rows. exact Hr. }
      * right.
        intros key v Hin.
        destruct Hin as [Heq | Hin].
        { inversion Heq; subst key v; clear Heq.
          apply row_upper_is_uppercase.
          - destruct Hwf as [Hlen Hwf].
            specialize (Hwf 0 ltac:(rewrite <- Hlen; rewrite Zlength_cons;
              pose proof (Zlength_nonneg rows'); lia))
              as (Hpos & _).
            rewrite Znth0_cons in Hpos. lia.
          - specialize (Hupper_rows 0 ltac:(rewrite Zlength_cons;
              pose proof (Zlength_nonneg rows'); lia)).
            rewrite Znth0_cons in Hupper_rows. exact Hupper_rows. }
        { apply in_map_iff in Hin as (row & Hrow_eq & Hrow_in).
          inversion Hrow_eq; subst key v; clear Hrow_eq.
          assert (Hrow_full: In row (row0 :: rows')) by (right; exact Hrow_in).
          destruct (In_Znth_exists_local _ row nil Hrow_full)
            as (r & Hr & Hzrow).
          rewrite <- Hzrow.
          apply row_upper_is_uppercase.
          - destruct Hwf as [Hlen Hwf].
            specialize (Hwf r ltac:(lia)) as (Hpos & _).
            lia.
          - apply Hupper_rows. exact Hr. }
Qed.

Lemma invalid_char_seen_from_nonzero_nonletter : forall rows dict_size k i,
  rows_well_formed_z rows dict_size ->
  0 <= k ->
  k < dict_size ->
  0 <= i ->
  i < Zlength (Znth k rows nil) ->
  Znth i (Znth k rows nil) 0 <> 0 ->
  ~ letter_char_z (Znth i (Znth k rows nil) 0) ->
  invalid_char_seen_z rows k i.
Proof.
  intros rows dict_size k i Hwf Hk0 Hk Hi0 Hi Hnz Hnot.
  destruct Hwf as [Hlen Hwf].
  unfold invalid_char_seen_z, payload_index_z.
  repeat split; try lia.
  - specialize (Hwf k ltac:(lia)) as (_ & Hlast & _).
    assert (i <> Zlength (Znth k rows nil) - 1) by congruence.
    lia.
  - exact Hnot.
Qed.

Lemma payload_index_from_nonzero : forall rows dict_size k i,
  rows_well_formed_z rows dict_size ->
  0 <= k ->
  k < dict_size ->
  0 <= i ->
  i < Zlength (Znth k rows nil) ->
  Znth i (Znth k rows nil) 0 <> 0 ->
  payload_index_z (Znth k rows nil) i.
Proof.
  intros rows dict_size k i Hwf Hk0 Hk Hi0 Hi Hnz.
  destruct Hwf as [_ Hwf].
  specialize (Hwf k ltac:(lia)) as (_ & Hlast & _).
  unfold payload_index_z.
  assert (i <> Zlength (Znth k rows nil) - 1) by congruence.
  lia.
Qed.

Lemma zero_index_is_row_last : forall rows dict_size k i,
  rows_well_formed_z rows dict_size ->
  0 <= k ->
  k < dict_size ->
  0 <= i ->
  i < Zlength (Znth k rows nil) ->
  Znth i (Znth k rows nil) 0 = 0 ->
  i = Zlength (Znth k rows nil) - 1.
Proof.
  intros rows dict_size k i Hwf Hk0 Hk Hi0 Hi Hzero.
  destruct Hwf as [_ Hwf].
  specialize (Hwf k ltac:(lia)) as (_ & Hlast & Hbytes).
  destruct (Z.eq_dec i (Zlength (Znth k rows nil) - 1)) as [Heq | Hneq];
    [exact Heq |].
  exfalso.
  assert (payload_index_z (Znth k rows nil) i) as Hpayload
    by (unfold payload_index_z; lia).
  specialize (Hbytes i Hpayload) as [_ Hnonzero].
  congruence.
Qed.

Lemma rows_uniform_from_final_scan : forall rows dict_size k islower isupper,
  rows_well_formed_z rows dict_size ->
  k >= dict_size ->
  scan_state_z rows k 0 islower isupper ->
  rows_have_uniform_case_z rows.
Proof.
  intros rows dict_size k islower isupper Hwf Hkdone Hscan.
  destruct Hwf as [Hlen _].
  unfold rows_have_uniform_case_z, rows_all_lower_z, rows_all_upper_z,
    row_all_lower_z, row_all_upper_z, payload_index_z,
    lower_char_z, upper_char_z.
  unfold scan_state_z, scanned_all_letters_z, scanned_has_lower_z,
    scanned_has_upper_z, scanned_char_z, scanned_position_z,
    letter_char_z in Hscan.
  destruct Hscan as [Hall [Hlower [Hupper [Hislower [Hisupper Hsum]]]]].
  assert (islower = 0 \/ isupper = 0) as Hcase by lia.
  destruct Hcase as [Hisl0 | Hisu0].
  - right. intros r Hr j Hj.
    assert (65 <= Znth j (Znth r rows nil) 0 <= 90 \/
            97 <= Znth j (Znth r rows nil) 0 <= 122) as Hletter.
    { apply Hall. split; [lia | split; [left; lia | lia]]. }
    destruct Hletter as [Hup | Hlow]; [exact Hup |].
    exfalso.
    assert (Hseen:
      exists r0 j0 : Z,
        (0 <= r0 < Zlength rows /\
         (0 <= r0 < k /\ 0 <= j0 \/ r0 = k /\ 0 <= j0 < 0) /\
         j0 < Zlength (Znth r0 rows nil) - 1) /\
        97 <= Znth j0 (Znth r0 rows nil) 0 <= 122).
    { exists r; exists j. split; [| exact Hlow].
      split; [lia | split; [left; lia | lia]]. }
    apply (proj2 Hlower) in Hseen. lia.
  - left. intros r Hr j Hj.
    assert (65 <= Znth j (Znth r rows nil) 0 <= 90 \/
            97 <= Znth j (Znth r rows nil) 0 <= 122) as Hletter.
    { apply Hall. split; [lia | split; [left; lia | lia]]. }
    destruct Hletter as [Hup | Hlow]; [| exact Hlow].
    exfalso.
    assert (Hseen:
      exists r0 j0 : Z,
        (0 <= r0 < Zlength rows /\
         (0 <= r0 < k /\ 0 <= j0 \/ r0 = k /\ 0 <= j0 < 0) /\
         j0 < Zlength (Znth r0 rows nil) - 1) /\
        65 <= Znth j0 (Znth r0 rows nil) 0 <= 90).
    { exists r; exists j. split; [| exact Hup].
      split; [lia | split; [left; lia | lia]]. }
    apply (proj2 Hupper) in Hseen. lia.
Qed.

Lemma scanned_char_step_i : forall rows k i r j,
  scanned_char_z rows k i r j ->
  scanned_char_z rows k (i + 1) r j.
Proof.
  intros rows k i r j Hscan.
  unfold scanned_char_z, scanned_position_z in *.
  destruct Hscan as [Hr [Hpos Hj]].
  split; [exact Hr |].
  split.
  - destruct Hpos as [[Hrlt Hj0] | [Hr_eq [Hj0 Hjlt]]].
    + left; lia.
    + right; lia.
  - exact Hj.
Qed.

Lemma mixed_case_after_upper_with_lower : forall rows k i islower isupper,
  scan_state_z rows k i islower isupper ->
  islower = 1 ->
  0 <= k < Zlength rows ->
  payload_index_z (Znth k rows nil) i ->
  upper_char_z (Znth i (Znth k rows nil) 0) ->
  mixed_case_seen_z rows k (i + 1).
Proof.
  intros rows k i islower isupper Hscan Hislower Hk Hpayload Hupper.
  destruct Hscan as [_ [Hlower [_ _]]].
  unfold mixed_case_seen_z.
  split.
  - destruct (proj1 Hlower Hislower) as (r & j & Hscan_l & Hlowerc).
    exists r; exists j. split; [apply scanned_char_step_i; exact Hscan_l | exact Hlowerc].
  - exists k; exists i.
    split; [| exact Hupper].
    unfold scanned_char_z, scanned_position_z, payload_index_z in *.
    split; [lia |].
    split; [right; lia | lia].
Qed.

Lemma mixed_case_after_lower_with_upper : forall rows k i islower isupper,
  scan_state_z rows k i islower isupper ->
  isupper = 1 ->
  0 <= k < Zlength rows ->
  payload_index_z (Znth k rows nil) i ->
  lower_char_z (Znth i (Znth k rows nil) 0) ->
  mixed_case_seen_z rows k (i + 1).
Proof.
  intros rows k i islower isupper Hscan Hisupper Hk Hpayload Hlowerc.
  destruct Hscan as [_ [_ [Hupper _]]].
  unfold mixed_case_seen_z.
  split.
  - exists k; exists i.
    split; [| exact Hlowerc].
    unfold scanned_char_z, scanned_position_z, payload_index_z in *.
    split; [lia |].
    split; [right; lia | lia].
  - destruct (proj1 Hupper Hisupper) as (r & j & Hscan_u & Hupperc).
    exists r; exists j. split; [apply scanned_char_step_i; exact Hscan_u | exact Hupperc].
Qed.

Lemma proof_of_check_dict_case_safety_wit_31_split_goal_1 : check_dict_case_safety_wit_31_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_safety_wit_31_split_goal_2 : check_dict_case_safety_wit_31_split_goal_2.
Proof. Abort.

Lemma proof_of_check_dict_case_safety_wit_31 : check_dict_case_safety_wit_31.
Proof.
  pre_process; entailer!.
  all: destruct PreH17 as (_ & _ & _ & ? & ? & ?); lia.
Qed.

Lemma proof_of_check_dict_case_safety_wit_32_split_goal_1 : check_dict_case_safety_wit_32_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_safety_wit_32_split_goal_2 : check_dict_case_safety_wit_32_split_goal_2.
Proof. Abort.

Lemma proof_of_check_dict_case_safety_wit_32 : check_dict_case_safety_wit_32.
Proof.
  pre_process; entailer!.
  all: destruct PreH19 as (_ & _ & _ & ? & ? & ?); lia.
Qed.

Lemma proof_of_check_dict_case_safety_wit_36_split_goal_1 : check_dict_case_safety_wit_36_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_safety_wit_36_split_goal_2 : check_dict_case_safety_wit_36_split_goal_2.
Proof. Abort.

Lemma proof_of_check_dict_case_safety_wit_36 : check_dict_case_safety_wit_36.
Proof.
  pre_process; entailer!.
  all: destruct PreH18 as (_ & Hwf);
       specialize (Hwf k ltac:(lia));
       lia.
Qed.

Lemma proof_of_check_dict_case_safety_wit_37_split_goal_1 : check_dict_case_safety_wit_37_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_safety_wit_37_split_goal_2 : check_dict_case_safety_wit_37_split_goal_2.
Proof. Abort.

Lemma proof_of_check_dict_case_safety_wit_37 : check_dict_case_safety_wit_37.
Proof.
  pre_process; entailer!.
  all: destruct PreH16 as (_ & Hwf);
       specialize (Hwf k ltac:(lia));
       lia.
Qed.

Lemma proof_of_check_dict_case_entail_wit_1_split_goal_1 : check_dict_case_entail_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_1 : check_dict_case_entail_wit_1.
Proof.
  pre_process; entailer!.
  unfold problem_95_spec_z, problem_95_spec, rows_to_dictionary_z, bool_of_z in *.
  destruct PreH4 as [Hlen _].
  rewrite PreH1 in Hlen.
  apply Zlength_nil_inv in Hlen.
  subst rows.
  simpl.
  reflexivity.
Qed.

Lemma proof_of_check_dict_case_entail_wit_2_split_goal_1 : check_dict_case_entail_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_2 : check_dict_case_entail_wit_2.
Proof.
  pre_process; entailer!.
  unfold scan_state_z, scanned_all_letters_z, scanned_has_lower_z, scanned_has_upper_z.
  repeat split; try lia.
  - intros r j H.
    unfold scanned_char_z, scanned_position_z in H.
    lia.
  - intros (r & j & H & _).
    unfold scanned_char_z, scanned_position_z in H.
    lia.
  - intros (r & j & H & _).
    unfold scanned_char_z, scanned_position_z in H.
    lia.
Qed.

Lemma proof_of_check_dict_case_entail_wit_4_split_goal_spatial : check_dict_case_entail_wit_4_split_goal_spatial.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_4 : check_dict_case_entail_wit_4.
Proof.
  pre_process_default.
  prop_apply (CharPtrArray2.full_Zlength keys_pre dict_size_pre rows).
  Intros_p Hlen.
  sep_apply_l_atomic (CharPtrArray2.full_split_to_missing_i keys_pre k dict_size_pre rows).
  - dump_pre_spatial.
    lia.
  - Intros row_ptr.
    Exists row_ptr.
    unfold StorePtrAsElement.storeA.
    rewrite sizeof_ptr.
    entailer!.
Qed.

Lemma proof_of_check_dict_case_entail_wit_6_split_goal_1 : check_dict_case_entail_wit_6_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_6 : check_dict_case_entail_wit_6.
Proof.
  pre_process; entailer!.
  destruct PreH6 as [_ Hwf].
  specialize (Hwf k ltac:(lia)).
  lia.
Qed.

Lemma proof_of_check_dict_case_entail_wit_7_1_split_goal_1 : check_dict_case_entail_wit_7_1_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_7_1_split_goal_2 : check_dict_case_entail_wit_7_1_split_goal_2.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_7_1_split_goal_3 : check_dict_case_entail_wit_7_1_split_goal_3.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_7_1 : check_dict_case_entail_wit_7_1.
Proof.
  pre_process; entailer!.
  - eapply invalid_char_seen_spec0 with (dict_size := dict_size_pre) (k := k) (i := i);
      [exact PreH13 |].
    eapply invalid_char_seen_from_nonzero_nonletter; eauto.
    intro Hletter. unfold letter_char_z, lower_char_z, upper_char_z in Hletter. lia.
  - eapply invalid_char_seen_from_nonzero_nonletter; eauto.
    intro Hletter. unfold letter_char_z, lower_char_z, upper_char_z in Hletter. lia.
  - assert (Hinvalid: invalid_char_seen_z rows k i).
    { eapply invalid_char_seen_from_nonzero_nonletter; eauto.
      intro Hletter. unfold letter_char_z, lower_char_z, upper_char_z in Hletter. lia. }
    unfold invalid_char_seen_z, payload_index_z in Hinvalid.
    lia.
Qed.

Lemma proof_of_check_dict_case_entail_wit_7_2_split_goal_1 : check_dict_case_entail_wit_7_2_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_7_2_split_goal_2 : check_dict_case_entail_wit_7_2_split_goal_2.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_7_2_split_goal_3 : check_dict_case_entail_wit_7_2_split_goal_3.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_7_2 : check_dict_case_entail_wit_7_2.
Proof.
  pre_process; entailer!.
  - eapply invalid_char_seen_spec0 with (dict_size := dict_size_pre) (k := k) (i := i);
      [exact PreH10 |].
    eapply invalid_char_seen_from_nonzero_nonletter; eauto.
    intro Hletter. unfold letter_char_z, lower_char_z, upper_char_z in Hletter. lia.
  - eapply invalid_char_seen_from_nonzero_nonletter; eauto.
    intro Hletter. unfold letter_char_z, lower_char_z, upper_char_z in Hletter. lia.
  - assert (Hinvalid: invalid_char_seen_z rows k i).
    { eapply invalid_char_seen_from_nonzero_nonletter; eauto.
      intro Hletter. unfold letter_char_z, lower_char_z, upper_char_z in Hletter. lia. }
    unfold invalid_char_seen_z, payload_index_z in Hinvalid.
    lia.
Qed.

Lemma proof_of_check_dict_case_entail_wit_7_3_split_goal_1 : check_dict_case_entail_wit_7_3_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_7_3_split_goal_2 : check_dict_case_entail_wit_7_3_split_goal_2.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_7_3_split_goal_3 : check_dict_case_entail_wit_7_3_split_goal_3.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_7_3 : check_dict_case_entail_wit_7_3.
Proof.
  pre_process; entailer!.
  - eapply invalid_char_seen_spec0 with (dict_size := dict_size_pre) (k := k) (i := i);
      [exact PreH12 |].
    eapply invalid_char_seen_from_nonzero_nonletter; eauto.
    intro Hletter. unfold letter_char_z, lower_char_z, upper_char_z in Hletter. lia.
  - eapply invalid_char_seen_from_nonzero_nonletter; eauto.
    intro Hletter. unfold letter_char_z, lower_char_z, upper_char_z in Hletter. lia.
  - assert (Hinvalid: invalid_char_seen_z rows k i).
    { eapply invalid_char_seen_from_nonzero_nonletter; eauto.
      intro Hletter. unfold letter_char_z, lower_char_z, upper_char_z in Hletter. lia. }
    unfold invalid_char_seen_z, payload_index_z in Hinvalid.
    lia.
Qed.

Lemma proof_of_check_dict_case_entail_wit_8_1_split_goal_1 : check_dict_case_entail_wit_8_1_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_8_1_split_goal_2 : check_dict_case_entail_wit_8_1_split_goal_2.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_8_1_split_goal_3 : check_dict_case_entail_wit_8_1_split_goal_3.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_8_1 : check_dict_case_entail_wit_8_1.
Proof.
  pre_process; entailer!.
  - eapply mixed_case_seen_spec0 with (dict_size := dict_size_pre) (k := k) (i := i + 1);
      [exact PreH16 |].
    eapply mixed_case_after_upper_with_lower; eauto; try lia.
    + destruct PreH16 as [Hlen _]. lia.
    + eapply payload_index_from_nonzero; eauto.
    + unfold upper_char_z; lia.
  - eapply mixed_case_after_upper_with_lower; eauto; try lia.
    + destruct PreH16 as [Hlen _]. lia.
    + eapply payload_index_from_nonzero; eauto.
    + unfold upper_char_z; lia.
  - assert (Hpayload: payload_index_z (Znth k rows nil) i).
    { eapply payload_index_from_nonzero; eauto. }
    unfold payload_index_z in Hpayload. lia.
Qed.

Lemma proof_of_check_dict_case_entail_wit_8_2_split_goal_1 : check_dict_case_entail_wit_8_2_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_8_2_split_goal_2 : check_dict_case_entail_wit_8_2_split_goal_2.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_8_2_split_goal_3 : check_dict_case_entail_wit_8_2_split_goal_3.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_8_2 : check_dict_case_entail_wit_8_2.
Proof.
  pre_process; entailer!.
  - eapply mixed_case_seen_spec0 with (dict_size := dict_size_pre) (k := k) (i := i + 1);
      [exact PreH18 |].
    eapply mixed_case_after_lower_with_upper; eauto; try lia.
    + destruct PreH18 as [Hlen _]. lia.
    + eapply payload_index_from_nonzero; eauto.
    + unfold lower_char_z; lia.
  - eapply mixed_case_after_lower_with_upper; eauto; try lia.
    + destruct PreH18 as [Hlen _]. lia.
    + eapply payload_index_from_nonzero; eauto.
    + unfold lower_char_z; lia.
  - assert (Hpayload: payload_index_z (Znth k rows nil) i).
    { eapply payload_index_from_nonzero; eauto. }
    unfold payload_index_z in Hpayload. lia.
Qed.

Lemma proof_of_check_dict_case_entail_wit_9_1_split_goal_1 : check_dict_case_entail_wit_9_1_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_9_1_split_goal_2 : check_dict_case_entail_wit_9_1_split_goal_2.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_9_1 : check_dict_case_entail_wit_9_1.
Proof.
  pre_process; entailer!.
  unfold scan_state_z, scanned_all_letters_z, scanned_has_lower_z,
    scanned_has_upper_z, scanned_char_z, scanned_position_z,
    letter_char_z, lower_char_z, upper_char_z in *.
  destruct PreH20 as [Hall [Hlower [Hupper [Hislower [Hisupper Hsum]]]]].
  assert (Hpayload_cur: payload_index_z (Znth k rows nil) i)
    by (eapply payload_index_from_nonzero; eauto).
  unfold payload_index_z in Hpayload_cur.
  assert (Hk_rows: 0 <= k < Zlength rows)
    by (destruct PreH18 as [Hlen _]; lia).
  repeat split; try lia.
  - intros r j Hscan.
    destruct Hscan as [Hr [Hpos Hj]].
    destruct Hpos as [[Hrlt Hj0] | [Hr_eq [Hj0 Hjlt]]].
    + apply Hall. split; [lia | split; [left; lia | lia]].
    + subst r.
      destruct (Z.eq_dec j i).
      * subst j. right; lia.
      * apply Hall. split; [lia | split; [right; lia | lia]].
  - intro Htrue_lower.
    exists k; exists i. split; [split; [lia | split; [right; lia | lia]] | lia].
  - intro H.
    destruct H as (r & j & [Hr [Hpos Hj]] & Hchar).
    destruct Hpos as [[Hrlt Hj0] | [Hr_eq [Hj0 Hjlt]]].
    + assert (Hisupper1: isupper = 1).
      { apply (proj2 Hupper). exists r; exists j.
        split; [split; [lia | split; [left; lia | lia]] | lia]. }
      lia.
    + subst r.
      destruct (Z.eq_dec j i).
      * subst j. assert (Hisupper1: isupper = 1).
        { apply (proj2 Hupper). exists k; exists i.
          split; [split; [lia | split; [right; lia | lia]] | lia]. }
        lia.
      * assert (Hisupper1: isupper = 1).
        { apply (proj2 Hupper). exists k; exists j.
          split; [split; [lia | split; [right; lia | lia]] | lia]. }
        lia.
  - assert (Hpayload_tmp: payload_index_z (Znth k rows nil) i)
      by (eapply payload_index_from_nonzero; eauto).
    unfold payload_index_z in Hpayload_tmp. lia.
Qed.

Lemma proof_of_check_dict_case_entail_wit_9_2_split_goal_1 : check_dict_case_entail_wit_9_2_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_9_2_split_goal_2 : check_dict_case_entail_wit_9_2_split_goal_2.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_9_2 : check_dict_case_entail_wit_9_2.
Proof.
  pre_process; entailer!.
  unfold scan_state_z, scanned_all_letters_z, scanned_has_lower_z,
    scanned_has_upper_z, scanned_char_z, scanned_position_z,
    letter_char_z, lower_char_z, upper_char_z in *.
  destruct PreH18 as [Hall [Hlower [Hupper [Hislower [Hisupper Hsum]]]]].
  assert (Hpayload_cur: payload_index_z (Znth k rows nil) i)
    by (eapply payload_index_from_nonzero; eauto).
  unfold payload_index_z in Hpayload_cur.
  assert (Hk_rows: 0 <= k < Zlength rows)
    by (destruct PreH16 as [Hlen _]; lia).
  repeat split; try lia.
  - intros r j Hscan.
    destruct Hscan as [Hr [Hpos Hj]].
    destruct Hpos as [[Hrlt Hj0] | [Hr_eq [Hj0 Hjlt]]].
    + apply Hall. split; [lia | split; [left; lia | lia]].
    + subst r.
      destruct (Z.eq_dec j i).
      * subst j. left; lia.
      * apply Hall. split; [lia | split; [right; lia | lia]].
  - intro H.
    destruct H as (r & j & [Hr [Hpos Hj]] & Hchar).
    destruct Hpos as [[Hrlt Hj0] | [Hr_eq [Hj0 Hjlt]]].
    + assert (Hislower1: islower = 1).
      { apply (proj2 Hlower). exists r; exists j.
        split; [split; [lia | split; [left; lia | lia]] | lia]. }
      lia.
    + subst r.
      destruct (Z.eq_dec j i).
      * subst j. assert (Hislower1: islower = 1).
        { apply (proj2 Hlower). exists k; exists i.
          split; [split; [lia | split; [right; lia | lia]] | lia]. }
        lia.
      * assert (Hislower1: islower = 1).
        { apply (proj2 Hlower). exists k; exists j.
          split; [split; [lia | split; [right; lia | lia]] | lia]. }
        lia.
  - intro Htrue_upper.
    exists k; exists i. split; [split; [lia | split; [right; lia | lia]] | lia].
  - assert (Hpayload_tmp: payload_index_z (Znth k rows nil) i)
      by (eapply payload_index_from_nonzero; eauto).
    unfold payload_index_z in Hpayload_tmp. lia.
Qed.

Lemma proof_of_check_dict_case_entail_wit_10_split_goal_1 : check_dict_case_entail_wit_10_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_10_split_goal_spatial : check_dict_case_entail_wit_10_split_goal_spatial.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_10 : check_dict_case_entail_wit_10.
Proof.
  pre_process_default.
  pose proof (CharPtrArray2.missing_i_merge_to_full
    keys_pre k dict_size_pre row_ptr rows (Znth k rows nil)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  rewrite sizeof_ptr.
  change (CharPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth k rows nil)) (Znth k rows nil)) with
    (CharArray.full row_ptr (Zlength (Znth k rows nil))
      (Znth k rows nil)) in Hmerge.
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  entailer!.
  unfold scan_state_z, scanned_all_letters_z, scanned_has_lower_z,
    scanned_has_upper_z, scanned_char_z, scanned_position_z in *.
  destruct PreH11 as [Hall [Hlower [Hupper [Hislower [Hisupper Hsum]]]]].
  assert (Hi_last: i = Zlength (Znth k rows nil) - 1)
    by (eapply zero_index_is_row_last; eauto).
  repeat split; try lia.
  - intros r j Hscan.
    apply Hall.
    destruct Hscan as [Hr [Hpos Hj]].
    destruct Hpos as [[Hr0 Hj0] | [Hr_eq [Hj0 Hjlt]]]; [| lia].
    split; [lia |].
    split.
    + destruct (Z.eq_dec r k) as [-> | Hrk].
      * right; lia.
      * left; lia.
    + lia.
  - intro Hlow_flag.
    destruct (proj1 Hlower Hlow_flag) as (r & j & [Hr [Hpos Hj]] & Hchar).
    exists r; exists j. split; [| exact Hchar].
    split; [lia |].
    split; [left; lia | lia].
  - intro Hlow_seen.
    destruct Hlow_seen as (r & j & [Hr [Hpos Hj]] & Hchar).
    apply (proj2 Hlower).
    destruct Hpos as [[Hr0 Hj0] | [Hr_eq [Hj0 Hjlt]]]; [| lia].
    exists r; exists j. split; [| exact Hchar].
    split; [lia |].
    split.
    + destruct (Z.eq_dec r k) as [-> | Hrk].
      * right; lia.
      * left; lia.
    + lia.
  - intro Hup_flag.
    destruct (proj1 Hupper Hup_flag) as (r & j & [Hr [Hpos Hj]] & Hchar).
    exists r; exists j. split; [| exact Hchar].
    split; [lia |].
    split; [left; lia | lia].
  - intro Hup_seen.
    destruct Hup_seen as (r & j & [Hr [Hpos Hj]] & Hchar).
    apply (proj2 Hupper).
    destruct Hpos as [[Hr0 Hj0] | [Hr_eq [Hj0 Hjlt]]]; [| lia].
    exists r; exists j. split; [| exact Hchar].
    split; [lia |].
    split.
    + destruct (Z.eq_dec r k) as [-> | Hrk].
      * right; lia.
      * left; lia.
    + lia.
Qed.

Lemma proof_of_check_dict_case_entail_wit_12_split_goal_1 : check_dict_case_entail_wit_12_split_goal_1.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_12_split_goal_2 : check_dict_case_entail_wit_12_split_goal_2.
Proof. Abort.

Lemma proof_of_check_dict_case_entail_wit_12 : check_dict_case_entail_wit_12.
Proof.
  pre_process; entailer!.
  - eapply rows_uniform_spec1; eauto.
    eapply rows_uniform_from_final_scan; eauto.
  - eapply rows_uniform_from_final_scan; eauto.
Qed.

Lemma proof_of_check_dict_case_return_wit_2 : check_dict_case_return_wit_2.
Proof.
  pre_process.
  pose proof (CharPtrArray2.missing_i_merge_to_full
    keys_pre k dict_size_pre row_ptr rows (Znth k rows nil)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  rewrite sizeof_ptr.
  change (CharPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth k rows nil)) (Znth k rows nil)) with
    (CharArray.full row_ptr (Zlength (Znth k rows nil))
      (Znth k rows nil)) in Hmerge.
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  entailer!.
  Left.
  entailer!.
Qed.

Lemma proof_of_check_dict_case_return_wit_3 : check_dict_case_return_wit_3.
Proof.
  pre_process.
  pose proof (CharPtrArray2.missing_i_merge_to_full
    keys_pre k dict_size_pre row_ptr rows (Znth k rows nil)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  rewrite sizeof_ptr.
  change (CharPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth k rows nil)) (Znth k rows nil)) with
    (CharArray.full row_ptr (Zlength (Znth k rows nil))
      (Znth k rows nil)) in Hmerge.
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  entailer!.
  Left.
  entailer!.
Qed.
