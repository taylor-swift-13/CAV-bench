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
From SimpleC.EE.CAV.verify_20260627_15362625786_p095_check_dict_case Require Import p095_check_dict_case_goal.
From SimpleC.EE.CAV.verify_20260627_15362625786_p095_check_dict_case Require Import p095_check_dict_case_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p095_check_dict_case.
Local Open Scope sac.



Lemma my_Znth_irrel : forall (l : list (list Z)) n d1 d2,
  0 <= n < Zlength l -> Znth n l d1 = Znth n l d2.
Proof.
  intros l n d1 d2 H. unfold Znth.
  assert (Hn : (Z.to_nat n < length l)%nat).
  { pose proof (@Zlength_correct (list Z) l) as Hzc.
    rewrite Hzc in H.
    apply Nat2Z.inj_lt.
    rewrite Z2Nat.id by lia.
    lia. }
  exact (@nth_indep (list Z) l (Z.to_nat n) d1 d2 Hn).
Qed.
Lemma wf_length_bound : forall rows ds k,
  rows_well_formed_z rows ds -> 0 <= k < ds -> Zlength (Znth k rows nil) <= 101.
Proof. intros rows ds k [Hlen Hrow] Hk. specialize (Hrow k Hk). destruct Hrow as [[_ H2] _]. exact H2. Qed.

Lemma wf_length_range : forall rows ds k,
  rows_well_formed_z rows ds -> 0 <= k < ds -> 0 < Zlength (Znth k rows nil) <= 101.
Proof. intros rows ds k [Hlen Hrow] Hk. specialize (Hrow k Hk). destruct Hrow as [[H1 H2] _]. split; assumption. Qed.

(* safety_wit_36 *)
Lemma proof_of_check_dict_case_safety_wit_36_split_goal_1 : check_dict_case_safety_wit_36_split_goal_1.
Proof. pre_process. dump_pre_spatial.
  match goal with [ H : rows_well_formed_z ?r ?d, H1 : 0 <= ?k, H2 : ?k < ?d |- _ ] =>
    pose proof (wf_length_bound r d k H (conj H1 H2)); lia end. Qed.
Lemma proof_of_check_dict_case_safety_wit_36_split_goal_2 : check_dict_case_safety_wit_36_split_goal_2.
Proof. pre_process. Qed.
Lemma proof_of_check_dict_case_safety_wit_36 : check_dict_case_safety_wit_36.
Proof. right. pre_process. split_pures.
  - dump_pre_spatial. match goal with [ H : rows_well_formed_z ?r ?d, H1 : 0 <= ?k, H2 : ?k < ?d |- _ ] =>
      pose proof (wf_length_bound r d k H (conj H1 H2)); lia end.
  - dump_pre_spatial. lia. Qed.

(* safety_wit_37 *)
Lemma proof_of_check_dict_case_safety_wit_37_split_goal_1 : check_dict_case_safety_wit_37_split_goal_1.
Proof. pre_process. dump_pre_spatial.
  match goal with [ H : rows_well_formed_z ?r ?d, H1 : 0 <= ?k, H2 : ?k < ?d |- _ ] =>
    pose proof (wf_length_bound r d k H (conj H1 H2)); lia end. Qed.
Lemma proof_of_check_dict_case_safety_wit_37_split_goal_2 : check_dict_case_safety_wit_37_split_goal_2.
Proof. pre_process. Qed.
Lemma proof_of_check_dict_case_safety_wit_37 : check_dict_case_safety_wit_37.
Proof. right. pre_process. split_pures.
  - dump_pre_spatial. match goal with [ H : rows_well_formed_z ?r ?d, H1 : 0 <= ?k, H2 : ?k < ?d |- _ ] =>
      pose proof (wf_length_bound r d k H (conj H1 H2)); lia end.
  - dump_pre_spatial. lia. Qed.

(* entail_wit_1 *)
Lemma proof_of_check_dict_case_entail_wit_1_split_goal_1 : check_dict_case_entail_wit_1_split_goal_1.
Proof. pre_process. dump_pre_spatial. eapply problem_95_spec_z_empty; eauto. Qed.
Lemma proof_of_check_dict_case_entail_wit_1 : check_dict_case_entail_wit_1.
Proof. right. pre_process. split.
  - simpl. eapply problem_95_spec_z_empty; eauto.
  - assumption. Qed.

(* entail_wit_2 *)
Lemma proof_of_check_dict_case_entail_wit_2_split_goal_1 : check_dict_case_entail_wit_2_split_goal_1.
Proof. pre_process. dump_pre_spatial. apply scan_state_z_initial. Qed.
Lemma proof_of_check_dict_case_entail_wit_2 : check_dict_case_entail_wit_2.
Proof. right. pre_process. split.
  - simpl. apply scan_state_z_initial.
  - assumption. Qed.

(* entail_wit_3 *)
Lemma proof_of_check_dict_case_entail_wit_3_split_goal_spatial : check_dict_case_entail_wit_3_split_goal_spatial.
Proof. pre_process.
  destruct PreH7 as [Hlen _].
  assert (Hkin : 0 <= k < Zlength rows) by (rewrite Hlen; split; [exact PreH3 | exact PreH2]).
  assert (Heq : Znth k rows __default__List_Z = Znth k rows nil) by (apply (my_Znth_irrel rows k __default__List_Z nil); exact Hkin).
  rewrite Heq. exact (fun m H => H). Qed.
Lemma proof_of_check_dict_case_entail_wit_3 : check_dict_case_entail_wit_3.
Proof. right. pre_process.
  destruct PreH7 as [Hlen _].
  assert (Hkin : 0 <= k < Zlength rows) by (rewrite Hlen; split; [exact PreH3 | exact PreH2]).
  assert (Heq : Znth k rows __default__List_Z = Znth k rows nil) by (apply (my_Znth_irrel rows k __default__List_Z nil); exact Hkin).
  rewrite Heq. exact (fun m H => H). Qed.

(* entail_wit_5 *)
Lemma proof_of_check_dict_case_entail_wit_5_split_goal_1 : check_dict_case_entail_wit_5_split_goal_1.
Proof. pre_process. dump_pre_spatial.
  pose proof (wf_length_range rows dict_size_pre k PreH9 (conj PreH1 PreH2)) as [Hlo Hhi]; exact Hlo. Qed.
Lemma proof_of_check_dict_case_entail_wit_5 : check_dict_case_entail_wit_5.
Proof. right. pre_process. split.
  - simpl. pose proof (wf_length_range rows dict_size_pre k PreH9 (conj PreH1 PreH2)) as [Hlo Hhi]; exact Hlo.
  - assumption. Qed.

(* entail_wit_6_1 *)
Lemma proof_of_check_dict_case_entail_wit_6_1_split_goal_1 : check_dict_case_entail_wit_6_1_split_goal_1.
Proof. pre_process. dump_pre_spatial.
  assert (Hk : 0 <= k < dict_size_pre) by (split; assumption);
    assert (Hi : 0 <= i < Zlength (Znth k rows nil)) by (split; assumption);
    assert (Hnl : ~ letter_char_z (Znth i (Znth k rows nil) 0));
    [ intro Hl; unfold letter_char_z in Hl; destruct Hl as [Hu | Hl];
      [ unfold upper_char_z in Hu; lia | unfold lower_char_z in Hl; lia ] |];
    eapply problem_95_spec_z_invalid; [eassumption | eapply invalid_char_seen_intro; [eassumption | exact Hk | exact Hi | eassumption | exact Hnl]]. Qed.
Lemma proof_of_check_dict_case_entail_wit_6_1 : check_dict_case_entail_wit_6_1.
Proof. right. pre_process. split.
  - simpl. assert (Hk : 0 <= k < dict_size_pre) by (split; assumption);
    assert (Hi : 0 <= i < Zlength (Znth k rows nil)) by (split; assumption);
    assert (Hnl : ~ letter_char_z (Znth i (Znth k rows nil) 0));
    [ intro Hl; unfold letter_char_z in Hl; destruct Hl as [Hu | Hl];
      [ unfold upper_char_z in Hu; lia | unfold lower_char_z in Hl; lia ] |];
    eapply problem_95_spec_z_invalid; [eassumption | eapply invalid_char_seen_intro; [eassumption | exact Hk | exact Hi | eassumption | exact Hnl]].
  - assumption. Qed.

(* entail_wit_6_2 *)
Lemma proof_of_check_dict_case_entail_wit_6_2_split_goal_1 : check_dict_case_entail_wit_6_2_split_goal_1.
Proof. pre_process. dump_pre_spatial.
  assert (Hk : 0 <= k < dict_size_pre) by (split; assumption);
    assert (Hi : 0 <= i < Zlength (Znth k rows nil)) by (split; assumption);
    assert (Hnl : ~ letter_char_z (Znth i (Znth k rows nil) 0));
    [ intro Hl; unfold letter_char_z in Hl; destruct Hl as [Hu | Hl];
      [ unfold upper_char_z in Hu; lia | unfold lower_char_z in Hl; lia ] |];
    eapply problem_95_spec_z_invalid; [eassumption | eapply invalid_char_seen_intro; [eassumption | exact Hk | exact Hi | eassumption | exact Hnl]]. Qed.
Lemma proof_of_check_dict_case_entail_wit_6_2 : check_dict_case_entail_wit_6_2.
Proof. right. pre_process. split.
  - simpl. assert (Hk : 0 <= k < dict_size_pre) by (split; assumption);
    assert (Hi : 0 <= i < Zlength (Znth k rows nil)) by (split; assumption);
    assert (Hnl : ~ letter_char_z (Znth i (Znth k rows nil) 0));
    [ intro Hl; unfold letter_char_z in Hl; destruct Hl as [Hu | Hl];
      [ unfold upper_char_z in Hu; lia | unfold lower_char_z in Hl; lia ] |];
    eapply problem_95_spec_z_invalid; [eassumption | eapply invalid_char_seen_intro; [eassumption | exact Hk | exact Hi | eassumption | exact Hnl]].
  - assumption. Qed.

(* entail_wit_6_3 *)
Lemma proof_of_check_dict_case_entail_wit_6_3_split_goal_1 : check_dict_case_entail_wit_6_3_split_goal_1.
Proof. pre_process. dump_pre_spatial.
  assert (Hk : 0 <= k < dict_size_pre) by (split; assumption);
    assert (Hi : 0 <= i < Zlength (Znth k rows nil)) by (split; assumption);
    assert (Hnl : ~ letter_char_z (Znth i (Znth k rows nil) 0));
    [ intro Hl; unfold letter_char_z in Hl; destruct Hl as [Hu | Hl];
      [ unfold upper_char_z in Hu; lia | unfold lower_char_z in Hl; lia ] |];
    eapply problem_95_spec_z_invalid; [eassumption | eapply invalid_char_seen_intro; [eassumption | exact Hk | exact Hi | eassumption | exact Hnl]]. Qed.
Lemma proof_of_check_dict_case_entail_wit_6_3 : check_dict_case_entail_wit_6_3.
Proof. right. pre_process. split.
  - simpl. assert (Hk : 0 <= k < dict_size_pre) by (split; assumption);
    assert (Hi : 0 <= i < Zlength (Znth k rows nil)) by (split; assumption);
    assert (Hnl : ~ letter_char_z (Znth i (Znth k rows nil) 0));
    [ intro Hl; unfold letter_char_z in Hl; destruct Hl as [Hu | Hl];
      [ unfold upper_char_z in Hu; lia | unfold lower_char_z in Hl; lia ] |];
    eapply problem_95_spec_z_invalid; [eassumption | eapply invalid_char_seen_intro; [eassumption | exact Hk | exact Hi | eassumption | exact Hnl]].
  - assumption. Qed.

(* entail_wit_7_1 *)
Lemma proof_of_check_dict_case_entail_wit_7_1_split_goal_1 : check_dict_case_entail_wit_7_1_split_goal_1.
Proof. pre_process. dump_pre_spatial.
  assert (Hk : 0 <= k < dict_size_pre) by (split; assumption);
    assert (Hi : 0 <= i < Zlength (Znth k rows nil)) by (split; assumption);
    assert (Hu : upper_char_z (Znth i (Znth k rows nil) 0)) by (unfold upper_char_z; split; assumption);
    eapply problem_95_spec_z_mixed; [eassumption | eapply mixed_case_seen_upper_intro; [eassumption | exact Hk | exact Hi | eassumption | exact Hu | eassumption | eassumption]]. Qed.
Lemma proof_of_check_dict_case_entail_wit_7_1 : check_dict_case_entail_wit_7_1.
Proof. right. pre_process. split.
  - simpl. assert (Hk : 0 <= k < dict_size_pre) by (split; assumption);
    assert (Hi : 0 <= i < Zlength (Znth k rows nil)) by (split; assumption);
    assert (Hu : upper_char_z (Znth i (Znth k rows nil) 0)) by (unfold upper_char_z; split; assumption);
    eapply problem_95_spec_z_mixed; [eassumption | eapply mixed_case_seen_upper_intro; [eassumption | exact Hk | exact Hi | eassumption | exact Hu | eassumption | eassumption]].
  - assumption. Qed.

(* entail_wit_7_2 *)
Lemma proof_of_check_dict_case_entail_wit_7_2_split_goal_1 : check_dict_case_entail_wit_7_2_split_goal_1.
Proof. pre_process. dump_pre_spatial.
  assert (Hk : 0 <= k < dict_size_pre) by (split; assumption);
    assert (Hi : 0 <= i < Zlength (Znth k rows nil)) by (split; assumption);
    assert (Hl : lower_char_z (Znth i (Znth k rows nil) 0)) by (unfold lower_char_z; split; assumption);
    eapply problem_95_spec_z_mixed; [eassumption | eapply mixed_case_seen_lower_intro; [eassumption | exact Hk | exact Hi | eassumption | exact Hl | eassumption | eassumption]]. Qed.
Lemma proof_of_check_dict_case_entail_wit_7_2 : check_dict_case_entail_wit_7_2.
Proof. right. pre_process. split.
  - simpl. assert (Hk : 0 <= k < dict_size_pre) by (split; assumption);
    assert (Hi : 0 <= i < Zlength (Znth k rows nil)) by (split; assumption);
    assert (Hl : lower_char_z (Znth i (Znth k rows nil) 0)) by (unfold lower_char_z; split; assumption);
    eapply problem_95_spec_z_mixed; [eassumption | eapply mixed_case_seen_lower_intro; [eassumption | exact Hk | exact Hi | eassumption | exact Hl | eassumption | eassumption]].
  - assumption. Qed.

(* entail_wit_8_1 *)
Lemma proof_of_check_dict_case_entail_wit_8_1_split_goal_1 : check_dict_case_entail_wit_8_1_split_goal_1.
Proof. pre_process. dump_pre_spatial.
  assert (Hk : 0 <= k < dict_size_pre) by (split; assumption);
    assert (Hi : 0 <= i < Zlength (Znth k rows nil)) by (split; assumption);
    assert (Hl : lower_char_z (Znth i (Znth k rows nil) 0)) by (unfold lower_char_z; split; assumption);
    eapply scan_state_z_lower_step; [eassumption | exact Hk | exact Hi | eassumption | exact Hl | eassumption | eassumption]. Qed.
Lemma proof_of_check_dict_case_entail_wit_8_1_split_goal_2 : check_dict_case_entail_wit_8_1_split_goal_2.
Proof. pre_process. dump_pre_spatial.
  assert (Hk : 0 <= k < dict_size_pre) by (split; assumption);
    assert (Hi : 0 <= i < Zlength (Znth k rows nil)) by (split; assumption);
    assert (Hnz : Znth i (Znth k rows nil) 0 <> 0) by assumption;
    match goal with [ Hwf : rows_well_formed_z _ _ |- _ ] =>
    assert (Hp := payload_index_from_nonzero rows dict_size_pre k i Hwf Hk Hi Hnz);
    unfold payload_index_z in Hp; lia end. Qed.
Lemma proof_of_check_dict_case_entail_wit_8_1 : check_dict_case_entail_wit_8_1.
Proof. right. pre_process. repeat split; try assumption.
  - simpl. assert (Hk : 0 <= k < dict_size_pre) by (split; assumption);
    assert (Hi : 0 <= i < Zlength (Znth k rows nil)) by (split; assumption);
    assert (Hl : lower_char_z (Znth i (Znth k rows nil) 0)) by (unfold lower_char_z; split; assumption);
    eapply scan_state_z_lower_step; [eassumption | exact Hk | exact Hi | eassumption | exact Hl | eassumption | eassumption].
  - simpl. assert (Hk : 0 <= k < dict_size_pre) by (split; assumption);
    assert (Hi : 0 <= i < Zlength (Znth k rows nil)) by (split; assumption);
    assert (Hnz : Znth i (Znth k rows nil) 0 <> 0) by assumption;
    match goal with [ Hwf : rows_well_formed_z _ _ |- _ ] =>
    assert (Hp := payload_index_from_nonzero rows dict_size_pre k i Hwf Hk Hi Hnz);
    unfold payload_index_z in Hp; lia end. Qed.

(* entail_wit_8_2 *)
Lemma proof_of_check_dict_case_entail_wit_8_2_split_goal_1 : check_dict_case_entail_wit_8_2_split_goal_1.
Proof. pre_process. dump_pre_spatial.
  assert (Hk : 0 <= k < dict_size_pre) by (split; assumption);
    assert (Hi : 0 <= i < Zlength (Znth k rows nil)) by (split; assumption);
    assert (Hu : upper_char_z (Znth i (Znth k rows nil) 0)) by (unfold upper_char_z; split; assumption);
    eapply scan_state_z_upper_step; [eassumption | exact Hk | exact Hi | eassumption | exact Hu | eassumption | eassumption]. Qed.
Lemma proof_of_check_dict_case_entail_wit_8_2_split_goal_2 : check_dict_case_entail_wit_8_2_split_goal_2.
Proof. pre_process. dump_pre_spatial.
  assert (Hk : 0 <= k < dict_size_pre) by (split; assumption);
    assert (Hi : 0 <= i < Zlength (Znth k rows nil)) by (split; assumption);
    assert (Hnz : Znth i (Znth k rows nil) 0 <> 0) by assumption;
    match goal with [ Hwf : rows_well_formed_z _ _ |- _ ] =>
    assert (Hp := payload_index_from_nonzero rows dict_size_pre k i Hwf Hk Hi Hnz);
    unfold payload_index_z in Hp; lia end. Qed.
Lemma proof_of_check_dict_case_entail_wit_8_2 : check_dict_case_entail_wit_8_2.
Proof. right. pre_process. repeat split; try assumption.
  - simpl. assert (Hk : 0 <= k < dict_size_pre) by (split; assumption);
    assert (Hi : 0 <= i < Zlength (Znth k rows nil)) by (split; assumption);
    assert (Hu : upper_char_z (Znth i (Znth k rows nil) 0)) by (unfold upper_char_z; split; assumption);
    eapply scan_state_z_upper_step; [eassumption | exact Hk | exact Hi | eassumption | exact Hu | eassumption | eassumption].
  - simpl. assert (Hk : 0 <= k < dict_size_pre) by (split; assumption);
    assert (Hi : 0 <= i < Zlength (Znth k rows nil)) by (split; assumption);
    assert (Hnz : Znth i (Znth k rows nil) 0 <> 0) by assumption;
    match goal with [ Hwf : rows_well_formed_z _ _ |- _ ] =>
    assert (Hp := payload_index_from_nonzero rows dict_size_pre k i Hwf Hk Hi Hnz);
    unfold payload_index_z in Hp; lia end. Qed.

(* entail_wit_9 *)
Lemma proof_of_check_dict_case_entail_wit_9_split_goal_1 : check_dict_case_entail_wit_9_split_goal_1.
Proof. pre_process. dump_pre_spatial.
  assert (Hk : 0 <= k < dict_size_pre) by (split; assumption);
    assert (Hi : 0 <= i < Zlength (Znth k rows nil)) by (split; assumption);
    assert (Hz : Znth i (Znth k rows nil) 0 = 0) by assumption;
    match goal with [ Hwf : rows_well_formed_z _ _ |- _ ] =>
    eapply scan_state_z_finish_row; [eassumption | exact Hk | exact Hi | eassumption | eassumption] end. Qed.
Lemma proof_of_check_dict_case_entail_wit_9 : check_dict_case_entail_wit_9.
Proof. right. pre_process. split.
  - simpl. assert (Hk : 0 <= k < dict_size_pre) by (split; assumption);
    assert (Hi : 0 <= i < Zlength (Znth k rows nil)) by (split; assumption);
    assert (Hz : Znth i (Znth k rows nil) 0 = 0) by assumption;
    match goal with [ Hwf : rows_well_formed_z _ _ |- _ ] =>
    eapply scan_state_z_finish_row; [eassumption | exact Hk | exact Hi | eassumption | eassumption] end.
  - assumption. Qed.

(* entail_wit_10 *)
Lemma proof_of_check_dict_case_entail_wit_10_split_goal_spatial : check_dict_case_entail_wit_10_split_goal_spatial.
Proof. pre_process. repeat split; try assumption; try auto. Qed.
Lemma proof_of_check_dict_case_entail_wit_10 : check_dict_case_entail_wit_10.
Proof. left. pre_process. repeat split; try assumption.
  all: simpl; try lia; try assumption; try reflexivity. Qed.

(* entail_wit_11 *)
Lemma proof_of_check_dict_case_entail_wit_11_split_goal_1 : check_dict_case_entail_wit_11_split_goal_1.
Proof. pre_process. dump_pre_spatial.
  assert (Hk : 0 <= k < dict_size_pre) by (split; [exact PreH2 | exact PreH1]).
  pose proof (scan_state_z_done_uniform rows dict_size_pre islower isupper PreH6 Hk PreH12) as Hu.
  eapply problem_95_spec_z_success; [eassumption | eassumption | eassumption | exact Hk | exact Hu]. Qed.
Lemma proof_of_check_dict_case_entail_wit_11_split_goal_2 : check_dict_case_entail_wit_11_split_goal_2.
Proof. pre_process. dump_pre_spatial.
  assert (Hk : 0 <= k < dict_size_pre) by (split; [exact PreH2 | exact PreH1]).
  eapply scan_state_z_done_uniform; [eassumption | exact Hk | eassumption]. Qed.
Lemma proof_of_check_dict_case_entail_wit_11_split_goal_3 : check_dict_case_entail_wit_11_split_goal_3.
Proof. pre_process. dump_pre_spatial. lia. Qed.
Lemma proof_of_check_dict_case_entail_wit_11 : check_dict_case_entail_wit_11.
Proof. right. pre_process. repeat split; try assumption.
  - simpl. match goal with [ Hwf : rows_well_formed_z ?rows ?ds, Hk1 : 0 <= ?k, Hk2 : ?k < ?ds,
      Hscan : scan_state_z ?rows ?k 0 ?il ?iu |- _ ] =>
    assert (Hk : 0 <= k < ds) by (split; assumption);
    pose proof (scan_state_z_done_uniform rows ds il iu Hwf (conj Hk1 Hk2) Hscan) as Hu;
    eapply problem_95_spec_z_success; [eassumption | eassumption | eassumption | exact Hk | exact Hu] end.
  - simpl. match goal with [ Hwf : rows_well_formed_z ?rows ?ds, Hk1 : 0 <= ?k, Hk2 : ?k < ?ds,
      Hscan : scan_state_z ?rows ?k 0 ?il ?iu |- _ ] =>
    assert (Hk : 0 <= k < ds) by (split; assumption);
    eapply scan_state_z_done_uniform; [eassumption | exact Hk | eassumption] end.
  - simpl. lia. Qed.

(* return_wit_2 *)
Lemma proof_of_check_dict_case_return_wit_2 : check_dict_case_return_wit_2.
Proof. pre_process. left. repeat split; try assumption.
  all: simpl; try reflexivity; try assumption. Qed.

(* return_wit_3 *)
Lemma proof_of_check_dict_case_return_wit_3 : check_dict_case_return_wit_3.
Proof. pre_process. left. repeat split; try assumption.
  all: simpl; try reflexivity; try assumption. Qed.
