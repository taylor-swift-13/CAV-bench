Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
Require Import FunInd.
Require Import Recdef.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260711_2139396611_p015_string_sequence Require Import p015_string_sequence_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p015_string_sequence.
Require Import p015_string_sequence.
Require Import base_conversion_lib.
Local Open Scope sac.

(* ===================== base_digits helpers ===================== *)

Lemma base_digits_nonnil : forall n base, base_digits n base <> nil.
Proof.
  intros n base. rewrite base_digits_equation.
  destruct ((base <=? 1)%Z). { discriminate. }
  destruct ((n <=? 0)%Z). { discriminate. }
  destruct ((n <? base)%Z). { discriminate. }
  intro H. apply app_eq_nil in H. destruct H as [_ H]. discriminate.
Qed.

Lemma Zlength_base_digits_ge1 : forall n base, 1 <= Zlength (base_digits n base).
Proof.
  intros. pose proof (base_digits_nonnil n base).
  destruct (base_digits n base) eqn:E.
  - congruence.
  - rewrite Zlength_cons. pose proof (Zlength_nonneg l). lia.
Qed.

Lemma bdp_zero : forall base, base_digits_pos 0 base = nil.
Proof. intros. unfold base_digits_pos. rewrite Z.leb_refl. reflexivity. Qed.

Lemma bdp_pos : forall t base, 0 < t -> base_digits_pos t base = base_digits t base.
Proof.
  intros. unfold base_digits_pos.
  replace (Z.leb t 0) with false by (symmetry; apply Z.leb_gt; lia).
  reflexivity.
Qed.

Lemma bdp_step : forall t, 0 < t ->
  base_digits_pos t 10 = base_digits_pos (t / 10) 10 ++ (48 + t mod 10) :: nil.
Proof.
  intros t Ht. rewrite (bdp_pos t 10) by lia.
  rewrite base_digits_equation.
  replace ((10 <=? 1)%Z) with false by reflexivity.
  replace ((t <=? 0)%Z) with false by (symmetry; apply Z.leb_gt; lia).
  destruct ((t <? 10)%Z) eqn:Hlt.
  - apply Z.ltb_lt in Hlt.
    assert (Ht0 : t / 10 = 0) by (apply Z.div_small; lia).
    rewrite Ht0. rewrite bdp_zero. simpl.
    rewrite Z.mod_small by lia. reflexivity.
  - apply Z.ltb_ge in Hlt.
    assert (Hd : 1 <= t / 10) by (apply Z.div_le_lower_bound; lia).
    rewrite (bdp_pos (t / 10) 10) by lia. reflexivity.
Qed.

Lemma bdp_len_step : forall t, 0 < t ->
  Zlength (base_digits_pos t 10) = Zlength (base_digits_pos (t / 10) 10) + 1.
Proof.
  intros. rewrite (bdp_step t) by lia.
  rewrite Zlength_app, Zlength_cons, Zlength_nil. lia.
Qed.

Lemma base_digits_ge48 : forall n, Forall (fun c => 48 <= c) (base_digits n 10).
Proof.
  intros n. functional induction (base_digits n 10).
  - constructor; [lia | constructor].
  - constructor; [lia | constructor].
  - constructor; [ | constructor].
    apply Z.leb_gt in e0. lia.
  - rewrite Forall_app. split; [ assumption | ].
    constructor; [ | constructor].
    apply Z.leb_gt in e.
    pose proof (Z.mod_pos_bound n base ltac:(lia)). lia.
Qed.

Lemma base_digits_nonzero : forall n, Forall (fun c => c <> 0) (base_digits n 10).
Proof.
  intros. pose proof (base_digits_ge48 n).
  rewrite Forall_forall in *. intros x Hx. specialize (H x Hx). lia.
Qed.

(* ===================== sequence_prefix helpers ===================== *)

Lemma seqp_nat_SS : forall c,
  sequence_prefix_nat (S (S c)) =
  sequence_prefix_nat (S c) ++ 32 :: base_digits (Z.of_nat (S c)) 10.
Proof. intros. reflexivity. Qed.

Lemma seqp_step : forall i, 0 < i ->
  sequence_prefix (i + 1) = sequence_prefix i ++ (32 :: base_digits i 10).
Proof.
  intros i Hi. unfold sequence_prefix.
  assert (E1 : Z.to_nat (i + 1) = S (Z.to_nat i)).
  { rewrite Z2Nat.inj_add by lia. simpl. lia. }
  rewrite E1.
  destruct (Z.to_nat i) as [|c'] eqn:Ec.
  - exfalso.
    assert (Z.of_nat (Z.to_nat i) = i) by (apply Z2Nat.id; lia).
    rewrite Ec in H. simpl in H. lia.
  - rewrite seqp_nat_SS.
    replace (Z.of_nat (S c')) with i.
    2:{ rewrite <- Ec. rewrite Z2Nat.id by lia. reflexivity. }
    reflexivity.
Qed.

Lemma seqp_len_step : forall i, 0 < i ->
  Zlength (sequence_prefix (i + 1)) =
  Zlength (sequence_prefix i) + 1 + Zlength (base_digits i 10).
Proof.
  intros. rewrite (seqp_step i) by lia.
  rewrite Zlength_app, Zlength_cons. lia.
Qed.

Lemma seqp_nat_len_step_le : forall c,
  Zlength (sequence_prefix_nat c) <= Zlength (sequence_prefix_nat (S c)).
Proof.
  intros. destruct c as [|c'].
  - assert (sequence_prefix_nat 0 = nil) as E by reflexivity.
    rewrite E, Zlength_nil.
    pose proof (Zlength_nonneg (sequence_prefix_nat 1)). lia.
  - rewrite seqp_nat_SS. rewrite Zlength_app, Zlength_cons.
    pose proof (Zlength_nonneg (base_digits (Z.of_nat (S c')) 10)). lia.
Qed.

Lemma seqp_nat_len_mono : forall d c, (c <= d)%nat ->
  Zlength (sequence_prefix_nat c) <= Zlength (sequence_prefix_nat d).
Proof.
  induction d as [|d' IH]; intros c Hc.
  - assert (c = 0)%nat by lia. subst. lia.
  - destruct (Nat.eq_dec c (S d')).
    + subst. lia.
    + assert (c <= d')%nat by lia.
      pose proof (IH c H). pose proof (seqp_nat_len_step_le d'). lia.
Qed.

Lemma seqp_len_mono : forall a b, 0 <= a -> a <= b ->
  Zlength (sequence_prefix a) <= Zlength (sequence_prefix b).
Proof.
  intros. unfold sequence_prefix. apply seqp_nat_len_mono.
  apply Z2Nat.inj_le; lia.
Qed.

Lemma seqp_forall_nonzero : forall i, Forall (fun x => x <> 0) (sequence_prefix i).
Proof.
  intros. unfold sequence_prefix.
  generalize (Z.to_nat i). intro c. induction c as [|c0 IH].
  - simpl. constructor.
  - destruct c0 as [|c1].
    + assert (sequence_prefix_nat 1 = base_digits 0 10) as E by reflexivity.
      rewrite E. apply base_digits_nonzero.
    + rewrite seqp_nat_SS. rewrite Forall_app. split.
      * apply IH.
      * constructor. lia. apply base_digits_nonzero.
Qed.

(* ===================== misc helpers ===================== *)

Lemma Zlength_repeat_Z : forall (a:Z) n, 0 <= n -> Zlength (repeat_Z a n) = n.
Proof.
  intros. unfold repeat_Z. rewrite Zlength_correct, repeat_length.
  apply Z2Nat.id. lia.
Qed.

Lemma repeat_snoc_nat : forall (a:Z) (m:nat), repeat a (S m) = repeat a m ++ a :: nil.
Proof.
  induction m as [|m IH]; simpl.
  - reflexivity.
  - f_equal. apply IH.
Qed.

Lemma repeat_Z_snoc : forall (a:Z) n, 0 <= n ->
  repeat_Z a (n + 1) = repeat_Z a n ++ a :: nil.
Proof.
  intros. unfold repeat_Z.
  rewrite Z2Nat.inj_add by lia. simpl (Z.to_nat 1).
  rewrite Nat.add_1_r. apply repeat_snoc_nat.
Qed.

Lemma Znth_In_lem : forall (l:list Z) kk, 0 <= kk < Zlength l -> In (Znth kk l 0) l.
Proof.
  intros. unfold Znth. apply nth_In.
  apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia. rewrite <- Zlength_correct. lia.
Qed.

Lemma signed_last_nbits_id : forall x, 0 <= x < 128 -> signed_last_nbits x 8 = x.
Proof.
  intros. unfold signed_last_nbits. rewrite Z.mod_small by lia.
  destruct (Coqlib.zlt x (2 ^ (8 - 1))); simpl in *; lia.
Qed.

Lemma CharArray_full_one : forall (x:addr) v,
  (x + 0 * sizeof(CHAR)) # Char |-> v |-- CharArray.full x 1 (v :: nil).
Proof.
  intros. unfold CharArray.full, store_array. simpl.
  entailer!.
Qed.

Lemma replace_Znth_repeat_fill : forall fill v suffix, 0 <= fill ->
  replace_Znth fill v (repeat_Z 0 (fill + 1) ++ suffix)
  = repeat_Z 0 fill ++ (v :: suffix).
Proof.
  intros. rewrite repeat_Z_snoc by lia.
  rewrite <- app_assoc. simpl app.
  rewrite replace_Znth_app_r.
  2:{ rewrite Zlength_repeat_Z by lia. lia. }
  rewrite (replace_Znth_nothing fill (repeat_Z 0 fill) v).
  2:{ rewrite Zlength_repeat_Z by lia. lia. }
  rewrite Zlength_repeat_Z by lia.
  replace (fill - fill) with 0 by lia.
  reflexivity.
Qed.

Lemma replace_Znth_prefix_fill : forall prefix fill v suffix, 0 <= fill ->
  replace_Znth (Zlength prefix + fill) v (prefix ++ (repeat_Z 0 (fill + 1) ++ suffix))
  = prefix ++ (repeat_Z 0 fill ++ (v :: suffix)).
Proof.
  intros.
  rewrite replace_Znth_app_r by lia.
  rewrite (replace_Znth_nothing (Zlength prefix + fill) prefix v) by lia.
  replace (Zlength prefix + fill - Zlength prefix) with fill by lia.
  rewrite replace_Znth_repeat_fill by lia.
  reflexivity.
Qed.

(* ===================== witness proofs ===================== *)

Lemma proof_of_p015_string_sequence_safety_wit_19 : p015_string_sequence_safety_wit_19.
Proof.
  pre_process.
  match goal with H : base_count_state _ _ _ _ |- _ =>
    unfold base_count_state in H; destruct H as (Ht0 & Hd0 & Hsum) end.
  rewrite (bdp_pos i 10) in Hsum by lia.
  pose proof (Zlength_nonneg (base_digits_pos t 10)).
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p015_string_sequence_safety_wit_34 : p015_string_sequence_safety_wit_34.
Proof.
  pre_process.
  pose proof (Z.mod_pos_bound t 10 ltac:(lia)).
  assert (Hr : Z.rem t 10 = t mod 10) by (rewrite Zquot.Zrem_Zmod_pos; lia).
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p015_string_sequence_entail_wit_1 : p015_string_sequence_entail_wit_1.
Proof.
  pre_process.
  assert (Hs1 : sequence_prefix 1 = 48 :: nil).
  { unfold sequence_prefix. simpl. rewrite base_digits_equation. reflexivity. }
  rewrite Hs1.
  sep_apply CharArray_full_one.
  entailer!.
Qed.

Lemma proof_of_p015_string_sequence_entail_wit_2 : p015_string_sequence_entail_wit_2.
Proof.
  pre_process.
  unfold sequence_output_bound, sequence_output in *.
  pose proof (seqp_len_step i ltac:(lia)) as Hstep.
  pose proof (seqp_len_mono (i + 1) (n_pre + 1) ltac:(lia) ltac:(lia)) as Hmono.
  entailer!.
  unfold base_count_state.
  rewrite (bdp_pos i 10) by lia.
  split; [lia | split; [lia | lia]].
Qed.

Lemma proof_of_p015_string_sequence_entail_wit_3 : p015_string_sequence_entail_wit_3.
Proof.
  pre_process.
  assert (Hq : Z.quot t 10 = t / 10) by (rewrite Zquot.Zquot_Zdiv_pos; lia).
  rewrite Hq.
  match goal with H : base_count_state _ _ _ _ |- _ =>
    unfold base_count_state in H; destruct H as (Ht0 & Hd0 & Hsum) end.
  pose proof (bdp_len_step t ltac:(lia)) as Hls.
  entailer!.
  unfold base_count_state.
  split; [ | split].
  - apply Z.div_pos; lia.
  - lia.
  - lia.
Qed.

Lemma proof_of_p015_string_sequence_entail_wit_4 : p015_string_sequence_entail_wit_4.
Proof.
  pre_process.
  match goal with H : base_count_state _ _ _ _ |- _ =>
    unfold base_count_state in H; destruct H as (Ht0 & Hd0 & Hsum) end.
  assert (Ht : t = 0) by lia. subst t.
  rewrite bdp_zero in Hsum. rewrite Zlength_nil in Hsum.
  rewrite (bdp_pos i 10) in Hsum by lia.
  unfold repeat_Z. simpl. rewrite app_nil_r.
  replace (k + 1 + 0) with (k + 1) by lia.
  entailer!.
Qed.

Lemma proof_of_p015_string_sequence_entail_wit_5 : p015_string_sequence_entail_wit_5.
Proof.
  pre_process.
  rewrite (repeat_Z_snoc 0 j) by lia.
  rewrite <- app_assoc.
  replace (k + j + 1) with (k + (j + 1)) by lia.
  entailer!.
Qed.

Lemma proof_of_p015_string_sequence_entail_wit_6 : p015_string_sequence_entail_wit_6.
Proof.
  pre_process.
  assert (Hj : j = digits) by lia. subst j.
  Exists (repeat_Z 0 digits).
  entailer!.
  - unfold base_fill_full_state. exists (@nil Z).
    split.
    + unfold base_fill_state.
      rewrite (bdp_pos i 10) by lia.
      rewrite app_nil_r.
      split; [lia | split; [lia | split; [lia | reflexivity]]].
    + rewrite app_nil_r. reflexivity.
  - rewrite Zlength_repeat_Z by lia. reflexivity.
Qed.

Lemma proof_of_p015_string_sequence_entail_wit_7 : p015_string_sequence_entail_wit_7.
Proof.
  pre_process.
  match goal with H : base_fill_full_state i 10 t fill seg_2 |- _ =>
    pose proof H as Hbff;
    unfold base_fill_full_state in H; destruct H as (suffix & Hbfs & Hout) end.
  unfold base_fill_state in Hbfs.
  destruct Hbfs as (Hx & Hf & Hfeq & Happ).
  assert (Hfill1 : 1 <= fill).
  { rewrite Hfeq. rewrite (bdp_pos t 10) by lia. apply Zlength_base_digits_ge1. }
  Exists seg_2.
  replace (fill - 1 + 1) with fill by lia.
  entailer!.
Qed.

Lemma proof_of_p015_string_sequence_entail_wit_8 : p015_string_sequence_entail_wit_8.
Proof.
  pre_process.
  assert (Hq : Z.quot t 10 = t / 10) by (rewrite Zquot.Zquot_Zdiv_pos; lia).
  rewrite Hq.
  assert (Hrem : Z.rem t 10 = t mod 10) by (rewrite Zquot.Zrem_Zmod_pos; lia).
  rewrite Hrem.
  assert (Hval : signed_last_nbits (48 + t mod 10) 8 = 48 + t mod 10).
  { apply signed_last_nbits_id. pose proof (Z.mod_pos_bound t 10 ltac:(lia)). lia. }
  rewrite Hval.
  match goal with H : base_fill_full_state _ _ _ _ _ |- _ =>
    unfold base_fill_full_state in H; destruct H as (suffix & Hbfs & Hout) end.
  unfold base_fill_state in Hbfs.
  destruct Hbfs as (Hx & Hf & Hfeq & Happ).
  pose proof (bdp_len_step t ltac:(lia)) as Hls.
  assert (Hk : k = Zlength (app (sequence_prefix i) (cons 32 nil))).
  { rewrite Zlength_app, Zlength_cons, Zlength_nil. lia. }
  Exists (repeat_Z 0 fill ++ ((48 + t mod 10) :: suffix)).
  rewrite Hout.
  replace (k + fill) with (Zlength (app (sequence_prefix i) (cons 32 nil)) + fill)
    by (rewrite Hk; reflexivity).
  rewrite (replace_Znth_prefix_fill (app (sequence_prefix i) (cons 32 nil)) fill (48 + t mod 10) suffix) by lia.
  entailer!.
  - unfold base_fill_full_state. exists ((48 + t mod 10) :: suffix).
    split.
    + unfold base_fill_state.
      split; [ apply Z.div_pos; lia | split; [lia | split]].
      * lia.
      * rewrite (bdp_step t) in Happ by lia.
        rewrite <- app_assoc in Happ. simpl app in Happ.
        exact Happ.
    + reflexivity.
  - pose proof (f_equal (@Zlength Z) Happ) as HL. rewrite Zlength_app in HL.
    rewrite Zlength_app, Zlength_repeat_Z by lia.
    rewrite Zlength_cons. lia.
Qed.

Lemma proof_of_p015_string_sequence_entail_wit_9 : p015_string_sequence_entail_wit_9.
Proof.
  pre_process.
  unfold sequence_output_bound, sequence_output in *.
  match goal with H : base_fill_full_state _ _ _ _ _ |- _ =>
    unfold base_fill_full_state in H; destruct H as (suffix & Hbfs & Hout) end.
  unfold base_fill_state in Hbfs.
  destruct Hbfs as (Hx & Hf & Hfeq & Happ).
  assert (Ht : t = 0) by lia. subst t.
  rewrite bdp_zero in Hfeq. rewrite Zlength_nil in Hfeq.
  assert (Hfill0 : fill = 0) by lia. subst fill.
  rewrite bdp_zero in Happ. simpl app in Happ.
  unfold repeat_Z in Hout. simpl in Hout. subst seg.
  rewrite <- Happ.
  rewrite <- app_assoc. simpl app.
  pose proof (seqp_step i ltac:(lia)) as Hstep.
  pose proof (seqp_len_step i ltac:(lia)) as Hlstep.
  pose proof (seqp_len_mono (i + 1) (n_pre + 1) ltac:(lia) ltac:(lia)) as Hmono.
  rewrite <- Hstep.
  assert (Hlt : Zlength (sequence_prefix (i + 1)) < cap) by lia.
  replace (k + digits) with (Zlength (sequence_prefix (i + 1))) by lia.
  entailer!.
Qed.

Lemma proof_of_p015_string_sequence_return_wit_1 : p015_string_sequence_return_wit_1.
Proof.
  pre_process.
  match goal with H : k_2 = Zlength (sequence_prefix i) |- _ => rewrite H in * end.
  assert (Hi : i = n_pre + 1) by lia.
  assert (Hspec : problem_15_spec n_pre (sequence_prefix i)).
  { unfold problem_15_spec, sequence_output. rewrite Hi. reflexivity. }
  assert (Hnz : forall kk, 0 <= kk < Zlength (sequence_prefix i) ->
                Znth kk (sequence_prefix i) 0 <> 0).
  { intros kk Hkk. pose proof (seqp_forall_nonzero i) as HF.
    rewrite Forall_forall in HF. apply HF. apply Znth_In_lem. lia. }
  Exists cap_2 (sequence_prefix i) (Zlength (sequence_prefix i)).
  entailer!.
Qed.
