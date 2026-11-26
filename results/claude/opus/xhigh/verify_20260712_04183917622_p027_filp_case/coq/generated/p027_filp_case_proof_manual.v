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
From SimpleC.EE.CAV.verify_20260712_04183917622_p027_filp_case Require Import p027_filp_case_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p027_filp_case.
Local Open Scope sac.

(* ===================================================================== *)
(*  Helper lemmas bridging the Z-level flip_char to the ascii-level      *)
(*  problem_27_spec, plus list/array bookkeeping used by the witnesses.  *)
(* ===================================================================== *)

Lemma length_string_of_list : forall l, String.length (string_of_list l) = length l.
Proof. induction l; simpl; auto. Qed.

Lemma get_string_of_list_nth : forall (l:list Z) (i:nat), (i < length l)%nat ->
  String.get i (string_of_list l) = Some (ascii_of (nth i l 0)).
Proof.
  induction l as [|z rest IH]; intros [|j] H; simpl in H |- *; try lia.
  - reflexivity.
  - apply IH; lia.
Qed.

Lemma get_string_of_list : forall (i:nat) (l:list Z), (i < length l)%nat ->
  String.get i (string_of_list l) = Some (ascii_of (Znth (Z.of_nat i) l 0)).
Proof.
  intros i l H. rewrite (get_string_of_list_nth l i H).
  unfold Znth. rewrite Nat2Z.id. reflexivity.
Qed.

Lemma nat_of_ascii_of_Z : forall x, 0 <= x <= 127 -> nat_of_ascii (ascii_of x) = Z.to_nat x.
Proof. intros x H. unfold ascii_of. apply nat_ascii_embedding. lia. Qed.

Lemma IsLow_iff : forall x, 0 <= x <= 127 -> (IsLow (ascii_of x) <-> 97 <= x <= 122).
Proof.
  intros x H. unfold IsLow. rewrite nat_of_ascii_of_Z by lia.
  replace (nat_of_ascii "a") with 97%nat by (vm_compute; reflexivity).
  replace (nat_of_ascii "z") with 122%nat by (vm_compute; reflexivity).
  split; intros; lia.
Qed.

Lemma IsUp_iff : forall x, 0 <= x <= 127 -> (IsUp (ascii_of x) <-> 65 <= x <= 90).
Proof.
  intros x H. unfold IsUp. rewrite nat_of_ascii_of_Z by lia.
  replace (nat_of_ascii "A") with 65%nat by (vm_compute; reflexivity).
  replace (nat_of_ascii "Z") with 90%nat by (vm_compute; reflexivity).
  split; intros; lia.
Qed.

Lemma flip_char_nonzero : forall c, c <> 0 -> flip_char c <> 0.
Proof.
  intros c Hc. unfold flip_char.
  destruct (Z.leb 97 c && Z.leb c 122)%bool eqn:E1.
  - apply andb_true_iff in E1. destruct E1 as [A B].
    apply Z.leb_le in A. apply Z.leb_le in B. lia.
  - destruct (Z.leb 65 c && Z.leb c 90)%bool eqn:E2.
    + apply andb_true_iff in E2. destruct E2 as [A B].
      apply Z.leb_le in A. apply Z.leb_le in B. lia.
    + exact Hc.
Qed.

Lemma flip_spec_pointwise : forall l ol,
  char_range l ->
  Zlength ol = Zlength l ->
  (forall k, 0 <= k < Zlength l -> Znth k ol 0 = flip_char (Znth k l 0)) ->
  problem_27_spec l ol.
Proof.
  intros l ol Hrange Hlen Hpt.
  assert (Hlenn : length ol = length l).
  { apply Nat2Z.inj. rewrite <- !Zlength_correct. lia. }
  unfold problem_27_spec. split.
  { rewrite !length_string_of_list. symmetry. exact Hlenn. }
  intros i c Hi Hget.
  rewrite length_string_of_list in Hi.
  rewrite (get_string_of_list i l Hi) in Hget.
  injection Hget as Hget. subst c.
  assert (Hidx : 0 <= Z.of_nat i < Zlength l) by (rewrite Zlength_correct; lia).
  pose proof (Hrange (Z.of_nat i) Hidx) as Hx.
  set (x := Znth (Z.of_nat i) l 0) in *.
  assert (Hiol : (i < length ol)%nat) by (rewrite Hlenn; exact Hi).
  rewrite (get_string_of_list i ol Hiol).
  assert (Holx : Znth (Z.of_nat i) ol 0 = flip_char x) by (apply Hpt; exact Hidx).
  rewrite Holx.
  split; [| split].
  - (* IsLow -> Upper *)
    intros Hlow.
    assert (Hlow' : 97 <= x <= 122) by (apply (IsLow_iff x); [lia | exact Hlow]).
    assert (Hf : flip_char x = x - 32).
    { unfold flip_char.
      replace (Z.leb 97 x && Z.leb x 122)%bool with true
        by (symmetry; apply andb_true_iff; split; apply Z.leb_le; lia).
      reflexivity. }
    assert (Hu : Upper (ascii_of x) = ascii_of_nat (Z.to_nat x - 32)).
    { unfold Upper. rewrite nat_of_ascii_of_Z by lia.
      replace (nat_of_ascii "a") with 97%nat by (vm_compute; reflexivity).
      replace (nat_of_ascii "z") with 122%nat by (vm_compute; reflexivity).
      replace (Nat.leb 97 (Z.to_nat x) && Nat.leb (Z.to_nat x) 122)%bool with true
        by (symmetry; apply andb_true_iff; split; apply Nat.leb_le; lia).
      reflexivity. }
    f_equal. rewrite Hf, Hu. unfold ascii_of. f_equal. lia.
  - (* IsUp -> Lower *)
    intros Hup.
    assert (Hup' : 65 <= x <= 90) by (apply (IsUp_iff x); [lia | exact Hup]).
    assert (Hf : flip_char x = x + 32).
    { unfold flip_char.
      replace (Z.leb 97 x && Z.leb x 122)%bool with false
        by (symmetry; apply andb_false_iff; left; apply Z.leb_gt; lia).
      replace (Z.leb 65 x && Z.leb x 90)%bool with true
        by (symmetry; apply andb_true_iff; split; apply Z.leb_le; lia).
      reflexivity. }
    assert (Hl : Lower (ascii_of x) = ascii_of_nat (Z.to_nat x + 32)).
    { unfold Lower. rewrite nat_of_ascii_of_Z by lia.
      replace (nat_of_ascii "A") with 65%nat by (vm_compute; reflexivity).
      replace (nat_of_ascii "Z") with 90%nat by (vm_compute; reflexivity).
      replace (Nat.leb 65 (Z.to_nat x) && Nat.leb (Z.to_nat x) 90)%bool with true
        by (symmetry; apply andb_true_iff; split; apply Nat.leb_le; lia).
      reflexivity. }
    f_equal. rewrite Hf, Hl. unfold ascii_of. f_equal. lia.
  - (* neither IsLow nor IsUp -> identity *)
    intros [Hnl Hnu].
    rewrite IsLow_iff in Hnl by lia.
    rewrite IsUp_iff in Hnu by lia.
    assert (Hf : flip_char x = x).
    { unfold flip_char.
      replace (Z.leb 97 x && Z.leb x 122)%bool with false.
      2:{ symmetry. apply andb_false_iff. destruct (Z_lt_le_dec x 97) as [?|?].
          - left. apply Z.leb_gt. lia.
          - right. apply Z.leb_gt. lia. }
      replace (Z.leb 65 x && Z.leb x 90)%bool with false.
      2:{ symmetry. apply andb_false_iff. destruct (Z_lt_le_dec x 65) as [?|?].
          - left. apply Z.leb_gt. lia.
          - right. apply Z.leb_gt. lia. }
      reflexivity. }
    f_equal. rewrite Hf. reflexivity.
Qed.

(* ---- branch value helpers ---- *)
Lemma flip_upper : forall c, 97 <= c <= 122 -> flip_char c = c - 32.
Proof.
  intros c H. unfold flip_char.
  replace (Z.leb 97 c && Z.leb c 122)%bool with true
    by (symmetry; apply andb_true_iff; split; apply Z.leb_le; lia).
  reflexivity.
Qed.

Lemma flip_lower : forall c, 65 <= c <= 90 -> flip_char c = c + 32.
Proof.
  intros c H. unfold flip_char.
  replace (Z.leb 97 c && Z.leb c 122)%bool with false
    by (symmetry; apply andb_false_iff; left; apply Z.leb_gt; lia).
  replace (Z.leb 65 c && Z.leb c 90)%bool with true
    by (symmetry; apply andb_true_iff; split; apply Z.leb_le; lia).
  reflexivity.
Qed.

Lemma flip_id : forall c, ~(97 <= c <= 122) -> ~(65 <= c <= 90) -> flip_char c = c.
Proof.
  intros c H1 H2. unfold flip_char.
  replace (Z.leb 97 c && Z.leb c 122)%bool with false.
  2:{ symmetry. apply andb_false_iff. destruct (Z_lt_le_dec c 97);
      [left; apply Z.leb_gt; lia | right; apply Z.leb_gt; lia]. }
  replace (Z.leb 65 c && Z.leb c 90)%bool with false.
  2:{ symmetry. apply andb_false_iff. destruct (Z_lt_le_dec c 65);
      [left; apply Z.leb_gt; lia | right; apply Z.leb_gt; lia]. }
  reflexivity.
Qed.

Lemma slnb8_id : forall c, 0 <= c <= 127 -> signed_last_nbits c 8 = c.
Proof.
  intros c H. apply signed_last_nbits_eq; [lia|].
  replace (2 ^ (8 - 1)) with 128 by (vm_compute; reflexivity). lia.
Qed.

Lemma pointwise_extend : forall (l pl_2 : list Z) (i : Z) (wv : Z),
  Zlength pl_2 = i ->
  0 <= i ->
  wv = flip_char (Znth i l 0) ->
  (forall k, 0 <= k < i -> Znth k pl_2 0 = flip_char (Znth k l 0)) ->
  (forall k, 0 <= k < i + 1 -> Znth k (app pl_2 (cons wv nil)) 0 = flip_char (Znth k l 0)).
Proof.
  intros l pl_2 i wv Hlen Hi Hwv Hpt k Hk.
  destruct (Z.lt_ge_cases k i) as [Hlt | Hge].
  - rewrite app_Znth1 by lia. apply Hpt. lia.
  - assert (k = i) by lia. subst k.
    rewrite app_Znth2 by lia. rewrite Hlen.
    replace (i - i) with 0 by lia. unfold Znth. simpl. exact Hwv.
Qed.

Ltac step_pures :=
  split_pures;
  [ dump_pre_spatial; lia
  | dump_pre_spatial; lia
  | dump_pre_spatial; assumption
  | dump_pre_spatial; assumption
  | dump_pre_spatial; assumption
  | dump_pre_spatial; rewrite Zlength_app, Zlength_cons, Zlength_nil; lia
  | dump_pre_spatial ].

(* ===================================================================== *)
(*  Manual verification conditions                                       *)
(* ===================================================================== *)

Lemma proof_of_p027_filp_case_entail_wit_1 : p027_filp_case_entail_wit_1.
Proof.
  pre_process.
  subst retval_2.
  Exists (@nil Z).
  sep_apply CharArray.undef_full_to_undef_seg.
  rewrite (CharArray.full_empty retval 0).
  split_pure_spatial.
  - entailer!.
  - split_pures; dump_pre_spatial;
    first [ assumption | (intros ? ?; lia) | reflexivity | lia ].
Qed.

Lemma proof_of_p027_filp_case_entail_wit_2_1 : p027_filp_case_entail_wit_2_1.
Proof.
  pre_process.
  assert (Hdeq : Znth i l 0 = Znth i (app l (cons 0 nil)) 0)
    by (symmetry; apply app_Znth1; lia).
  set (d0 := Znth i (app l (cons 0 nil)) 0) in *.
  assert (Hwv : d0 = flip_char (Znth i l 0))
    by (rewrite Hdeq; rewrite (flip_id d0 ltac:(lia) ltac:(lia)); reflexivity).
  Exists (app pl_2 (cons d0 nil)).
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (i + 1) (app pl_2 (cons d0 nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - step_pures. apply (pointwise_extend l pl_2 i d0); [assumption | lia | exact Hwv | assumption].
Qed.

Lemma proof_of_p027_filp_case_entail_wit_2_2 : p027_filp_case_entail_wit_2_2.
Proof.
  pre_process.
  assert (Hdeq : Znth i l 0 = Znth i (app l (cons 0 nil)) 0)
    by (symmetry; apply app_Znth1; lia).
  set (d0 := Znth i (app l (cons 0 nil)) 0) in *.
  assert (Hcr : char_range l) by assumption. unfold char_range in Hcr.
  assert (Hr : 0 <= d0 <= 127) by (rewrite <- Hdeq; apply Hcr; lia).
  assert (Hwv : signed_last_nbits d0 8 = flip_char (Znth i l 0)).
  { rewrite slnb8_id by lia. rewrite Hdeq.
    rewrite (flip_id d0 ltac:(lia) ltac:(lia)); reflexivity. }
  Exists (app pl_2 (cons (signed_last_nbits d0 8) nil)).
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (i + 1) (app pl_2 (cons (signed_last_nbits d0 8) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - step_pures. apply (pointwise_extend l pl_2 i (signed_last_nbits d0 8)); [assumption | lia | exact Hwv | assumption].
Qed.

Lemma proof_of_p027_filp_case_entail_wit_2_3 : p027_filp_case_entail_wit_2_3.
Proof.
  pre_process.
  assert (Hdeq : Znth i l 0 = Znth i (app l (cons 0 nil)) 0)
    by (symmetry; apply app_Znth1; lia).
  set (d0 := Znth i (app l (cons 0 nil)) 0) in *.
  assert (Hcr : char_range l) by assumption. unfold char_range in Hcr.
  assert (Hr : 0 <= d0 <= 127) by (rewrite <- Hdeq; apply Hcr; lia).
  assert (Hwv : signed_last_nbits d0 8 = flip_char (Znth i l 0)).
  { rewrite slnb8_id by lia. rewrite Hdeq.
    rewrite (flip_id d0 ltac:(lia) ltac:(lia)); reflexivity. }
  Exists (app pl_2 (cons (signed_last_nbits d0 8) nil)).
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (i + 1) (app pl_2 (cons (signed_last_nbits d0 8) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - step_pures. apply (pointwise_extend l pl_2 i (signed_last_nbits d0 8)); [assumption | lia | exact Hwv | assumption].
Qed.

Lemma proof_of_p027_filp_case_entail_wit_2_4 : p027_filp_case_entail_wit_2_4.
Proof.
  pre_process.
  assert (Hdeq : Znth i l 0 = Znth i (app l (cons 0 nil)) 0)
    by (symmetry; apply app_Znth1; lia).
  set (d0 := Znth i (app l (cons 0 nil)) 0) in *.
  assert (Hwv : d0 + 32 = flip_char (Znth i l 0))
    by (rewrite Hdeq; rewrite (flip_lower d0 ltac:(lia)); reflexivity).
  Exists (app pl_2 (cons (d0 + 32) nil)).
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (i + 1) (app pl_2 (cons (d0 + 32) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - step_pures. apply (pointwise_extend l pl_2 i (d0 + 32)); [assumption | lia | exact Hwv | assumption].
Qed.

Lemma proof_of_p027_filp_case_entail_wit_2_5 : p027_filp_case_entail_wit_2_5.
Proof.
  pre_process.
  assert (Hdeq : Znth i l 0 = Znth i (app l (cons 0 nil)) 0)
    by (symmetry; apply app_Znth1; lia).
  set (d0 := Znth i (app l (cons 0 nil)) 0) in *.
  assert (Hwv : d0 - 32 = flip_char (Znth i l 0))
    by (rewrite Hdeq; rewrite (flip_upper d0 ltac:(lia)); reflexivity).
  Exists (app pl_2 (cons (d0 - 32) nil)).
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (i + 1) (app pl_2 (cons (d0 - 32) nil))).
    cancel (CharArray.undef_seg out (i + 1) (len + 1)).
  - step_pures. apply (pointwise_extend l pl_2 i (d0 - 32)); [assumption | lia | exact Hwv | assumption].
Qed.

Lemma proof_of_p027_filp_case_return_wit_1 : p027_filp_case_return_wit_1.
Proof.
  pre_process.
  assert (Hilen : i = len) by lia.
  assert (Hnz : forall k, 0 <= k < len -> Znth k l 0 <> 0) by assumption.
  assert (Hzl : Zlength l = len) by assumption.
  assert (Hpllen : Zlength pl = len).
  { match goal with H : Zlength pl = i |- _ => rewrite H; lia end. }
  assert (Hpt : forall k, 0 <= k < len -> Znth k pl 0 = flip_char (Znth k l 0)).
  { intros k Hk.
    match goal with H : forall k0, _ -> @eq Z (Znth k0 pl 0) _ |- _ => apply H end.
    lia. }
  rewrite Hilen.
  Exists pl.
  split_pure_spatial.
  - cancel (CharArray.full out (len + 1) (app pl (cons 0 nil))).
    cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
    rewrite (CharArray.undef_seg_empty out (len + 1)).
    apply derivable1_refl.
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. intros k Hk. rewrite (Hpt k Hk). apply flip_char_nonzero. apply Hnz. exact Hk.
    + dump_pre_spatial. exact Hpllen.
    + dump_pre_spatial. apply flip_spec_pointwise.
      * assumption.
      * rewrite Hpllen, Hzl. reflexivity.
      * intros k Hk. apply Hpt. rewrite Hzl in Hk. exact Hk.
Qed.
