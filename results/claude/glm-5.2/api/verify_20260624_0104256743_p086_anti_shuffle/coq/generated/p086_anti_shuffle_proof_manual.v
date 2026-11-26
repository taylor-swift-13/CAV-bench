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
From SimpleC.EE.CAV.verify_20260624_0104256743_p086_anti_shuffle Require Import p086_anti_shuffle_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p086_anti_shuffle.
Local Open Scope sac.

(* ===== Helper lemmas ===== *)

Lemma sort_chars_length : forall (l : list Z), Zlength (sort_chars l) = Zlength l.
Proof.
  intros l. unfold sort_chars.
  assert (Hins : forall (c : Z) (l1 : list Z), length (insert_char c l1) = S (length l1)).
  { intros c l1. induction l1 as [|h t IH]; simpl.
    - reflexivity.
    - destruct (ascii_le c h); simpl; f_equal; assumption. }
  assert (Hsf : forall (l1 : list Z), length (sort_chars_forward l1) = length l1).
  { intros l1. induction l1 as [|h t IH]; simpl.
    - reflexivity.
    - rewrite Hins, IH. reflexivity. }
  rewrite !Zlength_correct. rewrite Hsf. rewrite length_rev. reflexivity.
Qed.

Lemma string_of_list_app : forall (l1 l2 : list Z),
  string_of_list (app l1 l2) = string_of_list l1 ++ string_of_list l2.
Proof.
  induction l1 as [|h t IH]; intros; simpl. reflexivity. rewrite IH. reflexivity.
Qed.

Lemma anti_state_nat_step : forall (i : Z) (l : list Z), 0 <= i ->
  anti_state_nat (Z.to_nat (Z.succ i)) l =
  anti_step_state (anti_state_nat (Z.to_nat i) l) (Znth i l 0).
Proof.
  intros i l Hi. rewrite Z2Nat.inj_succ by lia. simpl.
  rewrite Z2Nat.id by lia. reflexivity.
Qed.

Lemma anti_out_prefix_step_nonspace : forall (i : Z) (l : list Z),
  0 <= i -> Znth i l 0 <> 32 ->
  anti_out_prefix (Z.succ i) l = anti_out_prefix i l.
Proof.
  intros i l Hi Hne. unfold anti_out_prefix.
  rewrite anti_state_nat_step by assumption.
  destruct (anti_state_nat (Z.to_nat i) l) as [out_l cur_l] eqn:Hst.
  unfold anti_step_state. destruct (is_space (Znth i l 0)) eqn:E.
  - unfold is_space in E. apply Z.eqb_eq in E. contradiction.
  - reflexivity.
Qed.

Lemma anti_cur_prefix_step_nonspace : forall (i : Z) (l : list Z),
  0 <= i -> Znth i l 0 <> 32 ->
  anti_cur_prefix (Z.succ i) l = app (anti_cur_prefix i l) (Znth i l 0 :: nil).
Proof.
  intros i l Hi Hne. unfold anti_cur_prefix.
  rewrite anti_state_nat_step by assumption.
  destruct (anti_state_nat (Z.to_nat i) l) as [out_l cur_l] eqn:Hst.
  unfold anti_step_state. destruct (is_space (Znth i l 0)) eqn:E.
  - unfold is_space in E. apply Z.eqb_eq in E. contradiction.
  - reflexivity.
Qed.

Lemma anti_out_prefix_step_space : forall (i : Z) (l : list Z),
  0 <= i -> Znth i l 0 = 32 ->
  anti_out_prefix (Z.succ i) l =
  app (anti_out_prefix i l) (app (sort_chars (anti_cur_prefix i l)) (32 :: nil)).
Proof.
  intros i l Hi Heq. unfold anti_out_prefix, anti_cur_prefix.
  rewrite anti_state_nat_step by assumption.
  destruct (anti_state_nat (Z.to_nat i) l) as [out_l cur_l] eqn:Hst.
  unfold anti_step_state. rewrite Heq. unfold is_space.
  rewrite Z.eqb_refl. simpl. reflexivity.
Qed.

Lemma anti_cur_prefix_step_space : forall (i : Z) (l : list Z),
  0 <= i -> Znth i l 0 = 32 ->
  anti_cur_prefix (Z.succ i) l = nil.
Proof.
  intros i l Hi Heq. unfold anti_cur_prefix.
  rewrite anti_state_nat_step by assumption.
  destruct (anti_state_nat (Z.to_nat i) l) as [out_l cur_l] eqn:Hst.
  unfold anti_step_state. rewrite Heq. unfold is_space.
  rewrite Z.eqb_refl. reflexivity.
Qed.

Lemma znth_app_l : forall (l : list Z) (i : Z),
  0 <= i -> i < Zlength l ->
  Znth i (app l (cons 0 nil)) 0 = Znth i l 0.
Proof.
  intros l i Hi Hlt. apply app_Znth1. lia.
Qed.

Lemma ascii_of_neq_space : forall c : Z, 0 <= c < 256 -> c <> 32 ->
  ascii_of c <> " "%char.
Proof.
  intros c [Hc0 Hc256] Hne Heq.
  unfold ascii_of in Heq.
  assert (Hn : (Z.to_nat c < 256)%nat).
  { apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia. lia. }
  assert (Hspace : " "%char = ascii_of_nat 32%nat) by reflexivity.
  rewrite Hspace in Heq.
  pose proof (nat_ascii_embedding (Z.to_nat c) Hn) as Hemb.
  pose proof (nat_ascii_embedding 32%nat ltac:(lia)) as Hemb32.
  rewrite Heq in Hemb.
  rewrite Hemb32 in Hemb.
  apply (f_equal Z.of_nat) in Hemb.
  rewrite Z2Nat.id in Hemb by lia.
  apply Hne. rewrite <- Hemb. reflexivity.
Qed.

Lemma is_space_bool_iff : forall c : Z, 0 <= c < 256 ->
  is_space_bool (ascii_of c) = is_space c.
Proof.
  intros c Hrange. unfold is_space, is_space_bool.
  destruct (Z.eqb c 32) eqn:E.
  - apply Z.eqb_eq in E. subst c.
    assert (Hascii32 : ascii_of 32 = " "%char) by (unfold ascii_of; simpl; reflexivity).
    rewrite Hascii32. cbn. reflexivity.
  - apply Z.eqb_neq in E.
    destruct (ascii_dec (ascii_of c) " "%char) as [Heq | Hne].
    + exfalso. apply (ascii_of_neq_space c Hrange E). exact Heq.
    + reflexivity.
Qed.

(* ===== Sort chars bridge ===== *)

Lemma string_of_list_insert_char : forall (c : Z) (l : list Z),
  string_of_list (insert_char c l) = insert_char_nat (ascii_of c) (string_of_list l).
Proof.
  intros c l. induction l as [|h t IH]; simpl.
  - reflexivity.
  - destruct (ascii_le c h) eqn:E; simpl.
    + unfold ascii_le in E. rewrite E. reflexivity.
    + unfold ascii_le in E. rewrite E. rewrite IH. reflexivity.
Qed.

Lemma string_of_list_sort_chars_forward : forall (l : list Z),
  string_of_list (sort_chars_forward l) = sort_chars_nat (string_of_list l).
Proof.
  intros l. induction l as [|h t IH]; simpl.
  - reflexivity.
  - rewrite string_of_list_insert_char. rewrite IH. reflexivity.
Qed.

Lemma string_of_list_sort_chars : forall (l : list Z),
  string_of_list (sort_chars l) = sort_chars_nat (string_of_list (rev l)).
Proof.
  intros l. unfold sort_chars. rewrite string_of_list_sort_chars_forward.
  reflexivity.
Qed.

(* ===== Anti_shuffle_output = anti_process l [] ===== *)

Lemma anti_state_nat_irrelevant_tail : forall (n : nat) (l1 l2 : list Z),
  (Z.of_nat n <= Zlength l1)%Z ->
  anti_state_nat n (app l1 l2) = anti_state_nat n l1.
Proof.
  induction n as [|n IH]; intros l1 l2 Hlen; simpl.
  - reflexivity.
  - rewrite IH by lia.
    assert (Hlt : (0 <= Z.of_nat n < Zlength l1)%Z) by lia.
    rewrite (app_Znth1 0 l1 l2 (Z.of_nat n) Hlt).
    reflexivity.
Qed.

Lemma anti_shuffle_output_eq_process : forall (l : list Z),
  anti_shuffle_output l = anti_process l nil.
Proof.
  intros l.
  pose (fix F (l0 : list Z) (st : list Z * list Z) {struct l0} : list Z * list Z :=
    match l0 with
    | nil => st
    | c :: rest => F rest (anti_step_state st c)
    end) as F.
  assert (HFapp : forall (l1 l2 : list Z) (st : list Z * list Z),
    F (app l1 l2) st = F l2 (F l1 st)).
  { induction l1 as [|c rest IH]; intros l2 st; simpl.
    - reflexivity.
    - rewrite IH. reflexivity. }
  assert (HFout : forall (l0 : list Z) (out0 cur0 : list Z),
    F l0 (out0, cur0) = (app out0 (fst (F l0 (nil, cur0))), snd (F l0 (nil, cur0)))).
  { induction l0 as [|c rest IH]; intros out0 cur0.
    - cbn [F]. rewrite app_nil_r. reflexivity.
    - cbn [F]. destruct (is_space c) eqn:Esc.
      + assert (Hst1 : anti_step_state (out0, cur0) c = (app out0 (app (sort_chars cur0) (32 :: nil)), nil)).
        { unfold anti_step_state. rewrite Esc. reflexivity. }
        assert (Hst2 : anti_step_state (nil, cur0) c = (app (sort_chars cur0) (32 :: nil), nil)).
        { unfold anti_step_state. rewrite Esc. reflexivity. }
        rewrite Hst1. rewrite Hst2.
        rewrite (IH (app out0 (app (sort_chars cur0) (32 :: nil))) nil).
        rewrite (IH (app (sort_chars cur0) (32 :: nil)) nil).
        destruct (F rest (nil, nil)) as [fo fc].
        simpl. rewrite !app_assoc. reflexivity.
      + assert (Hst1 : anti_step_state (out0, cur0) c = (out0, app cur0 (c :: nil))).
        { unfold anti_step_state. rewrite Esc. reflexivity. }
        assert (Hst2 : anti_step_state (nil, cur0) c = (nil, app cur0 (c :: nil))).
        { unfold anti_step_state. rewrite Esc. reflexivity. }
        rewrite Hst1. rewrite Hst2.
        rewrite (IH out0 (app cur0 (c :: nil))).
        reflexivity. }
  (* F l (nil, nil) = anti_state_nat (length l) l by snoc induction *)
  assert (HFeq : F l (nil, nil) = anti_state_nat (Z.to_nat (Zlength l)) l).
  { remember (rev l) as lr eqn:Hrevl.
    revert l Hrevl.
    induction lr as [|c rest IH]; intros l Hrevl.
    - (* lr = nil => rev l = nil => l = nil *)
      rewrite <- (rev_involutive l). rewrite <- Hrevl. simpl.
      cbn [F]. simpl. reflexivity.
    - (* lr = c :: rest => rev l = c :: rest => l = rev rest ++ [c] *)
      assert (Hl : l = app (rev rest) (c :: nil)).
      { rewrite <- (rev_involutive l). rewrite <- Hrevl.
        simpl. reflexivity. }
      rewrite Hl.
      rewrite HFapp. cbn [F].
      rewrite (IH (rev rest) (eq_sym (rev_involutive rest))).
      (* LHS: anti_step_state (anti_state_nat (Z.to_nat (Zlength (rev rest))) (rev rest)) c *)
      (* RHS: anti_state_nat (Z.to_nat (Zlength (app (rev rest) (c :: nil)))) (app (rev rest) (c :: nil)) *)
      rewrite Zlength_app, Zlength_cons, Zlength_nil.
      replace (Zlength (rev rest) + Z.succ 0) with (Z.succ (Zlength (rev rest))) by lia.
      rewrite Z2Nat.inj_succ by apply Zlength_nonneg.
      cbn [anti_state_nat].
      assert (Hid : Z.of_nat (Z.to_nat (Zlength (rev rest))) = Zlength (rev rest))
        by (apply Z2Nat.id; apply Zlength_nonneg).
      assert (Hle : (Z.of_nat (Z.to_nat (Zlength (rev rest))) <= Zlength (rev rest))%Z)
        by (rewrite Hid; lia).
      rewrite (anti_state_nat_irrelevant_tail _ _ _ Hle).
      rewrite Hid.
      assert (Hz : Znth (Zlength (rev rest)) (app (rev rest) (c :: nil)) 0 = c).
      { rewrite app_Znth2 by lia.
        replace (Zlength (rev rest) - Zlength (rev rest)) with 0 by lia.
        simpl. reflexivity. }
      rewrite Hz. reflexivity. }
  (* anti_process l cur = app (fst (F l (nil, cur))) (sort_chars (snd (F l (nil, cur)))) *)
  assert (HFproc : forall (l0 : list Z) (cur0 : list Z),
    anti_process l0 cur0 = app (fst (F l0 (nil, cur0))) (sort_chars (snd (F l0 (nil, cur0))))).
  { induction l0 as [|c rest IH]; intros cur0.
    - reflexivity.
    - cbn [anti_process]. destruct (is_space c) eqn:Esc.
      + cbn [F].
        assert (Hst : anti_step_state (nil, cur0) c = (app (sort_chars cur0) (32 :: nil), nil)).
        { unfold anti_step_state. rewrite Esc. reflexivity. }
        rewrite Hst. rewrite HFout. cbn [fst snd]. rewrite IH.
        rewrite !app_assoc. reflexivity.
      + cbn [F].
        assert (Hst : anti_step_state (nil, cur0) c = (nil, app cur0 (c :: nil))).
        { unfold anti_step_state. rewrite Esc. reflexivity. }
        rewrite Hst. rewrite HFout. cbn [fst snd]. rewrite IH.
        reflexivity. }
  (* Conclude *)
  rewrite HFproc.
  unfold anti_shuffle_output, anti_out_prefix, anti_cur_prefix.
  rewrite <- !HFeq.
  reflexivity.
Qed.

(* ===== Bridge: string_of_list (anti_process l cur) = anti_shuffle_aux (string_of_list l) (string_of_list (rev cur)) ===== *)

Lemma anti_process_bridge : forall (l : list Z) (cur : list Z),
  ascii_range l ->
  string_of_list (anti_process l cur) =
  anti_shuffle_aux (string_of_list l) (string_of_list (rev cur)).
Proof.
  induction l as [|c rest IH]; intros cur Hascii; simpl.
  - (* l = [] *)
    rewrite string_of_list_sort_chars. reflexivity.
  - (* l = c :: rest *)
    assert (Hcrange : 0 <= c < 256).
    { assert (H0 : (0 <= 0 < Zlength (c :: rest))%Z) by (rewrite Zlength_cons; pose proof (Zlength_nonneg rest); lia).
      specialize (Hascii 0 H0). simpl in Hascii. exact Hascii. }
    rewrite (is_space_bool_iff c Hcrange).
    assert (Hascii_rest : ascii_range rest).
    { unfold ascii_range in *. intros i Hi.
      specialize (Hascii (i + 1)).
      rewrite Zlength_cons in Hascii.
      assert (Hi2 : (0 <= i + 1 < Z.succ (Zlength rest))%Z)
        by (pose proof (Zlength_nonneg rest); lia).
      specialize (Hascii Hi2). simpl in Hascii.
      rewrite Znth_cons in Hascii by lia.
      assert (Hsimp : i + 1 - 1 = i) by lia.
      rewrite Hsimp in Hascii. exact Hascii. }
    destruct (is_space c) eqn:Esc.
    + (* c = 32 *)
      unfold is_space in Esc. apply Z.eqb_eq in Esc. subst c.
      rewrite string_of_list_app. simpl.
      rewrite string_of_list_sort_chars.
      rewrite (IH nil Hascii_rest).
      simpl. reflexivity.
    + (* c <> 32 *)
      rewrite (IH _ Hascii_rest).
      assert (Hrev : rev (app cur (c :: nil)) = c :: rev cur).
      { apply rev_unit. }
      rewrite Hrev. reflexivity.
Qed.

(* ===== Main spec lemma ===== *)

Lemma anti_shuffle_output_spec : forall (l : list Z),
  ascii_range l ->
  string_of_list (anti_shuffle_output l) = anti_shuffle_impl (string_of_list l).
Proof.
  intros l Hascii.
  rewrite anti_shuffle_output_eq_process.
  rewrite (anti_process_bridge l (@nil Z) Hascii).
  simpl. reflexivity.
Qed.

(* Permutation lemmas *)

Lemma Permutation_insert_char : forall (c : Z) (l : list Z),
  Permutation (c :: l) (insert_char c l).
Proof.
  intros c l. induction l as [|h t IH]; simpl.
  - apply Permutation_refl.
  - destruct (ascii_le c h); simpl.
    + apply Permutation_refl.
    + apply Permutation_trans with (h :: c :: t).
      * apply perm_swap.
      * apply perm_skip. exact IH.
Qed.

Lemma Permutation_sort_chars_forward : forall (l : list Z),
  Permutation l (sort_chars_forward l).
Proof.
  induction l as [|h t IH]; simpl.
  - apply Permutation_refl.
  - apply Permutation_trans with (h :: sort_chars_forward t).
    + apply perm_skip. exact IH.
    + apply Permutation_insert_char.
Qed.

Lemma Permutation_sort_chars : forall (l : list Z),
  Permutation l (sort_chars l).
Proof.
  intros l. unfold sort_chars.
  apply Permutation_trans with (rev l).
  - apply Permutation_rev.
  - apply Permutation_sort_chars_forward.
Qed.

Lemma Permutation_anti_process : forall (l cur : list Z),
  Permutation (app l cur) (anti_process l cur).
Proof.
  induction l as [|c rest IH]; intros cur; cbn [anti_process].
  - apply Permutation_sort_chars.
  - destruct (is_space c) eqn:Esc.
    + unfold is_space in Esc. apply Z.eqb_eq in Esc. subst c.
      simpl.
      apply Permutation_trans with (app cur (32 :: anti_process rest nil)).
      * apply Permutation_trans with (app cur (32 :: rest)).
        -- replace (32 :: app rest cur) with (app (32 :: rest) cur) by reflexivity.
           apply Permutation_app_swap.
        -- apply Permutation_app_head. apply perm_skip.
           pose proof (IH nil) as HIH. rewrite app_nil_r in HIH. exact HIH.
      * apply Permutation_app_tail. apply Permutation_sort_chars.
    + simpl.
      apply Permutation_trans with (app (c :: nil) (app rest cur)).
      { simpl. apply Permutation_refl. }
      apply Permutation_trans with (app (app rest cur) (c :: nil)).
      { apply Permutation_app_swap. }
      rewrite <- (app_assoc rest cur (c :: nil)).
      apply IH.
Qed.

Lemma anti_shuffle_output_length : forall (l : list Z),
  Zlength (anti_shuffle_output l) = Zlength l.
Proof.
  intros l. rewrite anti_shuffle_output_eq_process.
  pose proof (Permutation_anti_process l (@nil Z)) as Hperm.
  rewrite app_nil_r in Hperm.
  pose proof (Permutation_length Hperm) as Hlen.
  rewrite !Zlength_correct.
  rewrite <- Hlen. reflexivity.
Qed.

Lemma In_Znth : forall (v : Z) (l : list Z),
  In v l -> exists k, 0 <= k < Zlength l /\ Znth k l 0 = v.
Proof.
  induction l as [|h t IH]; intros Hin.
  - simpl in Hin. contradiction.
  - simpl in Hin. destruct Hin as [Heq | HIn].
    + exists 0. split. lia. split. rewrite Zlength_cons. lia. simpl. subst. reflexivity.
    + destruct (IH HIn) as [k [Hk1 [Hk2 Hk3]]].
      exists (k + 1). split. lia. split. rewrite Zlength_cons. lia.
      simpl. subst. reflexivity.
Qed.

Lemma Znth_In : forall (k : Z) (l : list Z) (v : Z),
  0 <= k < Zlength l -> Znth k l 0 = v -> In v l.
Proof.
  induction k using Z.peano_ind; intros l v [Hk0 Hklt] Hz.
  - simpl. rewrite Zlength_nil in Hklt. lia.
  - destruct l as [|h t]; simpl.
    + rewrite Zlength_nil in Hklt. lia.
    + destruct (Z.eqb k 0) eqn:Hk0eq.
      * apply Z.eqb_eq in Hk0eq. subst k.
        simpl in Hz. subst. left. reflexivity.
      * apply Z.lt_gt in Hk0eq. assert (Hk1 : k - 1 >= 0) by lia.
        assert (Hklt1 : k - 1 < Zlength t).
        { rewrite Zlength_cons in Hklt. lia. }
        specialize (IH t v (conj Hk1 Hklt1)).
        rewrite Znth_cons in Hz by lia.
        assert (Hsimp : k - 1 + 1 = k) by lia.
        rewrite Hsimp in Hz.
        right. exact IH.
Qed.

Lemma anti_shuffle_output_no_zero : forall (l : list Z),
  ascii_range l ->
  (forall (k : Z), 0 <= k < Zlength l -> Znth k l 0 <> 0) ->
  forall (k : Z), 0 <= k < Zlength (anti_shuffle_output l) -> Znth k (anti_shuffle_output l) 0 <> 0.
Proof.
  intros l Hascii Hnozero k Hk.
  rewrite anti_shuffle_output_eq_process.
  rewrite anti_shuffle_output_length in Hk.
  pose proof (Permutation_anti_process l (@nil Z)) as Hperm.
  rewrite app_nil_r in Hperm.
  assert (Hin : In (Znth k (anti_process l nil) 0) (anti_process l nil)).
  { apply Znth_In. split; [lia | exact Hk]. reflexivity. }
  apply Permutation_in in Hin.
  destruct (In_Znth _ _ Hin) as [j [Hj1 [Hj2 Hj3]]].
  rewrite Hj3. apply Hnozero. exact Hj1. exact Hj2.
Qed.

(* ===== Witness proofs ===== *)

Lemma proof_of_p086_anti_shuffle_entail_wit_1 : p086_anti_shuffle_entail_wit_1.
Proof.
  pre_process.
  assert (Haop : anti_out_prefix 0 l = nil).
  { unfold anti_out_prefix. simpl. reflexivity. }
  assert (Hacp : anti_cur_prefix 0 l = nil).
  { unfold anti_cur_prefix. simpl. reflexivity. }
  rewrite Haop. rewrite Hacp.
  sep_apply CharArray.undef_full_to_undef_seg.
  sep_apply CharArray.undef_full_to_undef_seg.
  rewrite (CharArray.full_empty retval_3 0).
  rewrite (CharArray.full_empty retval_2 0).
  split_pure_spatial.
  - cancel (CharArray.undef_seg retval_3 0 (retval + 1)).
    cancel (CharArray.undef_seg retval_2 0 (retval + 1)).
    cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel ((( &("n")) ) # Int |-> retval).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact (Zlength_nil).
    + dump_pre_spatial. exact (Zlength_nil).
Qed.

Lemma proof_of_p086_anti_shuffle_entail_wit_2_1 : p086_anti_shuffle_entail_wit_2_1.
Proof.
  pre_process.
  (* Connect Znth i (app l [0]) 0 = Znth i l 0 *)
  assert (Hz : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
  { apply znth_app_l; assumption. }
  assert (Hne32 : Znth i l 0 <> 32) by (rewrite Hz; assumption).
  assert (Haop : anti_out_prefix (Z.succ i) l = anti_out_prefix i l).
  { apply anti_out_prefix_step_nonspace; assumption. }
  assert (Hacp : anti_cur_prefix (Z.succ i) l = app (anti_cur_prefix i l) (Znth i l 0 :: nil)).
  { apply anti_cur_prefix_step_nonspace; assumption. }
  rewrite Haop. rewrite Hacp. rewrite Hz.
  split_pure_spatial.
  - cancel (CharArray.full cur (cur_len + 1) (app (anti_cur_prefix i l) (cons (Znth i l 0) nil))).
    cancel (CharArray.undef_seg cur (cur_len + 1) cap).
    cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out out_len (anti_out_prefix i l)).
    cancel (CharArray.undef_seg out out_len cap).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. exact Haop.
    + dump_pre_spatial. rewrite Hacp. rewrite Hz. rewrite sort_chars_length.
      assert (Hcl : cur_len = Zlength (anti_cur_prefix i l)) by assumption.
      lia.
Qed.

Lemma proof_of_p086_anti_shuffle_entail_wit_2_2 : p086_anti_shuffle_entail_wit_2_2.
Proof.
  pre_process.
  assert (Hz : Znth i (app l (cons 0 nil)) 0 = Znth i l 0).
  { apply znth_app_l; assumption. }
  assert (Heq32 : Znth i l 0 = 32) by (rewrite Hz; assumption).
  assert (Haop : anti_out_prefix (Z.succ i) l =
    app (anti_out_prefix i l) (app (sort_chars (anti_cur_prefix i l)) (32 :: nil))).
  { apply anti_out_prefix_step_space; assumption. }
  assert (Hacp : anti_cur_prefix (Z.succ i) l = nil).
  { apply anti_cur_prefix_step_space; assumption. }
  rewrite Haop. rewrite Hacp.
  split_pure_spatial.
  - cancel (CharArray.full out ((out_len + cur_len) + 1)
      (app (app (anti_out_prefix i l) (sort_chars (anti_cur_prefix i l))) (cons 32 nil))).
    cancel (CharArray.undef_seg out ((out_len + cur_len) + 1) cap).
    cancel (CharArray.full cur cur_len (sort_chars (anti_cur_prefix i l))).
    cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.undef_seg cur cur_len cap).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      rewrite Haop. rewrite Zlength_app. rewrite sort_chars_length.
      rewrite Zlength_app. simpl. assert (Hcl : cur_len = Zlength (anti_cur_prefix i l)) by assumption.
      lia.
    + dump_pre_spatial. exact Zlength_nil.
Qed.

Lemma proof_of_p086_anti_shuffle_return_wit_1 : p086_anti_shuffle_return_wit_1.
Proof.
  pre_process.
  assert (Hi_len : i = len) by lia.
  Exists (anti_shuffle_output l).
  split_pure_spatial.
  - (* spatial *)
    rewrite Hi_len.
    rewrite anti_shuffle_output_eq_process.
    (* anti_process l nil = anti_out_prefix(len, l) ++ sort_chars(anti_cur_prefix(len, l)) *)
    (* The resource has: full(out, (out_len+cur_len)+1, app(anti_out_prefix(len,l) ++ sort_chars(anti_cur_prefix(len,l)), [0])) *)
    (* Need: full(out, Zlength(anti_shuffle_output l)+1, app(anti_shuffle_output l, [0])) *)
    assert (Hlen : Zlength (anti_shuffle_output l) = out_len + cur_len).
    { rewrite anti_shuffle_output_length.
      assert (Hol : out_len = Zlength (anti_out_prefix i l)) by assumption.
      assert (Hcl : cur_len = Zlength (anti_cur_prefix i l)) by assumption.
      rewrite Hi_len.
      unfold anti_shuffle_output, anti_out_prefix, anti_cur_prefix.
      rewrite <- (Zlength_correct _ l).
      (* Zlength (fst (anti_state_nat (length l) l) ++ sort_chars (snd ...)) *)
      rewrite Zlength_app. rewrite sort_chars_length. lia. }
    rewrite Hlen.
    cancel (CharArray.full out ((out_len + cur_len) + 1) (app (anti_shuffle_output l) (cons 0 nil))).
    cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
  - split_pures.
    + (* no-zero of output *)
      dump_pre_spatial.
      apply anti_shuffle_output_no_zero; assumption.
    + (* no-zero of l *)
      dump_pre_spatial. assumption.
    + (* problem_86_spec *)
      dump_pre_spatial.
      unfold problem_86_spec.
      apply anti_shuffle_output_spec. assumption.
Qed.

Lemma proof_of_p086_anti_shuffle_partial_solve_wit_8_pure : p086_anti_shuffle_partial_solve_wit_8_pure.
Proof.
  pre_process. split_pures.
  - dump_pre_spatial. assumption.
  - dump_pre_spatial. assumption.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. symmetry. assumption.
  - dump_pre_spatial. rewrite sort_chars_length. symmetry. assumption.
Qed.

Lemma proof_of_p086_anti_shuffle_partial_solve_wit_10_pure : p086_anti_shuffle_partial_solve_wit_10_pure.
Proof.
  pre_process. split_pures.
  - dump_pre_spatial. assumption.
  - dump_pre_spatial. assert (Hi : i = len) by lia. rewrite Hi. assumption.
  - dump_pre_spatial. assert (Hi : i = len) by lia. rewrite Hi. assumption.
Qed.

Lemma proof_of_p086_anti_shuffle_partial_solve_wit_11_pure : p086_anti_shuffle_partial_solve_wit_11_pure.
Proof.
  pre_process. split_pures.
  - dump_pre_spatial. assumption.
  - dump_pre_spatial. assumption.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. rewrite sort_chars_length.
    assert (Hi : i = len) by lia. rewrite Hi. assumption.
  - dump_pre_spatial. assert (Hi : i = len) by lia. rewrite Hi. assumption.
  - dump_pre_spatial. assert (Hi : i = len) by lia. rewrite Hi. assumption.
Qed.

Lemma proof_of_p086_anti_shuffle_partial_solve_wit_12_pure : p086_anti_shuffle_partial_solve_wit_12_pure.
Proof.
  pre_process. split_pures.
  - dump_pre_spatial. assumption.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. rewrite sort_chars_length.
    assert (Hi : i = len) by lia. rewrite Hi. assumption.
  - dump_pre_spatial. assumption.
Qed.
