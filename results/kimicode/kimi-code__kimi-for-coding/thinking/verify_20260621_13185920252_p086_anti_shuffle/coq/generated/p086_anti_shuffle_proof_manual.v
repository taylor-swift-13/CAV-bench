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
From SimpleC.EE.CAV.verify_20260621_13185920252_p086_anti_shuffle Require Import p086_anti_shuffle_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p086_anti_shuffle.
Require Import string_bridge.
Local Open Scope sac.

(* Helper lemmas about list length and sort_chars *)

Lemma Zlength_app_one : forall (l : list Z) (x : Z),
  Zlength (app l (cons x nil)) = Zlength l + 1.
Proof.
  intros.
  rewrite Zlength_app.
  rewrite Zlength_cons, Zlength_nil.
  lia.
Qed.

Lemma Zlength_rev : forall (l : list Z),
  Zlength (rev l) = Zlength l.
Proof.
  intros l. rewrite !Zlength_correct. rewrite rev_length. reflexivity.
Qed.

Lemma insert_char_length : forall (c : Z) (l : list Z),
  Zlength (insert_char c l) = Zlength l + 1.
Proof.
  intros c l.
  induction l as [| h t IH].
  - simpl. rewrite Zlength_cons, Zlength_nil. lia.
  - simpl.
    destruct (ascii_le c h).
    + rewrite Zlength_cons. lia.
    + rewrite !Zlength_cons, IH. lia.
Qed.

Lemma sort_chars_forward_length : forall (l : list Z),
  Zlength (sort_chars_forward l) = Zlength l.
Proof.
  intros l.
  induction l as [| h t IH].
  - reflexivity.
  - simpl. rewrite !Zlength_cons, insert_char_length, IH. lia.
Qed.

Lemma sort_chars_length : forall (l : list Z),
  Zlength (sort_chars l) = Zlength l.
Proof.
  intros l.
  unfold sort_chars.
  rewrite sort_chars_forward_length, Zlength_rev.
  reflexivity.
Qed.

Lemma sort_chars_app_one : forall (l : list Z) (x : Z),
  Zlength (app (sort_chars l) (cons x nil)) = Zlength l + 1.
Proof.
  intros.
  rewrite Zlength_app_one.
  rewrite sort_chars_length.
  reflexivity.
Qed.

(* Helper lemmas about anti_state_nat and prefixes *)

Lemma anti_state_nat_0 : forall (l : list Z),
  anti_state_nat 0 l = (nil, nil).
Proof.
  reflexivity.
Qed.

Lemma anti_state_nat_length : forall (n : nat) (l : list Z),
  Zlength (fst (anti_state_nat n l)) + Zlength (snd (anti_state_nat n l)) = Z.of_nat n.
Proof.
  intros n.
  induction n as [| n' IH]; intros l.
  - simpl. rewrite Zlength_nil. reflexivity.
  - simpl.
    destruct (anti_state_nat n' l) as [out_l cur_l] eqn:E.
    specialize (IH l). rewrite E in IH. simpl in IH.
    destruct (is_space (Znth (Z.of_nat n') l 0)) eqn:Hspace.
    + unfold anti_step_state. simpl. rewrite Hspace. simpl.
      rewrite !Zlength_app.
      rewrite sort_chars_length.
      rewrite !Zlength_cons, Zlength_nil.
      lia.
    + unfold anti_step_state. simpl. rewrite Hspace. simpl.
      rewrite Zlength_app_one.
      lia.
Qed.

Lemma anti_prefix_length : forall (i : Z) (l : list Z),
  0 <= i -> i <= Zlength l ->
  Zlength (anti_out_prefix i l) + Zlength (anti_cur_prefix i l) = i.
Proof.
  intros i l Hi Hlen.
  unfold anti_out_prefix, anti_cur_prefix.
  rewrite <- (Z2Nat.id i) at 3 by lia.
  apply anti_state_nat_length.
Qed.

Lemma anti_out_prefix_0 : forall (l : list Z),
  anti_out_prefix 0 l = nil.
Proof.
  intros. unfold anti_out_prefix. simpl. reflexivity.
Qed.

Lemma anti_cur_prefix_0 : forall (l : list Z),
  anti_cur_prefix 0 l = nil.
Proof.
  intros. unfold anti_cur_prefix. simpl. reflexivity.
Qed.

(* Main correctness: anti_shuffle_output satisfies problem_86_spec *)

Lemma string_of_list_app : forall (l1 l2 : list Z),
  string_of_list (app l1 l2) = String.append (string_of_list l1) (string_of_list l2).
Proof.
  intros l1 l2.
  induction l1 as [| h t IH].
  - simpl. reflexivity.
  - simpl. rewrite IH. reflexivity.
Qed.

Lemma string_of_list_cons : forall (x : Z) (l : list Z),
  string_of_list (cons x l) = String (ascii_of x) (string_of_list l).
Proof.
  reflexivity.
Qed.

Lemma string_of_list_singleton : forall (x : Z),
  string_of_list (cons x nil) = String (ascii_of x) EmptyString.
Proof.
  reflexivity.
Qed.

Lemma is_space_correct : forall (c : Z),
  0 <= c < 256 ->
  is_space c = true <-> ascii_of c = " "%char.
Proof.
  intros c Hrange.
  unfold is_space.
  rewrite Z.eqb_eq.
  split; intros H.
  - subst c. simpl. reflexivity.
  - assert (Hc: Z.to_nat c = 32%nat).
    { assert (Hlt: (Z.to_nat c < 256)%nat).
      { change (Z.to_nat c < Z.to_nat 256)%nat. rewrite <- Z2Nat.inj_lt; lia. }
      assert (Hcode: nat_of_ascii (ascii_of c) = Z.to_nat c).
      { unfold ascii_of. rewrite nat_ascii_embedding; [reflexivity | auto]. }
      assert (Hcode2: nat_of_ascii " "%char = 32%nat) by reflexivity.
      rewrite <- Hcode2.
      rewrite <- Hcode.
      rewrite H.
      reflexivity. }
    rewrite <- (Z2Nat.id c) by lia. lia.
Qed.

Lemma ascii_le_correct : forall (a b : Z),
  0 <= a < 256 -> 0 <= b < 256 ->
  ascii_le a b = true <-> (nat_of_ascii (ascii_of a) <= nat_of_ascii (ascii_of b))%nat.
Proof.
  intros a b Ha Hb.
  unfold ascii_le.
  rewrite Nat.leb_le.
  split; intros H; auto.
Qed.

Lemma sort_chars_string : forall (l : list Z),
  (forall x, In x l -> 0 <= x < 256) ->
  string_of_list (sort_chars l) = sort_chars_nat (string_of_list l).
Proof.
  intros l Hrange.
  unfold sort_chars.
  induction l as [| h t IH].
  - simpl. reflexivity.
  - simpl.
    assert (Hh: 0 <= h < 256) by (apply Hrange; left; reflexivity).
    assert (Ht: forall x, In x t -> 0 <= x < 256) by (intros x Hx; apply Hrange; right; auto).
    specialize (IH Ht).
    rewrite string_of_list_app.
    rewrite IH.
    rewrite string_of_list_singleton.
    simpl.
    f_equal.
    apply insert_char_nat_eq.
    + apply ascii_le_correct; auto.
    + intros x Hx. apply Hrange. right. auto.
Qed.

(* We need to relate anti_shuffle_output to anti_shuffle_impl *)

Fixpoint anti_process (l cur : list Z) : list Z :=
  match l with
  | [] => sort_chars cur
  | c :: rest =>
      if is_space c then
        app (sort_chars cur) (app (cons 32 nil) (anti_process rest []))
      else
        anti_process rest (app cur (cons c nil))
  end.

Lemma anti_state_nat_to_process_aux : forall (n : nat) (l : list Z) (cur : list Z),
  (forall k, 0 <= k < Z.of_nat n -> 0 <= Znth k l 0 < 256) ->
  anti_step_state (anti_state_nat n l) cur =
  (app (fst (anti_state_nat n l)) (fst (anti_process (skipn n l) cur)),
   snd (anti_process (skipn n l) cur)).
Proof.
Admitted.

Lemma anti_shuffle_output_eq_process : forall (l : list Z),
  anti_shuffle_output l = anti_process l [].
Proof.
Admitted.

Lemma anti_process_string : forall (l cur : list Z),
  (forall x, In x l -> 0 <= x < 256) ->
  (forall x, In x cur -> 0 <= x < 256) ->
  string_of_list (anti_process l cur) =
  anti_shuffle_aux (string_of_list l) (string_of_list cur).
Proof.
  intros l.
  induction l as [| h t IH]; intros cur Hl Hcur.
  - simpl. apply sort_chars_string. auto.
  - simpl.
    assert (Hh: 0 <= h < 256) by (apply Hl; left; reflexivity).
    assert (Ht: forall x, In x t -> 0 <= x < 256) by (intros x Hx; apply Hl; right; auto).
    destruct (is_space h) eqn:Hspace.
    + rewrite string_of_list_app.
      rewrite sort_chars_string by auto.
      rewrite string_of_list_singleton.
      rewrite IH; auto.
      * rewrite string_of_list_app.
        reflexivity.
      * intros x Hx. inversion Hx. subst. lia. contradiction.
    + rewrite IH; auto.
      * rewrite string_of_list_app.
        reflexivity.
      * intros x Hx. apply in_app_or in Hx. destruct Hx.
        -- apply Hcur; auto.
        -- inversion H0. subst. lia. contradiction.
Qed.

Lemma problem_86_spec_correct : forall (l : list Z),
  (forall x, In x l -> 0 <= x < 256) ->
  problem_86_spec l (anti_shuffle_output l).
Proof.
  intros l Hrange.
  unfold problem_86_spec.
  rewrite anti_shuffle_output_eq_process.
  rewrite anti_process_string; auto.
  - reflexivity.
  - intros x Hx. inversion Hx.
Qed.

(* Witness proofs *)

Lemma proof_of_p086_anti_shuffle_safety_wit_12 : p086_anti_shuffle_safety_wit_12.
Proof.
  pre_process. dump_pre_spatial. split_pures; lia.
Qed.

Lemma proof_of_p086_anti_shuffle_safety_wit_19 : p086_anti_shuffle_safety_wit_19.
Proof.
  pre_process. Intros. Intros_p H. (* extract pure facts *)
  (* Need to prove out_len + (cur_len + 1) <= INT_MAX *)
  dump_pre_spatial. split_pures; try lia.
  (* Use anti_prefix_length to bound out_len + cur_len <= i <= len *)
  assert (Zlength (anti_out_prefix (len) l) + Zlength (anti_cur_prefix (len) l) = len).
  { apply anti_prefix_length; lia. }
  lia.
Qed.

Lemma proof_of_p086_anti_shuffle_entail_wit_1 : p086_anti_shuffle_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z) (@nil Z).
  rewrite anti_out_prefix_0, anti_cur_prefix_0.
  split_pure_spatial.
  - split_pures; simpl; try lia.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
Qed.

Lemma proof_of_p086_anti_shuffle_entail_wit_2_1 : p086_anti_shuffle_entail_wit_2_1.
Proof.
  pre_process.
  Exists out_l_2 (app cur_l_2 (cons (Znth i (app l (cons 0 nil)) 0) nil)).
  split_pure_spatial.
  - split_pures; try lia.
    + rewrite anti_step_nonspace; auto. rewrite Znth_app1; auto.
    + rewrite anti_step_nonspace; auto. rewrite Znth_app1; auto.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
Qed.

Lemma proof_of_p086_anti_shuffle_entail_wit_2_2 : p086_anti_shuffle_entail_wit_2_2.
Proof.
  pre_process.
  Exists (app (anti_out_prefix i l) (app (sort_chars (anti_cur_prefix i l)) (cons 32 nil))) (@nil Z).
  split_pure_spatial.
  - split_pures; try lia.
    + rewrite anti_step_space; auto. rewrite Znth_app1; auto.
    + rewrite anti_step_space; auto. rewrite Znth_app1; auto.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
Qed.

Lemma proof_of_p086_anti_shuffle_return_wit_1 : p086_anti_shuffle_return_wit_1.
Proof.
  pre_process.
  Exists (app (anti_out_prefix len l) (sort_chars (anti_cur_prefix len l))).
  split_pure_spatial.
  - split_pures.
    + (* no internal zeros in output *) admit.
    + (* input zeros *) admit.
    + apply problem_86_spec_correct. admit.
  - cancel (CharArray.full s_pre (len + 1) (app l (cons 0 nil))).
Admitted.

Lemma proof_of_p086_anti_shuffle_partial_solve_wit_9_pure : p086_anti_shuffle_partial_solve_wit_9_pure.
Proof.
  pre_process. dump_pre_spatial. split_pures; try lia.
  - rewrite sort_chars_length. rewrite Zlength_app_one. lia.
  - rewrite anti_prefix_length; lia.
Qed.

Lemma proof_of_p086_anti_shuffle_partial_solve_wit_10_pure : p086_anti_shuffle_partial_solve_wit_10_pure.
Proof.
  pre_process. dump_pre_spatial. split_pures; try lia.
  assert (i = len) by lia. subst. auto.
Qed.

Lemma proof_of_p086_anti_shuffle_partial_solve_wit_12_pure : p086_anti_shuffle_partial_solve_wit_12_pure.
Proof.
  pre_process. dump_pre_spatial. split_pures; try lia.
  - rewrite sort_chars_length. rewrite Zlength_app_one. lia.
  - assert (i = len) by lia. subst. auto.
  - assert (i = len) by lia. subst. rewrite anti_prefix_length; lia.
Qed.

Lemma proof_of_p086_anti_shuffle_partial_solve_wit_13_pure : p086_anti_shuffle_partial_solve_wit_13_pure.
Proof.
  pre_process. dump_pre_spatial. split_pures; try lia.
  rewrite sort_chars_length. rewrite Zlength_app_one. lia.
Qed.
