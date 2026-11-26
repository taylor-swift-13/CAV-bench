Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Lia.
From AUXLib Require Import ListLib.
Require Import p067_fruit_distribution.

Local Open Scope Z_scope.
Local Open Scope list.

Fixpoint fruit_scan (st : Z * Z * Z) (l : list Z) : Z * Z * Z :=
  match l with
  | nil => st
  | c :: l' => fruit_scan (fruit_step st c) l'
  end.

Lemma Znth_app_l_0 : forall (l : list Z) (i : Z),
  0 <= i < Zlength l -> Znth i (l ++ 0 :: nil) 0 = Znth i l 0.
Proof.
  intros. rewrite app_Znth1; lia.
Qed.

Lemma fruit_state_after_nat_S :
  forall (k : nat) (l : list Z),
    fruit_state_after_nat (S k) l = fruit_step (fruit_state_after_nat k l) (Znth (Z.of_nat k) l 0).
Proof.
  reflexivity.
Qed.

Lemma Znth_S : forall (k : nat) (a : Z) (l : list Z) (d : Z),
  Znth (Z.of_nat (S k)) (a :: l) d = Znth (Z.of_nat k) l d.
Proof.
  intros. unfold Znth. rewrite Nat2Z.inj_succ. rewrite Z2Nat.inj_succ by lia. reflexivity.
Qed.

Lemma fruit_scan_step_firstn :
  forall (k : nat) (l : list Z) (st : Z * Z * Z),
    (k < length l)%nat ->
    fruit_scan st (firstn (S k) l) = fruit_step (fruit_scan st (firstn k l)) (Znth (Z.of_nat k) l 0).
Proof.
  induction k; intros; destruct l as [|c l']; simpl in *; try lia.
  - reflexivity.
  - change (Z.pos (Pos.of_succ_nat k)) with (Z.of_nat (S k)).
    rewrite Znth_S. rewrite IHk by (simpl; lia). reflexivity.
Qed.

Lemma fruit_state_after_nat_firstn :
  forall (k : nat) (l : list Z),
    (k <= length l)%nat ->
    fruit_state_after_nat k l = fruit_scan (-1, -1, -1) (firstn k l).
Proof.
  induction k; intros; simpl. unfold digit_value in *.
  - reflexivity.
  - destruct l as [|c l']; simpl in *; try lia.
    rewrite -> IHk by (simpl; lia).
    rewrite <- fruit_scan_step_firstn by (simpl; lia).
    reflexivity.
Qed.

Lemma fruit_prefix_step :
  forall (i : Z) (l : list Z),
    0 <= i < Zlength l ->
    fruit_num1_prefix (i + 1) l =
      (let '(num1, _, _) := fruit_step (fruit_state_after_nat (Z.to_nat i) l) (Znth i l 0) in num1) /\
    fruit_num2_prefix (i + 1) l =
      (let '(_, num2, _) := fruit_step (fruit_state_after_nat (Z.to_nat i) l) (Znth i l 0) in num2) /\
    fruit_cur_prefix (i + 1) l =
      (let '(_, _, cur) := fruit_step (fruit_state_after_nat (Z.to_nat i) l) (Znth i l 0) in cur).
Proof.
  intros. unfold fruit_num1_prefix, fruit_num2_prefix, fruit_cur_prefix.
  assert (Hn: Z.to_nat (i + 1) = S (Z.to_nat i)) by (rewrite Z2Nat.inj_add by lia; simpl; lia).
  assert (Hi: Z.of_nat (Z.to_nat i) = i) by (apply Z2Nat.id; lia).
  rewrite Hn, fruit_state_after_nat_S, Hi.
  repeat split; reflexivity.
Qed.

Lemma fruit_prefix_full :
  forall (l : list Z),
    fruit_num1_prefix (Zlength l) l = (let '(num1, _, _) := fruit_scan (-1, -1, -1) l in num1) /\
    fruit_num2_prefix (Zlength l) l = (let '(_, num2, _) := fruit_scan (-1, -1, -1) l in num2) /\
    fruit_cur_prefix (Zlength l) l = (let '(_, _, cur) := fruit_scan (-1, -1, -1) l in cur).
Proof.
  intros. unfold fruit_num1_prefix, fruit_num2_prefix, fruit_cur_prefix.
  rewrite Zlength_correct.
  rewrite fruit_state_after_nat_firstn by lia.
  rewrite firstn_all2. 2: lia.
  repeat split; reflexivity.
Qed.

(* ----- properties of fruit_scan ----- *)

Lemma fruit_scan_app :
  forall (st : Z * Z * Z) (l1 l2 : list Z),
    fruit_scan st (l1 ++ l2) = fruit_scan (fruit_scan st l1) l2.
Proof.
  intros st l1 l2. revert st l2.
  induction l1; intros st' l2'; simpl. unfold digit_value in *.
  - reflexivity.
  - rewrite IHl1. reflexivity.
Qed.

Lemma parse_digits_z_aux_nonneg :
  forall (l : list Z) (acc : Z),
    0 <= acc -> all_digits_z l -> 0 <= parse_digits_z_aux l acc.
Proof.
  induction l; simpl; intros acc Hacc Hd.
  - lia.
  - assert (Ha: is_digit a) by (apply Hd; left; reflexivity).
    unfold is_digit in Ha.
    unfold digit_value in *; apply IHl; [| intros c Hc; apply Hd; right; auto].
    lia.
Qed.

Lemma parse_digits_nonneg : forall (l : list Z), all_digits_z l -> 0 <= parse_digits l.
Proof.
  intros. apply parse_digits_z_aux_nonneg; [lia | auto].
Qed.

Lemma fruit_scan_digits_cur :
  forall (num1 num2 cur : Z) (ds : list Z),
    0 <= cur -> all_digits_z ds ->
    fruit_scan (num1, num2, cur) ds = (num1, num2, parse_digits_z_aux ds cur).
Proof.
  intros num1 num2 cur ds Hcur Hd.
  revert cur Hcur Hd.
  induction ds as [|a ds IH]; intros cur Hcur Hd.
  - simpl. reflexivity.
  - simpl.
    assert (Ha: is_digit a) by (apply Hd; left; reflexivity).
    unfold is_digit in Ha.
    unfold digit_value in *.
    assert (Hcur': 0 <= cur * 10 + (a - 48)) by lia.
    assert (Hd': all_digits_z ds) by (intros c0 Hc; apply Hd; right; auto).
    assert (Hdigit: (48 <=? a) && (a <=? 57) = true)
      by (apply andb_true_intro; split; apply Z.leb_le; lia).
    assert (Hcurpos: cur <? 0 = false) by (apply Z.ltb_ge; lia).
    rewrite Hdigit, Hcurpos.
    simpl.
    apply IH; auto.
Qed.

Lemma fruit_scan_digits :
  forall (num1 num2 : Z) (d : Z) (ds : list Z),
    is_digit d -> all_digits_z ds ->
    fruit_scan (num1, num2, -1) (d :: ds) = (num1, num2, parse_digits (d :: ds)).
Proof.
  intros num1 num2 d ds Hd Hds. simpl. unfold digit_value in *.
  assert (Hdigit: (48 <=? d) && (d <=? 57) = true).
  { apply andb_true_intro; split; apply Z.leb_le; unfold is_digit in Hd; lia. }
  rewrite Hdigit. simpl.
  assert (Hdv: 0 <= d - 48) by (unfold is_digit in Hd; lia).
  pose proof (fruit_scan_digits_cur num1 num2 (d - 48) ds Hdv Hds) as Htmp.
  rewrite Htmp. reflexivity.
Qed.

Lemma fruit_apples_and_nondigit :
  forall (c : Z), In c fruit_apples_and -> ~ is_digit c.
Proof.
  intros c Hc. unfold fruit_apples_and in Hc. simpl in Hc.
  repeat (destruct Hc as [Hc | Hc]; [subst c; unfold is_digit; lia |]).
  destruct Hc.
Qed.

Lemma fruit_oranges_nondigit :
  forall (c : Z), In c fruit_oranges -> ~ is_digit c.
Proof.
  intros c Hc. unfold fruit_oranges in Hc. simpl in Hc.
  repeat (destruct Hc as [Hc | Hc]; [subst c; unfold is_digit; lia |]).
  destruct Hc.
Qed.

Lemma fruit_apples_and_nonempty : fruit_apples_and <> nil.
Proof. discriminate. Qed.

Lemma fruit_oranges_nonempty : fruit_oranges <> nil.
Proof. discriminate. Qed.

Lemma not_digit_andb_false :
  forall (c : Z), ~ is_digit c -> (48 <=? c) && (c <=? 57) = false.
Proof.
  intros c H. apply Bool.andb_false_iff.
  destruct (Z_le_dec 48 c) as [H48 | H48];
  destruct (Z_le_dec c 57) as [H57 | H57];
    [ exfalso; apply H; unfold is_digit; lia
    | right; apply Z.leb_gt; lia
    | left; apply Z.leb_gt; lia
    | left; apply Z.leb_gt; lia ].
Qed.

Lemma fruit_step_nondigit_negcur :
  forall (n1 n2 cur c : Z),
    ~ is_digit c -> cur < 0 -> fruit_step (n1, n2, cur) c = (n1, n2, cur).
Proof.
  intros. unfold fruit_step.
  rewrite not_digit_andb_false by auto.
  assert (Z.leb 0 cur = false) by (apply Z.leb_gt; lia).
  rewrite H1. reflexivity.
Qed.

Lemma fruit_step_nondigit_commit :
  forall (n1 n2 cur c : Z),
    ~ is_digit c -> 0 <= cur ->
    fruit_step (n1, n2, cur) c =
      ((if Z.ltb n1 0 then cur else n1),
       (if Z.ltb n1 0 then n2 else (if Z.ltb n2 0 then cur else n2)),
       -1).
Proof.
  intros. unfold fruit_step.
  rewrite not_digit_andb_false by auto.
  assert (Z.leb 0 cur = true) by (apply Z.leb_le; lia).
  rewrite H1. reflexivity.
Qed.

Lemma fruit_scan_nondigit_skip :
  forall (st : Z * Z * Z) (l : list Z),
    (forall c, In c l -> ~ is_digit c) -> snd st < 0 ->
    fruit_scan st l = st.
Proof.
  intros st l Hn Hcur.
  revert Hn.
  induction l as [|a l IH]; intros Hn.
  - reflexivity.
  - simpl.
    assert (Ha: ~ is_digit a) by (apply Hn; left; reflexivity).
    destruct st as [[n1 n2] cur].
    simpl in Hcur.
    rewrite fruit_step_nondigit_negcur by auto.
    apply IH. intros c0 Hc. apply Hn. right. auto.
Qed.

Lemma fruit_scan_nondigit_commit1 :
  forall (c : Z) (l : list Z),
    0 <= c -> (forall x, In x l -> ~ is_digit x) -> l <> nil ->
    fruit_scan (-1, -1, c) l = (c, -1, -1).
Proof.
  intros c l Hc Hn Hne. destruct l as [|x l']; [exfalso; apply Hne; reflexivity | simpl].
  assert (Hx: ~ is_digit x) by (apply Hn; left; reflexivity).
  assert (Hdigit: (48 <=? x) && (x <=? 57) = false) by (apply not_digit_andb_false; auto).
  assert (Hcpos: 0 <=? c = true) by (apply Z.leb_le; auto).
  rewrite Hdigit, Hcpos. simpl.
  apply fruit_scan_nondigit_skip.
  - intros c0 Hc0. apply Hn. right. auto.
  - simpl. lia.
Qed.

Lemma fruit_scan_nondigit_commit2 :
  forall (n1 c : Z) (l : list Z),
    0 <= n1 -> 0 <= c -> (forall x, In x l -> ~ is_digit x) -> l <> nil ->
    fruit_scan (n1, -1, c) l = (n1, c, -1).
Proof.
  intros n1 c l Hn1 Hc Hn Hne. destruct l as [|x l']; [exfalso; apply Hne; reflexivity | simpl].
  assert (Hx: ~ is_digit x) by (apply Hn; left; reflexivity).
  assert (Hdigit: (48 <=? x) && (x <=? 57) = false) by (apply not_digit_andb_false; auto).
  assert (Hcpos: 0 <=? c = true) by (apply Z.leb_le; auto).
  assert (Hn1neg: n1 <? 0 = false) by (apply Z.ltb_ge; lia).
  rewrite Hdigit, Hcpos.
  unfold fruit_commit_num1, fruit_commit_num2 in *.
  rewrite Hn1neg. simpl.
  apply fruit_scan_nondigit_skip.
  - intros c0 Hc0. apply Hn. right. auto.
  - simpl. lia.
Qed.

Theorem fruit_scan_correct :
  forall (s_apples s_oranges : list Z),
    s_apples <> nil -> s_oranges <> nil ->
    all_digits_z s_apples -> all_digits_z s_oranges ->
    let l := s_apples ++ fruit_apples_and ++ s_oranges ++ fruit_oranges in
    fruit_scan (-1, -1, -1) l = (parse_digits s_apples, parse_digits s_oranges, -1).
Proof.
  intros. unfold l.
  rewrite fruit_scan_app, fruit_scan_app, fruit_scan_app.
  destruct s_apples as [|a apples']; [contradiction H; reflexivity |].
  assert (Ha: is_digit a) by (apply H1; left; reflexivity).
  assert (Hap: all_digits_z apples') by (intros c0 Hc; apply H1; right; auto).
  rewrite fruit_scan_digits by (auto using Ha, Hap).
  rewrite fruit_scan_nondigit_commit1 by (auto using fruit_apples_and_nondigit, fruit_apples_and_nonempty, parse_digits_nonneg).
  destruct s_oranges as [|b oranges']; [contradiction H0; reflexivity |].
  assert (Hb: is_digit b) by (apply H2; left; reflexivity).
  assert (Hor: all_digits_z oranges') by (intros c0 Hc; apply H2; right; auto).
  rewrite fruit_scan_digits by (auto using Hb, Hor).
  rewrite fruit_scan_nondigit_commit2 by (auto using fruit_oranges_nondigit, fruit_oranges_nonempty, parse_digits_nonneg).
  reflexivity.
Qed.

Lemma fruit_final_nums_correct :
  forall (s_apples s_oranges : list Z),
    s_apples <> nil -> s_oranges <> nil ->
    all_digits_z s_apples -> all_digits_z s_oranges ->
    let l := s_apples ++ fruit_apples_and ++ s_oranges ++ fruit_oranges in
    fruit_num1_prefix (Zlength l) l = parse_digits s_apples /\
    fruit_num2_prefix (Zlength l) l = parse_digits s_oranges /\
    fruit_cur_prefix (Zlength l) l = -1.
Proof.
  intros. unfold l.
  destruct (fruit_prefix_full (s_apples ++ fruit_apples_and ++ s_oranges ++ fruit_oranges))
    as [Hn1 [Hn2 Hcur]].
  rewrite Hn1, Hn2, Hcur.
  rewrite fruit_scan_correct by auto.
  repeat split; auto.
Qed.

Lemma fruit_final_num1_correct :
  forall (s_apples s_oranges : list Z),
    s_apples <> nil -> s_oranges <> nil ->
    all_digits_z s_apples -> all_digits_z s_oranges ->
    let l := s_apples ++ fruit_apples_and ++ s_oranges ++ fruit_oranges in
    fruit_final_num1 l = parse_digits s_apples.
Proof.
  intros. unfold l in *. unfold fruit_final_num1, fruit_flush_num1, fruit_commit_num1.
  destruct (fruit_final_nums_correct s_apples s_oranges H H0 H1 H2) as [Hn1 [Hn2 Hcur]].
  rewrite Hn1, Hcur.
  assert (Z.ltb (parse_digits s_apples) 0 = false).
  { apply Z.ltb_ge. apply parse_digits_nonneg; auto. }
  Show. rewrite H3. Show. simpl. Show. auto. Show.
Qed.

Lemma fruit_final_num2_correct :
  forall (s_apples s_oranges : list Z),
    s_apples <> nil -> s_oranges <> nil ->
    all_digits_z s_apples -> all_digits_z s_oranges ->
    let l := s_apples ++ fruit_apples_and ++ s_oranges ++ fruit_oranges in
    fruit_final_num2 l = parse_digits s_oranges.
Proof.
  intros. unfold l in *. unfold fruit_final_num2, fruit_flush_num2, fruit_commit_num2.
  destruct (fruit_final_nums_correct s_apples s_oranges H H0 H1 H2) as [Hn1 [Hn2 Hcur]].
  rewrite Hn1, Hn2, Hcur.
  assert (Z.ltb (parse_digits s_oranges) 0 = false).
  { apply Z.ltb_ge. apply parse_digits_nonneg; auto. }
  Show. rewrite H3. Show. simpl. Show. auto. Show.
Qed.
