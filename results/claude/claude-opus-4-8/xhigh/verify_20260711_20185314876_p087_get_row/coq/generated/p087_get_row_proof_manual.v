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
From SimpleC.EE.CAV.verify_20260711_20185314876_p087_get_row Require Import p087_get_row_goal.
From SimpleC.EE.CAV.verify_20260711_20185314876_p087_get_row Require Import p087_get_row_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p087_get_row.
Local Open Scope sac.

Import ListNotations.

(* ================= flatten lemmas ================= *)

Lemma flatten_coords_87_app : forall a b,
  flatten_coords_87 (a ++ b) = flatten_coords_87 a ++ flatten_coords_87 b.
Proof.
  induction a as [ |[r c] a IH]; intros; simpl; auto.
  rewrite IH. reflexivity.
Qed.

Lemma Zlength_flatten_coords_87 : forall l,
  Zlength (flatten_coords_87 l) = 2 * Zlength l.
Proof.
  induction l as [ |[r c] l IH].
  - reflexivity.
  - simpl flatten_coords_87. rewrite !Zlength_cons, IH. lia.
Qed.

(* ================= skipn / firstn helpers ================= *)

Lemma skipn_nth_cons : forall {A} (d:A) k (l:list A),
  (k < length l)%nat -> skipn k l = nth k l d :: skipn (S k) l.
Proof.
  induction k; intros l Hk; destruct l; simpl in *; try lia.
  - reflexivity.
  - apply IHk. lia.
Qed.

Lemma skipn_Znth_cons : forall {A} (d:A) (l:list A) n,
  0 <= n < Zlength l -> skipn (Z.to_nat n) l = Znth n l d :: skipn (Z.to_nat (n+1)) l.
Proof.
  intros A d l n H. unfold Znth.
  assert (Hn : (Z.to_nat n < length l)%nat) by (rewrite Zlength_correct in H; lia).
  replace (Z.to_nat (n+1)) with (S (Z.to_nat n)) by lia.
  apply skipn_nth_cons. auto.
Qed.

Lemma sublist0_eq_firstn : forall {A} (l:list A) i,
  sublist 0 i l = firstn (Z.to_nat i) l.
Proof.
  intros. unfold sublist. replace (Z.to_nat 0) with 0%nat by reflexivity.
  rewrite skipn_O. reflexivity.
Qed.

Lemma firstn_snoc_Znth : forall {A} (d:A) (l:list A) i,
  0 <= i < Zlength l ->
  firstn (Z.to_nat (i+1)) l = firstn (Z.to_nat i) l ++ [Znth i l d].
Proof.
  intros. rewrite <- !sublist0_eq_firstn.
  rewrite (sublist_split 0 (i+1) i l) by lia.
  rewrite (sublist_single d i l) by lia.
  reflexivity.
Qed.

Lemma Zlength_firstn_eq : forall {A} (l:list A) i,
  0 <= i <= Zlength l -> Zlength (firstn (Z.to_nat i) l) = i.
Proof.
  intros. rewrite <- sublist0_eq_firstn. rewrite Zlength_sublist0 by lia. reflexivity.
Qed.

(* ================= total_cells_prefix lemmas ================= *)

Lemma fold_left_Zadd_acc : forall l a,
  fold_left Z.add l a = a + fold_left Z.add l 0.
Proof.
  induction l as [ |h l IH]; intros a; simpl.
  - lia.
  - rewrite (IH (a + h)), (IH h). lia.
Qed.

Lemma fold_left_Zadd_app : forall l1 l2,
  fold_left Z.add (l1 ++ l2) 0 = fold_left Z.add l1 0 + fold_left Z.add l2 0.
Proof.
  intros. rewrite fold_left_app.
  rewrite (fold_left_Zadd_acc l2 (fold_left Z.add l1 0)). lia.
Qed.

Lemma fold_left_Zadd_map_Zlength_nonneg : forall (ll : list (list Z)),
  0 <= fold_left Z.add (map (fun row => Zlength row) ll) 0.
Proof.
  intros.
  assert (H: forall (zs : list Z) acc, 0 <= acc ->
             (forall z, In z zs -> 0 <= z) -> 0 <= fold_left Z.add zs acc).
  { induction zs; intros acc Hacc Hall; simpl. lia.
    apply IHzs. specialize (Hall a (or_introl eq_refl)). lia.
    intros z Hz. apply Hall. right. auto. }
  apply H. lia. intros z Hz. apply in_map_iff in Hz. destruct Hz as [row [Heq _]].
  subst z. apply Zlength_nonneg.
Qed.

Lemma total_cells_prefix_87_0 : forall m, total_cells_prefix_87 m 0 = 0.
Proof.
  intro. unfold total_cells_prefix_87. reflexivity.
Qed.

Lemma total_cells_prefix_87_succ : forall m i,
  0 <= i < Zlength m ->
  total_cells_prefix_87 m (i+1) = total_cells_prefix_87 m i + Zlength (Znth i m nil).
Proof.
  intros m i H. unfold total_cells_prefix_87.
  rewrite (firstn_snoc_Znth nil m i) by lia.
  rewrite map_app. rewrite fold_left_Zadd_app.
  simpl. reflexivity.
Qed.

Lemma total_cells_prefix_87_mono : forall m j i,
  0 <= i -> i <= j -> j <= Zlength m ->
  total_cells_prefix_87 m i <= total_cells_prefix_87 m j.
Proof.
  intros m j i Hi Hij Hj. unfold total_cells_prefix_87.
  rewrite <- !sublist0_eq_firstn.
  rewrite (sublist_split 0 j i m) by lia.
  rewrite map_app. rewrite fold_left_Zadd_app.
  pose proof (fold_left_Zadd_map_Zlength_nonneg (sublist i j m)). lia.
Qed.

(* ================= membership facts ================= *)

Lemma collect_coords_row_fst : forall row r cc x c,
  In c (collect_coords_row row r cc x) -> fst c = r.
Proof.
  induction row as [ |h t IH]; intros r cc x c Hin; simpl in Hin.
  - contradiction.
  - destruct (h =? x) eqn:E.
    + destruct Hin as [Heq | Hin]. subst c; reflexivity. eapply IH; eauto.
    + eapply IH; eauto.
Qed.

Lemma collect_all_coords_fst_lt : forall L r x c,
  In c (collect_all_coords L r x) -> r <= fst c < r + Zlength L.
Proof.
  intros L. induction L as [ |rw rst IH]; intros r x c Hin; simpl in Hin.
  - contradiction.
  - apply in_app_or in Hin. rewrite Zlength_cons.
    pose proof (Zlength_nonneg rst).
    destruct Hin as [Hin | Hin].
    + apply collect_coords_row_fst in Hin. lia.
    + apply IH in Hin. lia.
Qed.

Lemma collect_coords_row_desc_props : forall row r cc x c,
  In c (collect_coords_row_desc_87 row r cc x) -> fst c = r /\ cc <= snd c.
Proof.
  induction row as [ |h t IH]; intros r cc x c Hin; simpl in Hin.
  - contradiction.
  - apply in_app_or in Hin. destruct Hin as [Hin | Hin].
    + apply IH in Hin. destruct Hin. split; [auto | lia].
    + destruct (h =? x) eqn:E.
      * simpl in Hin. destruct Hin as [Heq | []]. subst c; simpl; split; [reflexivity | lia].
      * simpl in Hin. contradiction.
Qed.

(* ================= insertion-sort core ================= *)

Lemma insert_coord_In : forall a l c,
  In c (insert_coord a l) <-> (a = c \/ In c l).
Proof.
  induction l as [ |h t IH]; intros c; simpl.
  - tauto.
  - destruct (fst a <? fst h) eqn:E1.
    + simpl. tauto.
    + destruct (fst a =? fst h) eqn:E2.
      * destruct (snd h <? snd a) eqn:E3.
        -- simpl. tauto.
        -- simpl. rewrite IH. tauto.
      * simpl. rewrite IH. tauto.
Qed.

Lemma sort_coords_In : forall l c, In c (sort_coords l) <-> In c l.
Proof.
  induction l as [ |h t IH]; intros c; simpl.
  - tauto.
  - rewrite insert_coord_In. rewrite IH. tauto.
Qed.

Lemma insert_coord_append : forall r cc Q,
  (forall q, In q Q -> fst q = r /\ snd q > cc) ->
  insert_coord (r, cc) Q = Q ++ [(r, cc)].
Proof.
  induction Q as [ |q Q' IH]; intros Hcond; simpl.
  - reflexivity.
  - destruct (Hcond q (or_introl eq_refl)) as [Hfst Hsnd].
    simpl.
    replace (r <? fst q) with false by (symmetry; apply Z.ltb_ge; lia).
    replace (r =? fst q) with true by (symmetry; apply Z.eqb_eq; lia).
    replace (snd q <? cc) with false by (symmetry; apply Z.ltb_ge; lia).
    rewrite IH by (intros q0 Hq0; apply Hcond; right; auto).
    reflexivity.
Qed.

Lemma insert_coord_boundary : forall p Q D,
  (forall d, In d D -> fst p < fst d) ->
  insert_coord p (Q ++ D) = insert_coord p Q ++ D.
Proof.
  induction Q as [ |q Q' IH]; intros D Hcond.
  - simpl app. destruct D as [ |d0 D'].
    + reflexivity.
    + assert (Hlt: fst p < fst d0) by (apply Hcond; simpl; auto).
      cbn [insert_coord].
      replace (fst p <? fst d0) with true by (symmetry; apply Z.ltb_lt; auto).
      reflexivity.
  - simpl app. cbn [insert_coord].
    destruct (fst p <? fst q) eqn:E1.
    + reflexivity.
    + destruct (fst p =? fst q) eqn:E2.
      * destruct (snd q <? snd p) eqn:E3.
        -- reflexivity.
        -- rewrite IH by auto. reflexivity.
      * rewrite IH by auto. reflexivity.
Qed.

Lemma sort_coords_eq_fold : forall l,
  sort_coords l = fold_right insert_coord [] l.
Proof.
  induction l as [ |h t IH]; simpl.
  - reflexivity.
  - rewrite IH. reflexivity.
Qed.

Lemma sort_coords_app_fold : forall P A,
  sort_coords (P ++ A) = fold_right insert_coord (sort_coords A) P.
Proof.
  intros. rewrite sort_coords_eq_fold.
  rewrite fold_right_app. rewrite <- sort_coords_eq_fold. reflexivity.
Qed.

Lemma fold_insert_app : forall P D,
  (forall p d, In p P -> In d D -> fst p < fst d) ->
  fold_right insert_coord D P = sort_coords P ++ D.
Proof.
  induction P as [ |p P' IH]; intros D Hcond; simpl.
  - reflexivity.
  - rewrite IH by (intros p0 d Hp0 Hd; apply Hcond; [right; auto | auto]).
    rewrite insert_coord_boundary by (intros d Hd; apply Hcond; [left; reflexivity | auto]).
    reflexivity.
Qed.

Lemma sort_collect_row_desc : forall row r cc x,
  sort_coords (collect_coords_row row r cc x) = collect_coords_row_desc_87 row r cc x.
Proof.
  induction row as [ |h t IH]; intros r cc x; simpl.
  - reflexivity.
  - destruct (h =? x) eqn:E.
    + simpl. rewrite IH.
      apply insert_coord_append.
      intros q Hq. apply collect_coords_row_desc_props in Hq.
      destruct Hq. split; [auto | lia].
    + rewrite app_nil_r. apply IH.
Qed.

(* main insertion lemma: splitting off a strictly-higher-row block *)
Lemma sort_coords_split_block : forall A B r,
  (forall a, In a A -> fst a < r) ->
  (forall b, In b B -> fst b = r) ->
  sort_coords (A ++ B) = sort_coords A ++ sort_coords B.
Proof.
  intros A B r HA HB.
  rewrite sort_coords_app_fold.
  apply fold_insert_app.
  intros p d Hp Hd.
  apply HA in Hp. rewrite sort_coords_In in Hd. apply HB in Hd. lia.
Qed.

(* ================= the outer-step lemma (Lemma B) ================= *)

Lemma collect_all_coords_app : forall L1 L2 r x,
  collect_all_coords (L1 ++ L2) r x
  = collect_all_coords L1 r x ++ collect_all_coords L2 (r + Zlength L1) x.
Proof.
  induction L1 as [ |row L1' IH]; intros L2 r x; simpl.
  - rewrite Zlength_nil. replace (r + 0) with r by lia. reflexivity.
  - rewrite IH. rewrite Zlength_cons.
    replace (Z.succ r + Zlength L1') with (r + Z.succ (Zlength L1')) by lia.
    rewrite app_assoc. reflexivity.
Qed.

Lemma sort_prefix_step : forall m x i,
  0 <= i < Zlength m ->
  sort_coords (collect_all_coords (firstn (Z.to_nat (i+1)) m) 0 x)
  = sort_coords (collect_all_coords (firstn (Z.to_nat i) m) 0 x)
    ++ collect_coords_row_desc_87 (Znth i m nil) i 0 x.
Proof.
  intros m x i H.
  rewrite (firstn_snoc_Znth nil m i) by lia.
  rewrite collect_all_coords_app.
  rewrite (Zlength_firstn_eq m i) by lia.
  simpl (collect_all_coords [Znth i m nil] (0 + i) x).
  replace (0 + i) with i by lia.
  rewrite app_nil_r.
  rewrite (sort_coords_split_block
             (collect_all_coords (firstn (Z.to_nat i) m) 0 x)
             (collect_coords_row (Znth i m nil) i 0 x) i).
  - rewrite sort_collect_row_desc. reflexivity.
  - intros a Ha. apply collect_all_coords_fst_lt in Ha.
    rewrite (Zlength_firstn_eq m i) in Ha by lia. lia.
  - intros b Hb. apply collect_coords_row_fst in Hb. auto.
Qed.

(* ================= row_desc step lemmas ================= *)

Lemma row_desc_after_87_step : forall row r j x,
  0 <= j < Zlength row ->
  row_desc_after_87 row r (j-1) x
  = row_desc_after_87 row r j x ++ (if Znth j row 0 =? x then [(r,j)] else []).
Proof.
  intros row r j x H. unfold row_desc_after_87.
  replace (j - 1 + 1) with j by lia.
  rewrite (skipn_Znth_cons 0 row j) by lia.
  cbn [collect_coords_row_desc_87].
  replace (Z.succ j) with (j+1) by lia.
  reflexivity.
Qed.

Lemma row_desc_after_87_full : forall row r x,
  row_desc_after_87 row r (-1) x = collect_coords_row_desc_87 row r 0 x.
Proof.
  intros. unfold row_desc_after_87.
  replace (-1 + 1) with 0 by lia. reflexivity.
Qed.

Lemma row_desc_after_87_empty : forall row r x,
  row_desc_after_87 row r (Zlength row - 1) x = [].
Proof.
  intros. unfold row_desc_after_87.
  replace (Zlength row - 1 + 1) with (Zlength row) by lia.
  rewrite Zlength_correct. rewrite Nat2Z.id.
  rewrite skipn_all2 by lia. reflexivity.
Qed.


(* ================= witness proofs ================= *)

Lemma proof_of_get_row_safety_wit_3_split_goal_1 : get_row_safety_wit_3_split_goal_1.
Proof. Abort.

Lemma proof_of_get_row_safety_wit_3_split_goal_2 : get_row_safety_wit_3_split_goal_2.
Proof. Abort.

Lemma proof_of_get_row_safety_wit_3 : get_row_safety_wit_3.
Proof.
  pre_process_default.
  destruct PreH6 as [_ Hmatch].
  assert (Hsz : Znth i sizes 0 = Zlength (Znth i matrix nil)) by (apply Hmatch; lia).
  destruct (PreH9 i ltac:(lia)) as [Hsz0 Hsz100].
  pose proof (total_cells_prefix_87_succ matrix i ltac:(lia)) as Hsucc.
  pose proof (total_cells_prefix_87_mono matrix rows_pre (i+1) ltac:(lia) ltac:(lia) ltac:(lia)) as Hmono.
  assert (HA : total + Znth i sizes 0 <= 2147483647) by lia.
  assert (HB : -2147483648 <= total + Znth i sizes 0) by lia.
  entailer!.
Qed.

Lemma proof_of_get_row_safety_wit_6_split_goal_1 : get_row_safety_wit_6_split_goal_1.
Proof. Abort.

Lemma proof_of_get_row_safety_wit_6_split_goal_2 : get_row_safety_wit_6_split_goal_2.
Proof. Abort.

Lemma proof_of_get_row_safety_wit_6 : get_row_safety_wit_6.
Proof.
  pre_process_default.
  assert (Hi : i = rows_pre) by lia. subst i.
  assert (HA : total * 2 + 2 <= 2147483647) by lia.
  assert (HB : -2147483648 <= total * 2 + 2) by lia.
  entailer!.
Qed.

Lemma proof_of_get_row_safety_wit_7_split_goal_1 : get_row_safety_wit_7_split_goal_1.
Proof. Abort.

Lemma proof_of_get_row_safety_wit_7_split_goal_2 : get_row_safety_wit_7_split_goal_2.
Proof. Abort.

Lemma proof_of_get_row_safety_wit_7 : get_row_safety_wit_7.
Proof.
  pre_process_default.
  assert (Hi : i = rows_pre) by lia. subst i.
  assert (HA : total * 2 <= 2147483647) by lia.
  assert (HB : -2147483648 <= total * 2) by lia.
  entailer!.
Qed.

Lemma proof_of_get_row_safety_wit_13_split_goal_1 : get_row_safety_wit_13_split_goal_1.
Proof. Abort.

Lemma proof_of_get_row_safety_wit_13_split_goal_2 : get_row_safety_wit_13_split_goal_2.
Proof. Abort.

Lemma proof_of_get_row_safety_wit_13 : get_row_safety_wit_13.
Proof.
  pre_process_default.
  match goal with
  | H : forall r : Z, _ -> 0 <= Znth r sizes 0 /\ Znth r sizes 0 <= 100 |- _ =>
      destruct (H i ltac:(lia)) as [Hs0 Hs100]
  end.
  assert (HA : Znth i sizes 0 - 1 <= 2147483647) by lia.
  assert (HB : -2147483648 <= Znth i sizes 0 - 1) by lia.
  entailer!.
Qed.

Lemma proof_of_get_row_entail_wit_1_split_goal_1 : get_row_entail_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_1 : get_row_entail_wit_1.
Proof.
  pre_process_default.
Qed.

Lemma proof_of_get_row_entail_wit_2_split_goal_1 : get_row_entail_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_2_split_goal_2 : get_row_entail_wit_2_split_goal_2.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_2 : get_row_entail_wit_2.
Proof.
  pre_process_default.
  assert (Hsz : Znth i sizes 0 = Zlength (Znth i matrix nil)).
  { match goal with H : row_sizes_match_87 matrix sizes |- _ =>
      destruct H as [_ Hm]; apply Hm; lia end. }
  match goal with
  | H : forall r : Z, _ -> 0 <= Znth r sizes 0 /\ Znth r sizes 0 <= 100 |- _ =>
      destruct (H i ltac:(lia)) as [Hs0 Hs100]
  end.
  pose proof (total_cells_prefix_87_succ matrix i ltac:(lia)) as Hsucc.
  assert (HE : total + Znth i sizes 0 = total_cells_prefix_87 matrix (i+1)) by lia.
  assert (HN : 0 <= total + Znth i sizes 0) by lia.
  entailer!.
Qed.

Lemma proof_of_get_row_entail_wit_3_split_goal_1 : get_row_entail_wit_3_split_goal_1.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_3_split_goal_2 : get_row_entail_wit_3_split_goal_2.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_3_split_goal_3 : get_row_entail_wit_3_split_goal_3.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_3_split_goal_4 : get_row_entail_wit_3_split_goal_4.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_3_split_goal_5 : get_row_entail_wit_3_split_goal_5.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_3 : get_row_entail_wit_3.
Proof.
  pre_process_default.
  assert (Hi : i = rows_pre) by lia. subst i.
  Exists (@nil Z).
  assert (Hps : prefix_state_87 matrix x_pre 0 nil) by reflexivity.
  assert (H00 : 0 <= total_cells_prefix_87 matrix 0) by (rewrite total_cells_prefix_87_0; lia).
  sep_apply (IntArray.undef_full_to_undef_seg retval_2 (total * 2 + 2)).
  rewrite (IntArray.seg_empty retval_2 0 0).
  entailer!.
Qed.

Lemma proof_of_get_row_entail_wit_4_split_goal_1 : get_row_entail_wit_4_split_goal_1.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_4_split_goal_2 : get_row_entail_wit_4_split_goal_2.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_4_split_goal_3 : get_row_entail_wit_4_split_goal_3.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_4_split_goal_4 : get_row_entail_wit_4_split_goal_4.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_4_split_goal_spatial : get_row_entail_wit_4_split_goal_spatial.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_4 : get_row_entail_wit_4.
Proof.
  pre_process_default.
  assert (Hsz : Znth i sizes 0 = Zlength (Znth i matrix nil)).
  { match goal with H : row_sizes_match_87 matrix sizes |- _ =>
      destruct H as [_ Hm]; apply Hm; lia end. }
  assert (Hscan : scan_state_87 matrix x_pre i (Znth i sizes 0 - 1) L_2).
  { unfold scan_state_87.
    replace (i <? Zlength matrix) with true by (symmetry; apply Z.ltb_lt; lia).
    unfold scan_coords_87. rewrite Hsz. rewrite row_desc_after_87_empty. rewrite app_nil_r.
    unfold prefix_state_87 in PreH12. exact PreH12. }
  assert (Hle : total_cells_prefix_87 matrix i + Znth i sizes 0 <= total).
  { rewrite Hsz. pose proof (total_cells_prefix_87_succ matrix i ltac:(lia)).
    pose proof (total_cells_prefix_87_mono matrix rows_pre (i + 1) ltac:(lia) ltac:(lia) ltac:(lia)).
    lia. }
  sep_apply_l_atomic (IntPtrArray2.full_split_to_missing_i lst_pre i rows_pre matrix).
  - dump_pre_spatial. lia.
  - Intros row_ptr. Exists row_ptr L_2.
    unfold StorePtrAsElement.storeA.
    change (IntPtrArray2.ElemArray.full row_ptr (Zlength (Znth i matrix nil)) (Znth i matrix nil))
      with (IntArray.full row_ptr (Zlength (Znth i matrix nil)) (Znth i matrix nil)).
    entailer!.
    rewrite sizeof_ptr. cancel.
Qed.

Lemma proof_of_get_row_entail_wit_5_1 : get_row_entail_wit_5_1.
Proof.
  pre_process_default.
  assert (Hstep : row_desc_after_87 (Znth i matrix nil) i (j - 1) x_pre
                  = row_desc_after_87 (Znth i matrix nil) i j x_pre ++ (cons (i, j) nil)).
  { rewrite (row_desc_after_87_step (Znth i matrix nil) i j x_pre ltac:(lia)).
    destruct (Znth j (Znth i matrix nil) 0 =? x_pre) eqn:E.
    - reflexivity.
    - apply Z.eqb_neq in E. contradiction. }
  assert (Hscan : scan_state_87 matrix x_pre i (j - 1)
                    (app (app L_2 (cons i nil)) (cons j nil))).
  { unfold scan_state_87.
    replace (i <? Zlength matrix) with true by (symmetry; apply Z.ltb_lt; lia).
    unfold scan_coords_87. rewrite Hstep. rewrite app_assoc. rewrite flatten_coords_87_app.
    unfold scan_state_87 in PreH16.
    replace (i <? Zlength matrix) with true in PreH16 by (symmetry; apply Z.ltb_lt; lia).
    unfold scan_coords_87 in PreH16. rewrite <- PreH16.
    simpl. rewrite <- app_assoc. reflexivity. }
  assert (HzL : Zlength (app (app L_2 (cons i nil)) (cons j nil)) = out_len + 2).
  { rewrite !Zlength_app, !Zlength_cons, Zlength_nil. lia. }
  Exists row_ptr_2 (app (app L_2 (cons i nil)) (cons j nil)).
  replace (out_len + 1 + 1) with (out_len + 2) by lia.
  entailer!.
Qed.

Lemma proof_of_get_row_entail_wit_5_2_split_goal_1 : get_row_entail_wit_5_2_split_goal_1.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_5_2 : get_row_entail_wit_5_2.
Proof.
  pre_process_default.
  assert (Hstep : row_desc_after_87 (Znth i matrix nil) i (j - 1) x_pre
                  = row_desc_after_87 (Znth i matrix nil) i j x_pre).
  { rewrite (row_desc_after_87_step (Znth i matrix nil) i j x_pre ltac:(lia)).
    destruct (Znth j (Znth i matrix nil) 0 =? x_pre) eqn:E.
    - apply Z.eqb_eq in E. contradiction.
    - rewrite app_nil_r. reflexivity. }
  assert (Hscan : scan_state_87 matrix x_pre i (j - 1) L_2).
  { unfold scan_state_87.
    replace (i <? Zlength matrix) with true by (symmetry; apply Z.ltb_lt; lia).
    unfold scan_coords_87. rewrite Hstep.
    unfold scan_state_87 in PreH16.
    replace (i <? Zlength matrix) with true in PreH16 by (symmetry; apply Z.ltb_lt; lia).
    unfold scan_coords_87 in PreH16. exact PreH16. }
  Exists row_ptr_2 L_2.
  entailer!.
Qed.

Lemma proof_of_get_row_entail_wit_6_split_goal_1 : get_row_entail_wit_6_split_goal_1.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_6_split_goal_2 : get_row_entail_wit_6_split_goal_2.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_6_split_goal_spatial : get_row_entail_wit_6_split_goal_spatial.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_6 : get_row_entail_wit_6.
Proof.
  pre_process_default.
  assert (Hj : j = -1) by lia. subst j.
  assert (Hpre : prefix_state_87 matrix x_pre (i + 1) L_2).
  { unfold prefix_state_87. rewrite (sort_prefix_step matrix x_pre i ltac:(lia)).
    rewrite flatten_coords_87_app.
    unfold scan_state_87 in PreH15.
    replace (i <? Zlength matrix) with true in PreH15 by (symmetry; apply Z.ltb_lt; lia).
    unfold scan_coords_87 in PreH15.
    rewrite row_desc_after_87_full in PreH15.
    rewrite flatten_coords_87_app in PreH15.
    exact PreH15. }
  assert (Hos : output_size <= total_cells_prefix_87 matrix (i + 1)).
  { rewrite (total_cells_prefix_87_succ matrix i ltac:(lia)). rewrite <- PreH10. lia. }
  Exists L_2.
  pose proof (IntPtrArray2.missing_i_merge_to_full lst_pre i rows_pre row_ptr matrix
                (Znth i matrix nil)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  rewrite sizeof_ptr.
  change (IntPtrArray2.ElemArray.full row_ptr (Zlength (Znth i matrix nil))
            (Znth i matrix nil))
    with (IntArray.full row_ptr (Zlength (Znth i matrix nil))
            (Znth i matrix nil)) in Hmerge.
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  entailer!.
Qed.

Lemma proof_of_get_row_return_wit_1 : get_row_return_wit_1.
Proof.
  pre_process_default.
  assert (Hi : i = rows_pre) by lia. subst i.
  assert (Hfa : firstn (Z.to_nat rows_pre) matrix = matrix).
  { apply firstn_all2. pose proof (Zlength_correct matrix). lia. }
  assert (Hol : out_len = output_size_2 * 2) by lia.
  unfold prefix_state_87 in PreH12. rewrite Hfa in PreH12.
  assert (Hspec : problem_87_spec_z matrix x_pre L0).
  { unfold problem_87_spec_z. exists (sort_coords (collect_all_coords matrix 0 x_pre)). split.
    - unfold problem_87_spec, get_row_impl. reflexivity.
    - exact PreH12. }
  pose proof (Zlength_nonneg L0).
  Exists data_2 L0 output_size_2 total_2.
  rewrite Hol in *.
  entailer!.
Qed.

Lemma proof_of_get_row_partial_solve_wit_3_pure_split_goal_1 : get_row_partial_solve_wit_3_pure_split_goal_1.
Proof. Abort.

Lemma proof_of_get_row_partial_solve_wit_3_pure : get_row_partial_solve_wit_3_pure.
Proof.
  pre_process_default.
  assert (Hi : i = rows_pre) by lia. subst i.
  assert (HA : total * 2 + 2 >= 0) by lia.
  assert (HB : total * 2 + 2 < 2147483647) by lia.
  entailer!.
Qed.

