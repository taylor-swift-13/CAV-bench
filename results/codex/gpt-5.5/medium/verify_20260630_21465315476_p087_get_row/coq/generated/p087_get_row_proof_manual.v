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
From SimpleC.EE.CAV.verify_20260630_21465315476_p087_get_row Require Import p087_get_row_goal.
From SimpleC.EE.CAV.verify_20260630_21465315476_p087_get_row Require Import p087_get_row_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p087_get_row.
Local Open Scope sac.

Lemma fold_left_Zadd_ge_acc_87 : forall l acc,
  (forall x, In x l -> 0 <= x) ->
  acc <= fold_left Z.add l acc.
Proof.
  induction l as [|a l IH]; simpl; intros acc Hnonneg.
  - lia.
  - assert (Ha : 0 <= a) by (apply Hnonneg; simpl; auto).
    specialize (IH (acc + a)).
    assert (Htail : forall x : Z, In x l -> 0 <= x).
    { intros x Hx. apply Hnonneg. simpl. auto. }
    specialize (IH Htail).
    lia.
Qed.

Lemma fold_left_Zadd_firstn_monotone_87 : forall l n m,
  (forall x, In x l -> 0 <= x) ->
  (n <= m)%nat ->
  fold_left Z.add (firstn n l) 0 <= fold_left Z.add (firstn m l) 0.
Proof.
  intros l n m Hnonneg Hle.
  rewrite <- (firstn_skipn n (firstn m l)).
  rewrite fold_left_app.
  rewrite firstn_firstn.
  replace (Nat.min n m) with n by lia.
  apply fold_left_Zadd_ge_acc_87.
  intros x Hx.
  apply Hnonneg.
  assert (Hx_first_m : In x (firstn m l)).
  {
    rewrite <- (firstn_skipn n (firstn m l)).
    apply in_or_app. right. exact Hx.
  }
  rewrite <- (firstn_skipn m l).
  apply in_or_app. left. exact Hx_first_m.
Qed.

Lemma total_cells_prefix_87_step : forall rows sizes i,
  row_sizes_match_87 rows sizes ->
  0 <= i < Zlength rows ->
  total_cells_prefix_87 rows (i + 1) =
  total_cells_prefix_87 rows i + Znth i sizes 0.
Proof.
  intros rows sizes i Hmatch Hi.
  unfold total_cells_prefix_87.
  assert (Hfirst : firstn (Z.to_nat (i + 1)) rows =
                   firstn (Z.to_nat i) rows ++ (Znth i rows nil :: nil)).
  {
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    assert (Hi_nat : (Z.to_nat i < length rows)%nat).
    { apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia. rewrite <- Zlength_correct. lia. }
    pose proof (firstn_skipSn nil (Z.to_nat i) rows Hi_nat) as Hsplit.
    rewrite Hsplit at 1.
    rewrite firstn_app.
    rewrite firstn_all2 by (rewrite length_firstn; lia).
    replace (S (Z.to_nat i) - length (firstn (Z.to_nat i) rows))%nat with 1%nat
      by (rewrite length_firstn; lia).
    simpl.
    reflexivity.
  }
  rewrite Hfirst.
  rewrite map_app.
  simpl.
  rewrite fold_left_app.
  simpl.
  destruct Hmatch as [_ Hnth].
  rewrite Hnth by lia.
  lia.
Qed.

Lemma total_cells_prefix_87_monotone : forall rows lo hi,
  0 <= lo <= hi ->
  total_cells_prefix_87 rows lo <= total_cells_prefix_87 rows hi.
Proof.
  intros rows lo hi Hrange.
  unfold total_cells_prefix_87.
  rewrite <- !firstn_map.
  apply fold_left_Zadd_firstn_monotone_87.
  - intros x Hx.
    apply in_map_iff in Hx.
    destruct Hx as [row [Hx _]].
    subst x.
    apply Zlength_nonneg.
  - apply Z2Nat.inj_le; lia.
Qed.

Lemma flatten_coords_87_app : forall a b,
  flatten_coords_87 (a ++ b) = flatten_coords_87 a ++ flatten_coords_87 b.
Proof.
  induction a as [|[r c] a IH]; simpl; intros b; auto.
  rewrite IH. reflexivity.
Qed.

Lemma skipn_Z_succ_cons_87 : forall {A} (d : A) (l : list A) c,
  0 <= c < Zlength l ->
  skipn (Z.to_nat c) l = Znth c l d :: skipn (Z.to_nat (c + 1)) l.
Proof.
  intros A d l c Hc.
  assert (Hnat : (Z.to_nat c < length l)%nat) by (rewrite Zlength_correct in Hc; lia).
  pose proof (firstn_skipSn d (Z.to_nat c) l Hnat) as Hsplit.
  rewrite Hsplit at 1.
  rewrite skipn_app.
  rewrite skipn_all2 by (rewrite length_firstn; lia).
  replace (Z.to_nat c - length (firstn (Z.to_nat c) l))%nat with 0%nat
    by (rewrite length_firstn; lia).
  simpl.
  change (match l with | nil => nil | _ :: l0 => skipn (Z.to_nat c) l0 end)
    with (skipn (S (Z.to_nat c)) l).
  replace (S (Z.to_nat c)) with (Z.to_nat (c + 1)) by lia.
  reflexivity.
Qed.

Lemma row_desc_after_87_step_no_hit : forall row r j x,
  0 <= j < Zlength row ->
  Znth j row 0 <> x ->
  row_desc_after_87 row r (j - 1) x = row_desc_after_87 row r j x.
Proof.
  intros row r j x Hj Hneq.
  unfold row_desc_after_87.
  replace (j - 1 + 1) with j by lia.
  rewrite (skipn_Z_succ_cons_87 0 row j) by lia.
  simpl.
  apply Z.eqb_neq in Hneq.
  rewrite Hneq.
  replace (Z.succ j) with (j + 1) by lia.
  rewrite app_nil_r.
  reflexivity.
Qed.

Lemma row_desc_after_87_step_hit : forall row r j x,
  0 <= j < Zlength row ->
  Znth j row 0 = x ->
  row_desc_after_87 row r (j - 1) x = row_desc_after_87 row r j x ++ ((r, j) :: nil).
Proof.
  intros row r j x Hj Heq.
  unfold row_desc_after_87.
  replace (j - 1 + 1) with j by lia.
  rewrite (skipn_Z_succ_cons_87 0 row j) by lia.
  simpl.
  rewrite Heq.
  rewrite Z.eqb_refl.
  replace (Z.succ j) with (j + 1) by lia.
  reflexivity.
Qed.

Lemma scan_state_87_enter_row : forall rows x i output row_size,
  0 <= i < Zlength rows ->
  Zlength (Znth i rows nil) = row_size ->
  prefix_state_87 rows x i output ->
  scan_state_87 rows x i (row_size - 1) output.
Proof.
  intros rows x i output row_size Hi Hlen Hprefix.
  unfold scan_state_87.
  destruct (Z.ltb_spec i (Zlength rows)); [|lia].
  unfold prefix_state_87 in Hprefix.
  subst output.
  unfold scan_coords_87, row_desc_after_87.
  replace (row_size - 1 + 1) with row_size by lia.
  rewrite skipn_all2 by (rewrite Zlength_correct in Hlen; lia).
  simpl.
  rewrite app_nil_r.
  reflexivity.
Qed.

Lemma scan_state_87_step_no_hit : forall rows x i j output,
  0 <= i < Zlength rows ->
  0 <= j < Zlength (Znth i rows nil) ->
  Znth j (Znth i rows nil) 0 <> x ->
  scan_state_87 rows x i j output ->
  scan_state_87 rows x i (j - 1) output.
Proof.
  intros rows x i j output Hi Hj Hneq Hscan.
  unfold scan_state_87 in *.
  destruct (Z.ltb_spec i (Zlength rows)); [|lia].
  subst output.
  unfold scan_coords_87.
  rewrite row_desc_after_87_step_no_hit by lia.
  reflexivity.
Qed.

Lemma scan_state_87_step_hit : forall rows x i j output,
  0 <= i < Zlength rows ->
  0 <= j < Zlength (Znth i rows nil) ->
  Znth j (Znth i rows nil) 0 = x ->
  scan_state_87 rows x i j output ->
  scan_state_87 rows x i (j - 1) (output ++ i :: j :: nil).
Proof.
  intros rows x i j output Hi Hj Heq Hscan.
  unfold scan_state_87 in *.
  destruct (Z.ltb_spec i (Zlength rows)); [|lia].
  subst output.
  unfold scan_coords_87.
  rewrite row_desc_after_87_step_hit by lia.
  repeat rewrite flatten_coords_87_app.
  simpl.
  repeat rewrite <- app_assoc.
  reflexivity.
Qed.

Lemma insert_coord_after_same_row_gt_87 : forall coords r c,
  Forall (fun p => fst p = r /\ snd p > c) coords ->
  insert_coord (r, c) coords = coords ++ (r, c) :: nil.
Proof.
  induction coords as [|[hr hc] coords IH]; intros r c Hforall; simpl.
  - reflexivity.
  - pose proof (Forall_inv Hforall) as Hhead.
    pose proof (Forall_inv_tail Hforall) as Htail.
    destruct Hhead as [Hfst Hsnd].
    simpl in Hfst, Hsnd. subst hr.
    rewrite Z.ltb_irrefl, Z.eqb_refl.
    destruct (Z.ltb hc c) eqn:Hlt; [apply Z.ltb_lt in Hlt; lia|].
    rewrite IH by exact Htail.
    reflexivity.
Qed.

Lemma collect_coords_row_fst_eq_87 : forall row r c x,
  Forall (fun p => fst p = r) (collect_coords_row row r c x).
Proof.
  induction row as [|h row IH]; simpl; intros r c x.
  - constructor.
  - destruct (h =? x); simpl; auto.
Qed.

Lemma collect_coords_row_desc_fst_eq_87 : forall row r c x,
  Forall (fun p => fst p = r) (collect_coords_row_desc_87 row r c x).
Proof.
  induction row as [|h row IH]; simpl; intros r c x.
  - constructor.
  - rewrite Forall_app. split; auto.
    destruct (h =? x); simpl; auto.
Qed.

Lemma collect_coords_row_desc_fst_eq_snd_ge_87 : forall row r c x,
  Forall (fun p => fst p = r /\ c <= snd p) (collect_coords_row_desc_87 row r c x).
Proof.
  induction row as [|h row IH]; simpl; intros r c x.
  - constructor.
  - rewrite Forall_app. split.
    + specialize (IH r (Z.succ c) x).
      apply Forall_forall. intros [pr pc] Hin.
      rewrite Forall_forall in IH.
      specialize (IH (pr, pc) Hin). simpl in *. lia.
    + destruct (h =? x); simpl; constructor; simpl; auto; try lia; constructor.
Qed.

Lemma sort_coords_collect_coords_row_87 : forall row r c x,
  sort_coords (collect_coords_row row r c x) =
  collect_coords_row_desc_87 row r c x.
Proof.
  induction row as [|h row IH]; simpl; intros r c x.
  - reflexivity.
  - destruct (h =? x) eqn:Heq.
    + change (insert_coord (r, c)
        (sort_coords (collect_coords_row row r (Z.succ c) x)) =
        collect_coords_row_desc_87 row r (Z.succ c) x ++ (r, c) :: nil).
      rewrite (IH r (Z.succ c) x).
      rewrite insert_coord_after_same_row_gt_87.
      * reflexivity.
      * apply Forall_forall. intros [pr pc] Hin.
        pose proof (collect_coords_row_desc_fst_eq_snd_ge_87 row r (Z.succ c) x) as Hge.
        rewrite Forall_forall in Hge.
        specialize (Hge (pr, pc) Hin). simpl in *. lia.
    + rewrite app_nil_r.
      exact (IH r (Z.succ c) x).
Qed.

Lemma sort_coords_preserves_forall_87 : forall (P : Z * Z -> Prop) coords,
  (forall coord coords, P coord -> Forall P coords ->
    Forall P (insert_coord coord coords)) ->
  Forall P coords ->
  Forall P (sort_coords coords).
Proof.
  intros P coords Hinsert Hforall.
  induction coords as [|coord coords IH]; simpl.
  - constructor.
  - inversion Hforall as [|? ? Hcoord Htail]; subst.
    apply Hinsert; auto.
Qed.

Lemma insert_coord_preserves_fst_eq_87 : forall r coord coords,
  fst coord = r ->
  Forall (fun p => fst p = r) coords ->
  Forall (fun p => fst p = r) (insert_coord coord coords).
Proof.
  intros r [cr cc] coords Hcoord.
  induction coords as [|[hr hc] coords IH]; intros Hforall; simpl in *.
  - subst cr. constructor; simpl; auto.
  - inversion Hforall as [|? ? Hh Htail]; subst.
    repeat
      match goal with
      | |- context [Z.ltb ?a ?b] => destruct (Z.ltb a b) eqn:?
      | |- context [Z.eqb ?a ?b] => destruct (Z.eqb a b) eqn:?
      end; simpl in *; constructor; auto.
Qed.

Lemma sort_coords_preserves_fst_eq_87 : forall coords r,
  Forall (fun p => fst p = r) coords ->
  Forall (fun p => fst p = r) (sort_coords coords).
Proof.
  intros coords r Hforall.
  apply sort_coords_preserves_forall_87; auto.
  intros coord coords0. apply insert_coord_preserves_fst_eq_87.
Qed.

Lemma insert_coord_before_eq_suffix_87 : forall prefix suffix coord r,
  fst coord < r ->
  Forall (fun p => fst p = r) suffix ->
  insert_coord coord (prefix ++ suffix) =
  insert_coord coord prefix ++ suffix.
Proof.
  induction prefix as [|[hr hc] prefix IH]; intros suffix [cr cc] r Hlt Hsuffix; simpl in *.
  - destruct suffix as [|[sr sc] suffix]; simpl; auto.
    pose proof (Forall_inv Hsuffix) as Hs.
    simpl in Hs. subst sr.
    destruct (Z.ltb cr r) eqn:Hcr; [reflexivity|apply Z.ltb_ge in Hcr; lia].
  - destruct (Z.ltb cr hr) eqn:Hrowlt; simpl; [reflexivity|].
    destruct (Z.eqb cr hr) eqn:Hroweq; simpl.
    + destruct (Z.ltb hc cc) eqn:Hcollt; simpl; [reflexivity|].
      rewrite (IH suffix (cr, cc) r Hlt Hsuffix). reflexivity.
    + rewrite (IH suffix (cr, cc) r Hlt Hsuffix). reflexivity.
Qed.

Lemma insert_coord_preserves_fst_lt_87 : forall r coord coords,
  fst coord < r ->
  Forall (fun p => fst p < r) coords ->
  Forall (fun p => fst p < r) (insert_coord coord coords).
Proof.
  intros r [cr cc] coords Hcoord.
  induction coords as [|[hr hc] coords IH]; intros Hforall; simpl in *.
  - constructor; simpl; auto.
  - inversion Hforall as [|? ? Hh Htail]; subst.
    repeat
      match goal with
      | |- context [Z.ltb ?a ?b] => destruct (Z.ltb a b) eqn:?
      | |- context [Z.eqb ?a ?b] => destruct (Z.eqb a b) eqn:?
      end; simpl in *; constructor; auto.
Qed.

Lemma sort_coords_preserves_fst_lt_87 : forall coords r,
  Forall (fun p => fst p < r) coords ->
  Forall (fun p => fst p < r) (sort_coords coords).
Proof.
  intros coords r Hforall.
  apply sort_coords_preserves_forall_87; auto.
  intros coord coords0. apply insert_coord_preserves_fst_lt_87.
Qed.

Lemma sort_coords_app_fst_lt_eq_87 : forall a b r,
  Forall (fun p => fst p < r) a ->
  Forall (fun p => fst p = r) b ->
  sort_coords (a ++ b) = sort_coords a ++ sort_coords b.
Proof.
  induction a as [|coord a IH]; intros b r Ha Hb; simpl.
  - reflexivity.
  - inversion Ha as [|? ? Hcoord Htail]; subst.
    rewrite (IH b r Htail Hb).
    rewrite insert_coord_before_eq_suffix_87 with (r := r).
    + reflexivity.
    + exact Hcoord.
    + apply sort_coords_preserves_fst_eq_87. exact Hb.
Qed.

Lemma collect_all_coords_fst_lt_87 : forall rows r x n,
  r + Zlength rows <= n ->
  Forall (fun p => fst p < n) (collect_all_coords rows r x).
Proof.
  induction rows as [|row rows IH]; simpl; intros r x n Hbound.
  - constructor.
  - rewrite Zlength_cons in Hbound.
    rewrite Forall_app. split.
    + apply Forall_forall. intros [pr pc] Hin.
      pose proof (collect_coords_row_fst_eq_87 row r 0 x) as Hrow.
      rewrite Forall_forall in Hrow.
      specialize (Hrow (pr, pc) Hin). simpl in *.
      pose proof (Zlength_nonneg rows). lia.
    + apply IH. pose proof (Zlength_nonneg rows). lia.
Qed.

Lemma collect_all_coords_app_single_87 : forall rows row r x,
  collect_all_coords (rows ++ row :: nil) r x =
  collect_all_coords rows r x ++
  collect_coords_row row (r + Zlength rows) 0 x.
Proof.
  induction rows as [|h rows IH]; simpl; intros row r x.
  - rewrite app_nil_r.
    replace (r + Zlength nil) with r by (rewrite Zlength_nil; lia).
    reflexivity.
  - rewrite IH.
    rewrite app_assoc.
    replace (Z.succ r + Zlength rows) with
      (r + Zlength (h :: rows)) by (rewrite Zlength_cons; lia).
    reflexivity.
Qed.

Lemma firstn_Z_succ_Znth_87 : forall {A} (d : A) (rows : list A) i,
  0 <= i < Zlength rows ->
  firstn (Z.to_nat (i + 1)) rows =
  firstn (Z.to_nat i) rows ++ Znth i rows d :: nil.
Proof.
  intros A d rows i Hi.
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
  assert (Hi_nat : (Z.to_nat i < length rows)%nat).
  { apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia. rewrite <- Zlength_correct. lia. }
  pose proof (firstn_skipSn d (Z.to_nat i) rows Hi_nat) as Hsplit.
  rewrite Hsplit at 1.
  rewrite firstn_app.
  rewrite firstn_all2 by (rewrite length_firstn; lia).
  replace (S (Z.to_nat i) - length (firstn (Z.to_nat i) rows))%nat with 1%nat
    by (rewrite length_firstn; lia).
  simpl.
  reflexivity.
Qed.

Lemma sort_coords_collect_all_firstn_succ_87 : forall rows x i,
  0 <= i < Zlength rows ->
  sort_coords (collect_all_coords (firstn (Z.to_nat (i + 1)) rows) 0 x) =
  sort_coords (collect_all_coords (firstn (Z.to_nat i) rows) 0 x) ++
  collect_coords_row_desc_87 (Znth i rows nil) i 0 x.
Proof.
  intros rows x i Hi.
  rewrite (firstn_Z_succ_Znth_87 nil rows i) by exact Hi.
  rewrite collect_all_coords_app_single_87.
  assert (Hlen_firstn : Zlength (firstn (Z.to_nat i) rows) = i).
  {
    rewrite Zlength_correct, length_firstn.
    rewrite Nat2Z.inj_min.
    rewrite Z2Nat.id by lia.
    rewrite <- Zlength_correct.
    lia.
  }
  rewrite Hlen_firstn.
  rewrite sort_coords_app_fst_lt_eq_87 with (r := i).
  - rewrite sort_coords_collect_coords_row_87. reflexivity.
  - apply collect_all_coords_fst_lt_87.
    rewrite Hlen_firstn. lia.
  - apply collect_coords_row_fst_eq_87.
Qed.

Lemma row_desc_after_87_minus_one : forall row r x,
  row_desc_after_87 row r (-1) x =
  collect_coords_row_desc_87 row r 0 x.
Proof.
  intros row r x.
  unfold row_desc_after_87.
  replace (-1 + 1) with 0 by lia.
  simpl.
  reflexivity.
Qed.

Lemma scan_state_87_exit_row : forall matrix x i output,
  0 <= i < Zlength matrix ->
  scan_state_87 matrix x i (-1) output ->
  prefix_state_87 matrix x (i + 1) output.
Proof.
  intros matrix x i output Hi Hscan.
  unfold scan_state_87 in Hscan.
  destruct (Z.ltb_spec i (Zlength matrix)); [|lia].
  subst output.
  unfold prefix_state_87, scan_coords_87.
  rewrite row_desc_after_87_minus_one.
  rewrite sort_coords_collect_all_firstn_succ_87 by exact Hi.
  reflexivity.
Qed.

Lemma prefix_state_87_full_spec : forall matrix x i output,
  i = Zlength matrix ->
  prefix_state_87 matrix x i output ->
  problem_87_spec_z matrix x output.
Proof.
  intros matrix x i output Hi Hprefix.
  subst i.
  unfold problem_87_spec_z, problem_87_spec, get_row_impl.
  exists (sort_coords (collect_all_coords matrix 0 x)).
  split; [reflexivity|].
  unfold prefix_state_87 in Hprefix.
  rewrite Hprefix.
  replace (Z.to_nat (Zlength matrix)) with (length matrix).
  - rewrite firstn_all. reflexivity.
  - rewrite Zlength_correct, Nat2Z.id. reflexivity.
Qed.

Lemma flatten_coords_87_Zlength : forall coords,
  Zlength (flatten_coords_87 coords) = 2 * Zlength coords.
Proof.
  induction coords as [|[r c] coords IH].
  - cbn [flatten_coords_87]. rewrite !Zlength_nil. reflexivity.
  - cbn [flatten_coords_87].
    rewrite !Zlength_cons, IH. lia.
Qed.

Lemma insert_coord_87_Zlength : forall coord coords,
  Zlength (insert_coord coord coords) = Zlength coords + 1.
Proof.
  intros [r c] coords.
  induction coords as [|[hr hc] coords IH]; simpl.
  - repeat rewrite Zlength_correct. simpl. lia.
  - repeat
      match goal with
      | |- context [Z.ltb ?a ?b] => destruct (Z.ltb a b) eqn:?
      | |- context [Z.eqb ?a ?b] => destruct (Z.eqb a b) eqn:?
      end;
      repeat rewrite Zlength_correct in *; simpl in *; lia.
Qed.

Lemma sort_coords_87_Zlength : forall coords,
  Zlength (sort_coords coords) = Zlength coords.
Proof.
  induction coords as [|coord coords IH]; simpl.
  - rewrite Zlength_nil. lia.
  - rewrite Zlength_cons, insert_coord_87_Zlength, IH. lia.
Qed.

Lemma collect_coords_row_87_Zlength_le : forall row r c x,
  Zlength (collect_coords_row row r c x) <= Zlength row.
Proof.
  induction row as [|h row IH]; simpl; intros r c x.
  - repeat rewrite Zlength_correct. simpl. lia.
  - specialize (IH r (Z.succ c) x).
    destruct (h =? x); simpl.
    + rewrite !Zlength_cons. lia.
    + rewrite Zlength_cons. lia.
Qed.

Lemma collect_coords_row_desc_87_Zlength_le : forall row r c x,
  Zlength (collect_coords_row_desc_87 row r c x) <= Zlength row.
Proof.
  induction row as [|h row IH]; simpl; intros r c x.
  - repeat rewrite Zlength_correct. simpl. lia.
  - specialize (IH r (Z.succ c) x).
    rewrite Zlength_app.
    destruct (h =? x); simpl.
    + rewrite Zlength_cons, Zlength_nil, Zlength_cons. lia.
    + rewrite Zlength_nil, Zlength_cons. lia.
Qed.

Lemma row_desc_after_87_Zlength_le : forall row r j x,
  -1 <= j ->
  j < Zlength row ->
  Zlength (row_desc_after_87 row r j x) <= Zlength row - (j + 1).
Proof.
  intros row r j x Hj_low Hj_high.
  unfold row_desc_after_87.
  pose proof (collect_coords_row_desc_87_Zlength_le
    (skipn (Z.to_nat (j + 1)) row) r (j + 1) x) as Hle.
  assert (Hskiplen :
    Zlength (skipn (Z.to_nat (j + 1)) row) = Zlength row - (j + 1)).
  {
    rewrite !Zlength_correct.
    rewrite length_skipn.
    rewrite Nat2Z.inj_sub.
    - rewrite Z2Nat.id by lia. lia.
    - apply Nat2Z.inj_le.
      rewrite Z2Nat.id by lia.
      rewrite <- Zlength_correct. lia.
  }
  rewrite Hskiplen in Hle.
  lia.
Qed.

Lemma collect_all_coords_87_Zlength_le_fold_acc : forall rows r x acc,
  acc + Zlength (collect_all_coords rows r x) <=
  fold_left Z.add (map (fun row => Zlength row) rows) acc.
Proof.
  induction rows as [|row rows IH]; simpl; intros r x acc.
  - rewrite Zlength_nil. lia.
  - rewrite Zlength_app.
    pose proof (collect_coords_row_87_Zlength_le row r 0 x) as Hrow.
    pose proof (IH (Z.succ r) x (acc + Zlength row)) as Htail.
    lia.
Qed.

Lemma collect_all_coords_87_firstn_Zlength_le_prefix : forall rows i x,
  0 <= i ->
  Zlength (collect_all_coords (firstn (Z.to_nat i) rows) 0 x) <=
  total_cells_prefix_87 rows i.
Proof.
  intros rows i x Hi.
  unfold total_cells_prefix_87.
  pose proof (collect_all_coords_87_Zlength_le_fold_acc
    (firstn (Z.to_nat i) rows) 0 x 0) as Hle.
  lia.
Qed.

Lemma scan_state_87_room_for_current : forall rows sizes x i j output total output_size,
  row_sizes_match_87 rows sizes ->
  0 <= i < Zlength rows ->
  0 <= j < Znth i sizes 0 ->
  total = total_cells_prefix_87 rows (Zlength rows) ->
  scan_state_87 rows x i j output ->
  output_size * 2 = Zlength output ->
  output_size + 1 <= total.
Proof.
  intros rows sizes x i j output total output_size Hmatch Hi Hj Htotal Hscan Hlen.
  destruct Hmatch as [Hsizes_len Hsizes].
  assert (Hrowlen : Zlength (Znth i rows nil) = Znth i sizes 0).
  { rewrite Hsizes by lia. reflexivity. }
  unfold scan_state_87 in Hscan.
  destruct (Z.ltb_spec i (Zlength rows)); [|lia].
  subst output.
  unfold scan_coords_87 in Hlen.
  rewrite flatten_coords_87_app in Hlen.
  repeat rewrite Zlength_app in Hlen.
  repeat rewrite flatten_coords_87_Zlength in Hlen.
  rewrite sort_coords_87_Zlength in Hlen.
  pose proof (collect_all_coords_87_firstn_Zlength_le_prefix rows i x ltac:(lia)) as Hprefix.
  pose proof (row_desc_after_87_Zlength_le (Znth i rows nil) i j x) as Hrow.
  assert (Hrow_bound :
    Zlength (row_desc_after_87 (Znth i rows nil) i j x) <=
    Znth i sizes 0 - (j + 1)).
  { rewrite <- Hrowlen. apply Hrow; lia. }
  pose proof (total_cells_prefix_87_step rows sizes i
    (conj Hsizes_len Hsizes) ltac:(lia)) as Hstep.
  pose proof (total_cells_prefix_87_monotone rows (i + 1) (Zlength rows) ltac:(lia)) as Hmono.
  lia.
Qed.

Lemma proof_of_get_row_safety_wit_3_split_goal_1 : get_row_safety_wit_3_split_goal_1.
Proof. Abort.

Lemma proof_of_get_row_safety_wit_3_split_goal_2 : get_row_safety_wit_3_split_goal_2.
Proof. Abort.

Lemma proof_of_get_row_safety_wit_3 : get_row_safety_wit_3.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    match goal with
    | H : forall r : Z, _ -> 0 <= Znth r sizes 0 <= 100 |- _ =>
        specialize (H i ltac:(lia)) as Hi
    end.
    lia.
  - dump_pre_spatial.
    match goal with
    | H : forall r : Z, _ -> 0 <= Znth r sizes 0 <= 100 |- _ =>
        specialize (H i ltac:(lia)) as Hi
    end.
    lia.
Qed.

Lemma proof_of_get_row_entail_wit_1_split_goal_1 : get_row_entail_wit_1_split_goal_1.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_1_split_goal_2 : get_row_entail_wit_1_split_goal_2.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_1 : get_row_entail_wit_1.
Proof. pre_process; try solve [entailer! | lia | auto]. Qed.

Lemma proof_of_get_row_entail_wit_2_split_goal_1 : get_row_entail_wit_2_split_goal_1.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_2_split_goal_2 : get_row_entail_wit_2_split_goal_2.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_2_split_goal_3 : get_row_entail_wit_2_split_goal_3.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_2_split_goal_4 : get_row_entail_wit_2_split_goal_4.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_2 : get_row_entail_wit_2.
Proof.
  pre_process.
  pose proof (total_cells_prefix_87_step matrix sizes i PreH8 ltac:(lia)) as Hstep.
  assert (Hstep' : total + Znth i sizes 0 = total_cells_prefix_87 matrix (i + 1)) by lia.
  assert (Hmono : total + Znth i sizes 0 <= total_cells_prefix_87 matrix rows_pre).
  { rewrite Hstep'. apply total_cells_prefix_87_monotone. lia. }
  match goal with
  | H : forall r : Z, _ -> 0 <= Znth r sizes 0 <= 100 |- _ =>
      specialize (H i ltac:(lia)) as Hi
  end.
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

Lemma proof_of_get_row_entail_wit_3 : get_row_entail_wit_3.
Proof.
  pre_process.
  assert (Hi_eq : i = rows_pre) by lia.
  subst i.
  Exists (@nil Z).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 (total * 2 + 2)).
  rewrite IntArray.seg_empty.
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
  pre_process.
  match goal with
  | H : row_sizes_match_87 matrix sizes |- _ =>
      pose proof H as Hmatch;
      destruct H as [_ Hsize]
  end.
  sep_apply_l_atomic (IntPtrArray2.full_split_to_missing_i lst_pre i rows_pre matrix).
  - dump_pre_spatial. lia.
  - Intros row_ptr.
    Exists row_ptr output_l_2.
    rewrite (Znth_indep matrix i nil __default__List_Z) by lia.
    match goal with
    | H : forall r : Z, _ -> 0 <= Znth r sizes 0 <= 100 |- _ =>
        specialize (H i ltac:(lia)) as Hi
    end.
    entailer!.
    + unfold StorePtrAsElement.storeA.
      change (IntPtrArray2.ElemArray.full row_ptr
        (Zlength (Znth i matrix __default__List_Z))
        (Znth i matrix __default__List_Z))
        with (IntArray.full row_ptr (Zlength (Znth i matrix __default__List_Z))
          (Znth i matrix __default__List_Z)).
      rewrite sizeof_ptr.
      cancel.
    + rewrite (Znth_indep matrix i __default__List_Z nil) by lia.
      rewrite Hsize by lia.
      reflexivity.
Qed.

Lemma proof_of_get_row_entail_wit_5_split_goal_1 : get_row_entail_wit_5_split_goal_1.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_5_split_goal_2 : get_row_entail_wit_5_split_goal_2.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_5 : get_row_entail_wit_5.
Proof.
  pre_process.
  Exists row_ptr_2 output_l_2.
  assert (Hscan : scan_state_87 matrix x_pre i (Znth i sizes 0 - 1) output_l_2).
  { apply scan_state_87_enter_row; try lia; auto. }
  entailer!.
Qed.

Lemma proof_of_get_row_entail_wit_6_1_split_goal_1 : get_row_entail_wit_6_1_split_goal_1.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_6_1_split_goal_2 : get_row_entail_wit_6_1_split_goal_2.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_6_1 : get_row_entail_wit_6_1.
Proof.
  pre_process.
  Exists row_ptr_2 output_l_2.
  assert (Hscan_step : scan_state_87 matrix x_pre i (j - 1) output_l_2).
  {
    apply scan_state_87_step_no_hit; try lia; auto.
  }
  entailer!.
Qed.

Lemma proof_of_get_row_entail_wit_6_2 : get_row_entail_wit_6_2.
Proof.
  pre_process.
  Exists row_ptr_2 (output_l_2 ++ i :: j :: nil).
  assert (Hscan_step : scan_state_87 matrix x_pre i (j - 1)
    (output_l_2 ++ i :: j :: nil)).
  {
    apply scan_state_87_step_hit; try lia; auto.
  }
  assert (Htotal_len : total = total_cells_prefix_87 matrix (Zlength matrix)).
  { rewrite PreH17. exact PreH12. }
  assert (Hroom : output_size + 1 <= total).
  {
    apply (scan_state_87_room_for_current matrix sizes x_pre i j output_l_2);
      try exact PreH19; try exact Htotal_len; try exact PreH13; try exact PreH14; lia.
  }
  assert (Hlen_app : (output_size + 1) * 2 =
    Zlength (output_l_2 ++ i :: j :: nil)).
  { rewrite Zlength_app, !Zlength_cons, Zlength_nil. lia. }
  assert (Hcap_next : out_len + 2 + 1 < total * 2 + 2) by lia.
  entailer!.
  - replace (out_len + 1 + 1) with (out_len + 2) by lia.
    rewrite <- app_assoc. simpl.
    cancel.
Qed.

Lemma proof_of_get_row_entail_wit_7_split_goal_1 : get_row_entail_wit_7_split_goal_1.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_7 : get_row_entail_wit_7.
Proof.
  pre_process.
  Exists row_ptr_2 output_l_2.
  entailer!.
Qed.

Lemma proof_of_get_row_entail_wit_8_split_goal_1 : get_row_entail_wit_8_split_goal_1.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_8_split_goal_2 : get_row_entail_wit_8_split_goal_2.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_8_split_goal_spatial : get_row_entail_wit_8_split_goal_spatial.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_8 : get_row_entail_wit_8.
Proof.
  pre_process.
  assert (Hj : j = -1) by lia.
  subst j.
  assert (Hprefix : prefix_state_87 matrix x_pre (i + 1) output_l_2).
  {
    apply scan_state_87_exit_row; auto.
    rewrite PreH16. lia.
  }
  Exists output_l_2.
  pose proof (IntPtrArray2.missing_i_merge_to_full
    lst_pre i rows_pre row_ptr matrix (Znth i matrix nil)) as Hmerge.
  unfold StorePtrAsElement.storeA in Hmerge.
  change (IntPtrArray2.ElemArray.full row_ptr
    (Zlength (Znth i matrix nil)) (Znth i matrix nil))
    with (IntArray.full row_ptr (Zlength (Znth i matrix nil))
      (Znth i matrix nil)) in Hmerge.
  rewrite sizeof_ptr.
  sep_apply Hmerge; try lia.
  rewrite replace_Znth_Znth by lia.
  entailer!.
Qed.

Lemma proof_of_get_row_entail_wit_9_split_goal_1 : get_row_entail_wit_9_split_goal_1.
Proof. Abort.

Lemma proof_of_get_row_entail_wit_9 : get_row_entail_wit_9.
Proof.
  pre_process.
  Exists output_l_2.
  entailer!.
Qed.

Lemma proof_of_get_row_return_wit_1 : get_row_return_wit_1.
Proof.
  pre_process.
  assert (Hi_eq : i = rows_pre) by lia.
  subst i.
  assert (Hspec : problem_87_spec_z matrix x_pre output_l_2).
  {
    apply (prefix_state_87_full_spec matrix x_pre rows_pre output_l_2).
    - rewrite PreH14. reflexivity.
    - exact PreH10.
  }
  Exists output_l_2.
  rewrite PreH5.
  entailer!.
  exact PreH4.
Qed.
