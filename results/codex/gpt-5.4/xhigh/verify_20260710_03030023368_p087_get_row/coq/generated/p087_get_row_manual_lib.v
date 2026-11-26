Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Lia.
Import ListNotations.

From AUXLib Require Import ListLib.
From SimpleC.EE.CAV.verify_20260710_03030023368_p087_get_row Require Import p087_get_row.

Lemma in_collect_coords_row :
  forall row r c x p,
    In p (collect_coords_row row r c x) ->
    fst p = r /\ snd p >= c.
Proof.
  induction row as [|h t IH]; intros r c x p Hin; simpl in Hin.
  - contradiction.
  - destruct (Z.eqb h x) eqn:Heq.
    + destruct Hin as [Hp | Hin].
      * inversion Hp; subst; simpl; split; lia.
      * specialize (IH r (Z.succ c) x p Hin) as [Hfst Hsnd].
        split; lia.
    + specialize (IH r (Z.succ c) x p Hin) as [Hfst Hsnd].
      split; lia.
Qed.

Lemma in_collect_all_coords :
  forall rows r x p,
    In p (collect_all_coords rows r x) ->
    fst p >= r.
Proof.
  induction rows as [|row rest IH]; intros r x p Hin; simpl in Hin.
  - contradiction.
  - apply in_app_or in Hin.
    destruct Hin as [Hin | Hin].
    + specialize (in_collect_coords_row row r 0 x p Hin) as [Hfst _].
      lia.
    + specialize (IH (Z.succ r) x p Hin).
      lia.
Qed.

Lemma insert_coord_preserves_lower_bound :
  forall coord l p r,
    fst coord > r ->
    (forall q, In q l -> fst q > r) ->
    In p (insert_coord coord l) ->
    fst p > r.
Proof.
  induction l as [|a l IH]; intros p r Hcoord Hgt Hin; simpl in Hin.
  - destruct Hin as [Hp | []]. inversion Hp; subst; simpl; lia.
  - destruct (Z.ltb (fst coord) (fst a)) eqn:Hrow_lt.
    + simpl in Hin. destruct Hin as [Hp | Hin].
      * inversion Hp; subst; simpl; lia.
      * specialize (Hgt p Hin). lia.
    + destruct (Z.eqb (fst coord) (fst a)) eqn:Hrow_eq.
      * destruct (Z.ltb (snd a) (snd coord)) eqn:Hcol_lt.
        -- simpl in Hin. destruct Hin as [Hp | Hin].
           ++ inversion Hp; subst; simpl; lia.
           ++ specialize (Hgt p Hin). lia.
        -- simpl in Hin. destruct Hin as [Hp | Hin].
           ++ specialize (Hgt a (or_introl eq_refl)).
              inversion Hp; subst; simpl in *; lia.
           ++ eapply IH; [exact Hcoord | | exact Hin].
              intros q Hinq. apply Hgt. right. exact Hinq.
      * simpl in Hin. destruct Hin as [Hp | Hin].
        -- specialize (Hgt a (or_introl eq_refl)).
           inversion Hp; subst; simpl in *; lia.
        -- eapply IH; [exact Hcoord | | exact Hin].
           intros q Hinq. apply Hgt. right. exact Hinq.
Qed.

Lemma all_fst_gt_sort_coords :
  forall l r p,
    (forall q, In q l -> fst q > r) ->
    In p (sort_coords l) ->
    fst p > r.
Proof.
  induction l as [|a l IH]; intros r p Hgt Hin; simpl in Hin.
  - contradiction.
  - eapply insert_coord_preserves_lower_bound.
    + apply Hgt. left. reflexivity.
    + intros q Hinq.
      eapply IH.
      * intros q0 Hinq0. apply Hgt. right. exact Hinq0.
      * exact Hinq.
    + exact Hin.
Qed.

Lemma length_insert_coord :
  forall coord l,
    length (insert_coord coord l) = S (length l).
Proof.
  intros coord l.
  induction l as [|a l IH]; simpl.
  - reflexivity.
  - destruct (Z.ltb (fst coord) (fst a)) eqn:Hrow_lt.
    + reflexivity.
    + destruct (Z.eqb (fst coord) (fst a)) eqn:Hrow_eq.
      * destruct (Z.ltb (snd a) (snd coord)) eqn:Hcol_lt.
        -- reflexivity.
        -- simpl. rewrite IH. reflexivity.
      * simpl. rewrite IH. reflexivity.
Qed.

Lemma Zlength_sort_coords :
  forall coords,
    Zlength (sort_coords coords) = Zlength coords.
Proof.
  induction coords as [|coord rest IH]; simpl.
  - reflexivity.
  - rewrite Zlength_cons.
    rewrite Zlength_correct.
    rewrite length_insert_coord.
    rewrite Zlength_correct in IH.
    lia.
Qed.

Lemma Zlength_collect_coords_row_le :
  forall row r c x,
    Zlength (collect_coords_row row r c x) <= Zlength row.
Proof.
  induction row as [|h t IH]; intros r c x; simpl.
  - reflexivity.
  - rewrite Zlength_cons.
    specialize (IH r (Z.succ c) x).
    destruct (Z.eqb h x); simpl.
    + rewrite Zlength_cons. lia.
    + lia.
Qed.

Lemma fold_left_Zadd_acc :
  forall l acc,
    fold_left Z.add l acc = acc + fold_left Z.add l 0.
Proof.
  induction l as [|a l IH]; intros acc; simpl.
  - lia.
  - rewrite IH.
    rewrite IH with (acc := a).
    lia.
Qed.

Lemma Zlength_collect_all_coords_le :
  forall rows r x,
    Zlength (collect_all_coords rows r x) <=
      fold_left Z.add (map (fun row => Zlength row) rows) 0.
Proof.
  induction rows as [|row rest IH]; intros r x; simpl.
  - reflexivity.
  - rewrite Zlength_app.
    specialize (Zlength_collect_coords_row_le row r 0 x) as Hrow.
    specialize (IH (Z.succ r) x).
    rewrite fold_left_Zadd_acc.
    lia.
Qed.

Lemma in_collect_coords_row_desc :
  forall row r c x p,
    In p (collect_coords_row_desc_87 row r c x) ->
    fst p = r /\ snd p >= c.
Proof.
  induction row as [|h t IH]; intros r c x p Hin; simpl in Hin.
  - contradiction.
  - apply in_app_or in Hin.
    destruct Hin as [Hin | Hin].
    + specialize (IH r (Z.succ c) x p Hin) as [Hfst Hsnd].
      split; lia.
    + destruct (h =? x) eqn:Heq; simpl in Hin.
      * destruct Hin as [Hp | []].
        inversion Hp; subst; simpl; split; lia.
      * contradiction.
Qed.

Lemma insert_coord_after_prefix :
  forall prefix later r c,
    (forall p, In p prefix -> fst p = r /\ snd p > c) ->
    (forall p, In p later -> fst p > r) ->
    insert_coord (r, c) (prefix ++ later) = prefix ++ (r, c) :: later.
Proof.
  induction prefix as [|a prefix IH]; intros later r c Hprefix Hlater; simpl.
  - destruct later as [|b later].
    + reflexivity.
    + specialize (Hlater b (or_introl eq_refl)).
      simpl.
      assert (Hr : (r <? fst b) = true) by (apply Z.ltb_lt; lia).
      rewrite Hr.
      reflexivity.
  - destruct (Hprefix a (or_introl eq_refl)) as [Hfst Hsnd].
    simpl.
    assert (Hlt1 : (r <? fst a) = false) by (apply Z.ltb_ge; lia).
    rewrite Hlt1.
    assert (Heq1 : (r =? fst a) = true) by (apply Z.eqb_eq; lia).
    rewrite Heq1.
    assert (Hlt2 : (snd a <? c) = false) by (apply Z.ltb_ge; lia).
    rewrite Hlt2.
    f_equal.
    apply IH.
    + intros p Hp. apply Hprefix. right. exact Hp.
    + exact Hlater.
Qed.

Lemma sort_coords_collect_coords_row_append :
  forall row r c x later,
    (forall p, In p later -> fst p > r) ->
    sort_coords (collect_coords_row row r c x ++ later) =
    collect_coords_row_desc_87 row r c x ++ sort_coords later.
Proof.
  induction row as [|h t IH]; intros r c x later Hlater; simpl.
  - reflexivity.
  - destruct (Z.eqb h x) eqn:Heq.
    + simpl.
      rewrite IH by exact Hlater.
      rewrite insert_coord_after_prefix with
        (prefix := collect_coords_row_desc_87 t r (Z.succ c) x)
        (later := sort_coords later).
      * rewrite <- app_assoc. simpl. reflexivity.
      * intros p Hp.
        specialize (in_collect_coords_row_desc t r (Z.succ c) x p Hp) as [Hfst Hsnd].
        split; lia.
      * intros p Hp.
        eapply all_fst_gt_sort_coords.
        -- exact Hlater.
        -- exact Hp.
    + specialize (IH r (Z.succ c) x later Hlater).
      simpl.
      rewrite app_nil_r.
      exact IH.
Qed.

Lemma sort_coords_collect_all_coords_desc :
  forall rows r x,
    sort_coords (collect_all_coords rows r x) =
    collect_all_coords_desc_87 rows r x.
Proof.
  induction rows as [|row rest IH]; intros r x; simpl.
  - reflexivity.
  - rewrite sort_coords_collect_coords_row_append.
    + rewrite IH. reflexivity.
    + intros p Hp.
      specialize (in_collect_all_coords rest (Z.succ r) x p Hp).
      lia.
Qed.

Lemma collect_all_coords_desc_app_single :
  forall rows row r x,
    collect_all_coords_desc_87 (rows ++ [row]) r x =
    collect_all_coords_desc_87 rows r x ++
    collect_coords_row_desc_87 row (r + Z.of_nat (length rows)) 0 x.
  Proof.
  induction rows as [|a rows IH]; intros row r x; simpl.
  - rewrite app_nil_r.
    replace (r + 0) with r by lia.
    reflexivity.
  - rewrite IH.
    replace (Z.succ r + Z.of_nat (length rows)) with
      (r + Z.pos (Pos.of_succ_nat (length rows))) by lia.
    rewrite app_assoc.
    reflexivity.
Qed.

Lemma flatten_coords_87_app :
  forall coords1 coords2,
    flatten_coords_87 (coords1 ++ coords2) =
    flatten_coords_87 coords1 ++ flatten_coords_87 coords2.
Proof.
  induction coords1 as [|[r c] rest IH]; intros coords2; simpl.
  - reflexivity.
  - rewrite IH.
    reflexivity.
Qed.

Lemma Zlength_flatten_coords_87 :
  forall coords,
    Zlength (flatten_coords_87 coords) = 2 * Zlength coords.
Proof.
  induction coords as [|[r c] rest IH]; simpl.
  - reflexivity.
  - rewrite !Zlength_cons, IH.
    assert (0 <= Zlength rest) by apply Zlength_nonneg.
    destruct (Zlength rest) eqn:Hlen; cbn in *; lia.
Qed.

Lemma skipn_head :
  forall {A : Type} (d : A) (n : nat) (l : list A),
    (n < length l)%nat ->
    skipn n l = nth n l d :: skipn (S n) l.
Proof.
  intros A d n l Hn.
  rewrite (firstn_skipSn d n l) at 1 by exact Hn.
  assert (Hlen_firstn : length (firstn n l) = n).
  {
    rewrite length_firstn.
    lia.
  }
  rewrite skipn_app.
  rewrite skipn_all2 by (rewrite Hlen_firstn; lia).
  simpl.
  rewrite Hlen_firstn.
  replace (n - n)%nat with 0%nat by lia.
  simpl.
  reflexivity.
Qed.

Lemma row_desc_after_miss :
  forall row r j x,
    0 <= j < Zlength row ->
    Znth j row 0 <> x ->
    row_desc_after_87 row r (j - 1) x = row_desc_after_87 row r j x.
Proof.
  intros row r j x Hj Hneq.
  unfold row_desc_after_87.
  replace (j - 1 + 1) with j by lia.
  replace (Z.to_nat (j + 1)) with (S (Z.to_nat j)) by lia.
  rewrite skipn_head with (d := 0).
  - simpl.
    unfold Znth in Hneq.
    apply Z.eqb_neq in Hneq.
    rewrite Hneq.
    replace (j + 1) with (Z.succ j) by lia.
    rewrite app_nil_r.
    reflexivity.
  - rewrite Zlength_correct in Hj.
    lia.
Qed.

Lemma row_desc_after_hit :
  forall row r j x,
    0 <= j < Zlength row ->
    Znth j row 0 = x ->
    row_desc_after_87 row r (j - 1) x = row_desc_after_87 row r j x ++ [(r, j)].
Proof.
  intros row r j x Hj Heq.
  unfold row_desc_after_87.
  replace (j - 1 + 1) with j by lia.
  replace (Z.to_nat (j + 1)) with (S (Z.to_nat j)) by lia.
  rewrite skipn_head with (d := 0).
  - simpl.
    unfold Znth in Heq.
    apply Z.eqb_eq in Heq.
    rewrite Heq.
    replace (j + 1) with (Z.succ j) by lia.
    reflexivity.
  - rewrite Zlength_correct in Hj.
    lia.
Qed.

Lemma row_desc_after_end :
  forall row r x,
    row_desc_after_87 row r (Zlength row - 1) x = [].
Proof.
  intros row r x.
  unfold row_desc_after_87.
  replace (Zlength row - 1 + 1) with (Zlength row) by lia.
  replace (Z.to_nat (Zlength row)) with (length row).
  - replace (skipn (length row) row) with (@nil Z).
    + reflexivity.
    + rewrite skipn_all. reflexivity.
  - rewrite Zlength_correct.
    rewrite Nat2Z.id.
    reflexivity.
Qed.

Lemma row_desc_after_before_start :
  forall row r x,
    row_desc_after_87 row r (-1) x = collect_coords_row_desc_87 row r 0 x.
Proof.
  intros row r x.
  unfold row_desc_after_87.
  change (Z.to_nat (-1 + 1)) with 0%nat.
  rewrite skipn_O.
  reflexivity.
Qed.

Lemma Zlength_collect_coords_row_desc_le :
  forall row r c x,
    Zlength (collect_coords_row_desc_87 row r c x) <= Zlength row.
Proof.
  induction row as [|h t IH]; intros r c x; simpl.
  - reflexivity.
  - specialize (IH r (Z.succ c) x).
    rewrite Zlength_app.
    rewrite Zlength_cons.
    destruct (h =? x); simpl.
    + rewrite Zlength_cons.
      change (Zlength (@nil (Z * Z))) with 0.
      lia.
    + change (Zlength (@nil (Z * Z))) with 0.
      lia.
Qed.

Lemma Zlength_row_desc_after_le :
  forall row r j x,
    0 <= j + 1 <= Zlength row ->
    Zlength (row_desc_after_87 row r j x) <= Zlength row - (j + 1).
Proof.
  intros row r j x Hj.
  unfold row_desc_after_87.
  eapply Z.le_trans.
  - apply Zlength_collect_coords_row_desc_le.
  - rewrite Zlength_correct.
    rewrite length_skipn.
    assert (Hle_nat : (Z.to_nat (j + 1) <= length row)%nat).
    {
      apply Nat2Z.inj_le.
      rewrite Z2Nat.id by lia.
      rewrite Zlength_correct in Hj.
      lia.
    }
    rewrite Nat2Z.inj_sub by exact Hle_nat.
    rewrite Zlength_correct.
    rewrite Z2Nat.id by lia.
    lia.
Qed.

Lemma row_desc_after_hit_room :
  forall row r j x,
    0 <= j < Zlength row ->
    Znth j row 0 = x ->
    Zlength (row_desc_after_87 row r j x) + 1 <= Zlength row.
Proof.
  intros row r j x Hj Heq.
  eapply Z.le_trans.
  - apply Z.add_le_mono_r.
    apply Zlength_row_desc_after_le.
    lia.
  - lia.
Qed.

Lemma scan_state_init_from_prefix :
  forall rows x i output,
    0 <= i ->
    i < Zlength rows ->
    prefix_state_87 rows x i output ->
    scan_state_87 rows x i (Zlength (Znth i rows nil) - 1) output.
Proof.
  intros rows x i output Hi0 Hi Hi_prefix.
  unfold prefix_state_87 in Hi_prefix.
  unfold scan_state_87.
  assert (Hlt : (i <? Zlength rows) = true) by (apply Z.ltb_lt; lia).
  rewrite Hlt.
  rewrite Hi_prefix.
  unfold scan_coords_87.
  rewrite row_desc_after_end.
  simpl.
  rewrite app_nil_r.
  reflexivity.
Qed.

Lemma scan_state_miss_step :
  forall rows x i j output,
    0 <= i < Zlength rows ->
    0 <= j ->
    j < Zlength (Znth i rows nil) ->
    Znth j (Znth i rows nil) 0 <> x ->
    scan_state_87 rows x i j output ->
    scan_state_87 rows x i (j - 1) output.
Proof.
  intros rows x i j output Hi Hj0 Hjlen Hneq Hscan.
  unfold scan_state_87 in *.
  assert (Hlt : (i <? Zlength rows) = true) by (apply Z.ltb_lt; lia).
  rewrite Hlt in Hscan.
  rewrite Hlt.
  rewrite Hscan.
  unfold scan_coords_87.
  rewrite row_desc_after_miss by lia.
  reflexivity.
Qed.

Lemma scan_state_hit_step :
  forall rows x i j output,
    0 <= i < Zlength rows ->
    0 <= j ->
    j < Zlength (Znth i rows nil) ->
    Znth j (Znth i rows nil) 0 = x ->
    scan_state_87 rows x i j output ->
    scan_state_87 rows x i (j - 1) (output ++ [i; j]).
Proof.
  intros rows x i j output Hi Hj0 Hjlen Heq Hscan.
  unfold scan_state_87 in *.
  assert (Hlt : (i <? Zlength rows) = true) by (apply Z.ltb_lt; lia).
  rewrite Hlt in Hscan.
  rewrite Hlt.
  rewrite Hscan.
  unfold scan_coords_87.
  rewrite row_desc_after_hit by lia.
  rewrite app_assoc.
  rewrite (flatten_coords_87_app
             (sort_coords (collect_all_coords (firstn (Z.to_nat i) rows) 0 x) ++
              row_desc_after_87 (Znth i rows nil) i j x)
             [(i, j)]).
  simpl.
  reflexivity.
Qed.

Lemma scan_state_exit_to_prefix :
  forall rows x i j output,
    0 <= i ->
    i < Zlength rows ->
    -1 <= j ->
    j < 0 ->
    scan_state_87 rows x i j output ->
    prefix_state_87 rows x (i + 1) output.
Proof.
  intros rows x i j output Hi0 Hi Hjlow Hjhigh Hscan.
  assert (Hj : j = -1) by lia.
  subst j.
  unfold scan_state_87 in Hscan.
  assert (Hlt : (i <? Zlength rows) = true) by (apply Z.ltb_lt; lia).
  rewrite Hlt in Hscan.
  unfold prefix_state_87.
  rewrite Hscan.
  unfold scan_coords_87.
  rewrite sort_coords_collect_all_coords_desc.
  rewrite row_desc_after_before_start.
  assert (Hfirstn :
    firstn (Z.to_nat (i + 1)) rows =
      firstn (Z.to_nat i) rows ++ [Znth i rows nil]).
  {
    rewrite Zlength_correct in Hi.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    assert (Hskip :
      skipn (Z.to_nat i) rows =
      nth (Z.to_nat i) rows nil :: skipn (S (Z.to_nat i)) rows).
    { apply skipn_head. lia. }
    assert (Hlen_firstn :
      length (firstn (Z.to_nat i) rows) = Z.to_nat i).
    { rewrite length_firstn. lia. }
    rewrite <- (firstn_skipn (Z.to_nat i) rows) at 1.
    rewrite Hskip.
    replace (S (Z.to_nat i)) with (length (firstn (Z.to_nat i) rows) + 1)%nat
      by (rewrite Hlen_firstn; lia).
    rewrite firstn_app_2.
    simpl.
    reflexivity.
  }
  rewrite Hfirstn.
  rewrite sort_coords_collect_all_coords_desc.
  rewrite collect_all_coords_desc_app_single.
  simpl.
  rewrite length_firstn.
  assert (Hnatle : (Z.to_nat i <= length rows)%nat).
  {
    rewrite Zlength_correct in Hi.
    apply Nat2Z.inj_le.
    rewrite Z2Nat.id by lia.
    lia.
  }
  rewrite Nat.min_l by exact Hnatle.
  rewrite Z2Nat.id by lia.
  reflexivity.
Qed.

Lemma firstn_succ_Znth :
  forall {A : Type} (d : A) (rows : list A) i,
    0 <= i < Zlength rows ->
    firstn (Z.to_nat (i + 1)) rows =
      firstn (Z.to_nat i) rows ++ [Znth i rows d].
Proof.
  intros A d rows i Hi.
  rewrite Zlength_correct in Hi.
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
  assert (Hskip :
    skipn (Z.to_nat i) rows =
      nth (Z.to_nat i) rows d :: skipn (S (Z.to_nat i)) rows).
  { apply skipn_head. lia. }
  assert (Hlen_firstn :
    length (firstn (Z.to_nat i) rows) = Z.to_nat i).
  { rewrite length_firstn. lia. }
  rewrite <- (firstn_skipn (Z.to_nat i) rows) at 1.
  rewrite Hskip.
  replace (S (Z.to_nat i)) with (length (firstn (Z.to_nat i) rows) + 1)%nat
    by (rewrite Hlen_firstn; lia).
  rewrite firstn_app_2.
  simpl.
  reflexivity.
Qed.

Lemma fold_left_Zadd_nonneg_acc :
  forall l acc,
    (forall z, In z l -> 0 <= z) ->
    acc <= fold_left Z.add l acc.
Proof.
  induction l as [|a l IH]; intros acc Hnonneg; simpl.
  - lia.
  - assert (Ha : 0 <= a) by (apply Hnonneg; left; reflexivity).
    specialize (IH (acc + a)).
    assert (Htail : acc + a <= fold_left Z.add l (acc + a)).
    {
      apply IH.
      intros z Hz.
      apply Hnonneg.
      right.
      exact Hz.
    }
    lia.
Qed.

Lemma total_cells_prefix_step :
  forall rows sizes i,
    row_sizes_match_87 rows sizes ->
    0 <= i < Zlength rows ->
    total_cells_prefix_87 rows (i + 1) =
      total_cells_prefix_87 rows i + Znth i sizes 0.
Proof.
  intros rows sizes i [_ Hmatch] Hi.
  unfold total_cells_prefix_87.
  rewrite firstn_succ_Znth with (d := nil) by exact Hi.
  rewrite map_app.
  rewrite fold_left_app.
  simpl.
  rewrite Hmatch by exact Hi.
  lia.
Qed.

Lemma total_cells_prefix_mono :
  forall rows i j,
    0 <= i <= j ->
    j <= Zlength rows ->
    total_cells_prefix_87 rows i <= total_cells_prefix_87 rows j.
Proof.
  intros rows i j Hij Hjlen.
  unfold total_cells_prefix_87.
  assert (Hij_nat : (Z.to_nat i <= Z.to_nat j)%nat).
  {
    apply Nat2Z.inj_le.
    rewrite !Z2Nat.id by lia.
    lia.
  }
  rewrite <- (firstn_skipn (Z.to_nat i) (firstn (Z.to_nat j) rows)) at 1.
  rewrite firstn_firstn.
  rewrite Nat.min_l by exact Hij_nat.
  rewrite map_app.
  rewrite fold_left_app.
  apply fold_left_Zadd_nonneg_acc.
  intros z Hz.
  apply in_map_iff in Hz.
  destruct Hz as [row [Hz Hin]].
  subst z.
  apply Zlength_nonneg.
Qed.

Lemma prefix_state_zero :
  forall rows x,
    prefix_state_87 rows x 0 [].
Proof.
  intros rows x.
  unfold prefix_state_87.
  simpl.
  reflexivity.
Qed.

Lemma prefix_state_done_spec_z :
  forall rows x output,
    prefix_state_87 rows x (Zlength rows) output ->
    problem_87_spec_z rows x output.
Proof.
  intros rows x output Hprefix.
  unfold prefix_state_87 in Hprefix.
  unfold problem_87_spec_z, problem_87_spec.
  exists (sort_coords (collect_all_coords rows 0 x)).
  split.
  - reflexivity.
  - rewrite Hprefix.
    replace (Z.to_nat (Zlength rows)) with (length rows).
    + rewrite firstn_all.
      reflexivity.
    + rewrite Zlength_correct.
      rewrite Nat2Z.id.
      reflexivity.
Qed.

Lemma collect_all_coords_prefix_le :
  forall rows x i,
    0 <= i <= Zlength rows ->
    Zlength (collect_all_coords (firstn (Z.to_nat i) rows) 0 x) <=
      total_cells_prefix_87 rows i.
Proof.
  intros rows x i Hi.
  unfold total_cells_prefix_87.
  apply Zlength_collect_all_coords_le.
Qed.

Lemma scan_state_hit_room :
  forall rows sizes x i j output,
    row_sizes_match_87 rows sizes ->
    0 <= i < Zlength rows ->
    0 <= j < Zlength (Znth i rows nil) ->
    Znth j (Znth i rows nil) 0 = x ->
    scan_state_87 rows x i j output ->
    Zlength output + 2 <= total_cells_prefix_87 rows (Zlength rows) * 2.
Proof.
  intros rows sizes x i j output Hmatch Hi Hj Heq Hscan.
  unfold scan_state_87 in Hscan.
  assert (Hlt : (i <? Zlength rows) = true) by (apply Z.ltb_lt; lia).
  rewrite Hlt in Hscan.
  subst output.
  rewrite Zlength_flatten_coords_87.
  unfold scan_coords_87.
  rewrite Zlength_app.
  rewrite Zlength_sort_coords.
  assert (Hprefix :
    Zlength (collect_all_coords (firstn (Z.to_nat i) rows) 0 x) <=
      total_cells_prefix_87 rows i).
  { apply collect_all_coords_prefix_le. lia. }
  assert (Hrow :
    Zlength (row_desc_after_87 (Znth i rows nil) i j x) + 1 <=
      Zlength (Znth i rows nil)).
  { eapply row_desc_after_hit_room; eauto. }
  assert (Hstep :
    total_cells_prefix_87 rows (i + 1) =
      total_cells_prefix_87 rows i + Zlength (Znth i rows nil)).
  {
    rewrite total_cells_prefix_step with (sizes := sizes); auto.
    destruct Hmatch as [_ Hlen].
    rewrite Hlen by exact Hi.
    reflexivity.
  }
  assert (Hmono :
    total_cells_prefix_87 rows (i + 1) <= total_cells_prefix_87 rows (Zlength rows)).
  { apply total_cells_prefix_mono; lia. }
  rewrite Hstep in Hmono.
  lia.
Qed.
