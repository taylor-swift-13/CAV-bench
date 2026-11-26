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
Import naive_C_Rules.
From SimpleC.EE.CAV.verify_20260707_13474617927_p012_longest Require Import p012_longest.
Require Import Logic.LogicGenerator.demo932.Interface.
Require Import SimpleC.StdLib.string_lib.
From SimpleC.EE.QCP_demos_LLM Require Import ptr_array2_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import ptr_array2_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import char_array_strategy_proof.
From SimpleC.StdLib Require Import string_strategy_goal.
From SimpleC.StdLib Require Import string_strategy_proof.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.

Lemma longest_prefix_init :
  forall rows,
    0 <= Zlength rows ->
    longest_prefix_z_12 rows 0 (-1) (-1).
Proof.
  intros rows Hlen.
  unfold longest_prefix_z_12.
  split; [lia |].
  left.
  split; [| split]; reflexivity.
Qed.

Lemma longest_prefix_update_gt :
  forall rows i best_idx best,
    0 <= i < Zlength rows ->
    longest_prefix_z_12 rows i best_idx best ->
    row_len_z_12 (Znth i rows nil) > best ->
    longest_prefix_z_12 rows (i + 1) i (row_len_z_12 (Znth i rows nil)).
Proof.
  intros rows i best_idx best Hi Hprefix Hgt.
  unfold longest_prefix_z_12 in *.
  destruct Hprefix as [Hk Hprefix].
  split; [lia |].
  destruct Hprefix as [H1 | H2].
  + destruct H1 as [Hi0 [Hbi Hbest]].
    subst i.
    right.
    repeat split; try lia; try reflexivity.
    all: intros j Hj; try (assert (j = 0) by lia; subst j; lia).
    all: lia.
  + right.
    destruct H2 as [Hbi [Hlen [Heq [Hle_all Hlt_all]]]].
    repeat split; try lia; try reflexivity.
    all: intros j Hj.
    all: try (assert (j = i \/ j < i) as Hcase by lia;
              destruct Hcase as [Heq_j | Hji];
              [subst j; lia |
               assert (0 <= j < i) as Hji2 by lia;
               pose proof (Hle_all j Hji2) as Hle_j;
               lia]).
    all: try (pose proof (Hlt_all j Hj) as Hlt_j; lia).
    all: lia.
Qed.

Lemma row_len_z_12_nonneg :
  forall row, 0 <= row_len_z_12 row.
Proof.
  intros row.
  unfold row_len_z_12.
  apply string_length_nonneg.
Qed.

Lemma longest_prefix_update_le :
  forall rows i best_idx best,
    0 <= i < Zlength rows ->
    longest_prefix_z_12 rows i best_idx best ->
    row_len_z_12 (Znth i rows nil) <= best ->
    longest_prefix_z_12 rows (i + 1) best_idx best.
Proof.
  intros rows i best_idx best Hi Hprefix Hle.
  unfold longest_prefix_z_12 in *.
  destruct Hprefix as [Hk Hprefix].
  split; [lia |].
  destruct Hprefix as [H1 | H2].
  - destruct H1 as [Hi0 [Hbi Hbest]].
    subst i best_idx best.
    pose proof (row_len_z_12_nonneg (Znth 0 rows nil)) as Hnonneg.
    lia.
  - right.
    destruct H2 as [Hbi [Hlen [Heq [Hle_all Hlt_all]]]].
  repeat split; try lia; try reflexivity.
  all: intros j Hj.
  all: try (assert (j = i \/ j < i) as Hcase by lia;
            destruct Hcase as [Heq_j | Hji];
            [subst j; lia |
             assert (0 <= j < i) as Hji2 by lia;
             pose proof (Hle_all j Hji2) as Hle_j;
             lia]).
  all: try (pose proof (Hlt_all j Hj) as Hlt_j; lia).
  all: lia.
Qed.

Lemma rows_well_formed_row_payload :
  forall rows n i,
    rows_well_formed_12 rows n ->
    0 <= i < n ->
    Znth i rows nil = c_string (row_payload_z_12 (Znth i rows nil)) /\
    valid_string (row_payload_z_12 (Znth i rows nil)) /\
    string_length (row_payload_z_12 (Znth i rows nil)) < INT_MAX.
Proof.
  intros rows n i Hwf Hi.
  unfold rows_well_formed_12 in Hwf.
  destruct Hwf as [Hlen Hwf].
  specialize (Hwf i Hi).
  auto.
Qed.

Lemma c_string_length :
  forall payload,
    Zlength (c_string payload) = string_length payload + 1.
Proof.
  intros payload.
  unfold c_string, string_length.
  rewrite Zlength_app.
  rewrite Zlength_cons.
  rewrite Zlength_nil.
  lia.
Qed.

Lemma store_string_char_array_eq :
  forall p row payload,
    row = c_string payload ->
    CharArray.full p (Zlength row) row = store_string p payload.
Proof.
  intros p row payload Heq.
  unfold store_string.
  rewrite Heq.
  rewrite c_string_length.
  reflexivity.
Qed.

Lemma string_of_list_z_12_length :
  forall l,
    String.length (string_of_list_z_12 l) = List.length l.
Proof.
  intros l.
  induction l as [| z l' IH].
  - reflexivity.
  - simpl.
    lia.
Qed.

Lemma row_string_length_eq :
  forall row,
    String.length (row_string_z_12 row) = Z.to_nat (row_len_z_12 row).
Proof.
  intros row.
  unfold row_string_z_12, row_len_z_12, string_length.
  rewrite string_of_list_z_12_length.
  rewrite Zlength_correct.
  lia.
Qed.

Lemma nth_error_map_some :
  forall {A B : Type} (f : A -> B) (l : list A) (n : nat) (d : A),
    (n < Datatypes.length l)%nat ->
    nth_error (map f l) n = Some (f (nth n l d)).
Proof.
  intros A B f l n d Hlen.
  revert l Hlen.
  induction n as [| n' IH]; intros l Hlen.
  - destruct l; simpl in *; [inversion Hlen | reflexivity].
  - destruct l; simpl in *; [inversion Hlen |].
    apply IH. inversion Hlen; subst; auto with arith.
Qed.

Lemma nth_error_rows_to_strings :
  forall rows i,
    0 <= i < Zlength rows ->
    nth_error (rows_to_strings_z_12 rows) (Z.to_nat i) =
    Some (row_string_z_12 (Znth i rows nil)).
Proof.
  intros rows i Hi.
  unfold rows_to_strings_z_12, Znth.
  apply nth_error_map_some.
  assert (Datatypes.length rows = Z.to_nat (Zlength rows)) as Heq.
  { rewrite Zlength_correct. lia. }
  assert (0 <= Zlength rows) as Hnonneg by (rewrite Zlength_correct; lia).
  rewrite Heq.
  apply (proj1 (Z2Nat.inj_lt i (Zlength rows) (proj1 Hi) Hnonneg)); lia.
Qed.

Lemma longest_prefix_spec_some :
  forall rows n best_idx best,
    0 < n ->
    n = Zlength rows ->
    longest_prefix_z_12 rows n best_idx best ->
    problem_12_spec_some_z rows best_idx.
Proof.
  intros rows n best_idx best Hn Hnrows Hprefix.
  unfold problem_12_spec_some_z, problem_12_spec.
  right.
  exists (row_string_z_12 (Znth best_idx rows nil)).
  exists (Z.to_nat best_idx).
  unfold longest_prefix_z_12 in Hprefix.
  destruct Hprefix as [Hk Hprefix].
  destruct Hprefix as [H | H]; [lia |].
  destruct H as [Hbi [Hlen [Heq [Hle Hlt]]]].
  assert (Datatypes.length (rows_to_strings_z_12 rows) = Z.to_nat n) as Hlen_rows
    by (unfold rows_to_strings_z_12; rewrite map_length; rewrite Hnrows; rewrite Zlength_correct; lia).
  repeat split.
  + rewrite Hlen_rows.
    assert (0 <= 0) as H00 by lia.
    assert (0 <= n) as H0n by lia.
    apply (proj1 (Z2Nat.inj_lt 0 n H00 H0n)); lia.
  + rewrite Hlen_rows.
    assert (0 <= n) as H0n by lia.
    apply (proj1 (Z2Nat.inj_lt best_idx n (proj1 Hlen) H0n)); lia.
  + apply nth_error_rows_to_strings. lia.
  + intros j Hj.
    exists (row_string_z_12 (Znth (Z.of_nat j) rows nil)).
    intros Hnth.
    assert (0 <= Z.of_nat j < n) as Hidx.
    { split; [apply Zle_0_nat |].
      assert (j < Datatypes.length rows)%nat as Hjrows.
      { rewrite <- Hlen_rows in Hj. rewrite Hnrows. rewrite Zlength_correct. lia. }
      apply Nat2Z.inj_lt in Hjrows.
      rewrite Zlength_correct in Hjrows.
      rewrite Hnrows. exact Hjrows. }
    rewrite (nth_error_rows_to_strings rows (Z.of_nat j)) by lia.
    inversion Hnth; subst.
    rewrite row_string_length_eq. rewrite row_string_length_eq.
    apply (proj1 (Z2Nat.inj_le _ _ _ _));
      [unfold row_len_z_12; apply string_length_nonneg |
       unfold row_len_z_12; apply string_length_nonneg |
       apply Hle; lia].
  + intros j Hj.
    exists (row_string_z_12 (Znth (Z.of_nat j) rows nil)).
    intros Hnth.
    assert (0 <= Z.of_nat j < best_idx) as Hidx.
    { split; [apply Zle_0_nat |].
      apply Nat2Z.inj_lt. rewrite <- Hlen_rows. exact Hj. }
    rewrite (nth_error_rows_to_strings rows (Z.of_nat j)) by lia.
    inversion Hnth; subst.
    rewrite row_string_length_eq. rewrite row_string_length_eq.
    apply (proj1 (Z2Nat.inj_lt _ _ _ _));
      [unfold row_len_z_12; apply string_length_nonneg |
       unfold row_len_z_12; apply string_length_nonneg |
       apply Hlt; lia].
Qed.
