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
From SimpleC.EE.CAV.verify_20260620_07411613972_p069_search Require Import p069_search_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p069_search.
Local Open Scope sac.

Lemma proof_of_p069_search_safety_wit_14 : p069_search_safety_wit_14.
Proof.
  pre_process; entailer!.
  all: replace (j - 0) with j by lia; lia.
Qed.

Lemma proof_of_p069_search_entail_wit_1 : p069_search_entail_wit_1.
Proof.
  pre_process.
  Exists (@nil Z) (@nil Z).
  unfold search_outer_state_69, prefix_69, seen_values_69,
    seen_values_aux_69, counts_for_values_69, search_prefix_69,
    search_impl.
  entailer!.
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval_2 lst_size_pre).
  sep_apply_l_atomic (IntArray.undef_full_to_undef_seg retval lst_size_pre).
  rewrite (IntArray.seg_empty retval 0 0).
  rewrite (IntArray.seg_empty retval_2 0 0).
  entailer!.
Qed.

Lemma proof_of_p069_search_entail_wit_2 : p069_search_entail_wit_2.
Proof.
  pre_process.
  Exists cnts_l_2 vals_l_2.
  prop_apply IntArray.full_Zlength.
  Intros.
  unfold search_int_range_69 in H12.
  pose proof (H12 i ltac:(lia)).
  entailer!.
Qed.

Lemma proof_of_p069_search_entail_wit_3 : p069_search_entail_wit_3.
Proof.
  pre_process.
  Exists cnts_l_2 vals_l_2.
  prop_apply IntArray.full_Zlength.
  Intros.
  unfold search_outer_state_69 in H10.
  destruct H10 as [Hi [Hvals [Hcnts Hmax]]].
  unfold search_inner_state_69.
  entailer!.
  - apply Zlength_nonneg.
  - rewrite Hcnts, Hvals. reflexivity.
Qed.

Lemma proof_of_p069_search_entail_wit_4 : p069_search_entail_wit_4.
Proof.
  pre_process.
  Exists cnts_l_2 vals_l_2.
  replace (j_v - 0) with j_v in H by lia.
  assert (Hcnt_bound_4: forall x l, 0 <= zcount_69 x l <= Zlength l).
  { intros x l. unfold zcount_69. rewrite Zlength_correct.
    induction l as [|hd tl IH]; simpl.
    - lia.
    - destruct (Z.eqb x hd); simpl; lia. }
  assert (Hmap_bound_4: forall idx vals0 prefix,
    0 <= idx < Zlength vals0 ->
    0 <= Znth idx (counts_for_values_69 vals0 prefix) 0 <= Zlength prefix).
  { intros idx vals0 prefix Hidx.
    unfold counts_for_values_69.
    revert idx Hidx.
    induction vals0 as [|hd tl IH]; intros idx Hidx; simpl in *.
    - rewrite Zlength_nil in Hidx. lia.
    - rewrite Zlength_cons in Hidx.
      destruct (Z.eq_dec idx 0) as [Heq|Hneq].
      + subst. rewrite Znth0_cons. apply Hcnt_bound_4.
      + rewrite Znth_cons by lia. apply IH. lia. }
  assert (Hupd_ge_4: forall fuel x vals0 cnts0 idx,
    Z.of_nat fuel <= idx -> 0 <= idx ->
    Znth idx (update_first_count_69 fuel x vals0 cnts0) 0 =
    Znth idx cnts0 0).
  { induction fuel as [|fuel IHfuel]; intros x vals0 cnts0 idx Hfuel Hidx; simpl; auto.
    destruct vals0 as [|hd tl]; auto.
    destruct cnts0 as [|ch ct]; auto.
    destruct (Z.eqb x hd); simpl.
    - rewrite !Znth_cons by lia. reflexivity.
    - rewrite !Znth_cons by lia. apply IHfuel; lia. }
  unfold search_inner_state_69 in H14.
  destruct H14 as [Hi [Hj [Hvals [Hcnts [Hhas Hmax]]]]].
  subst vals_l_2.
  rewrite Hcnts in *.
  erewrite Hupd_ge_4.
  2: { replace (Z.of_nat (Z.to_nat j_v)) with j_v by (symmetry; apply Z2Nat.id; lia); lia. }
  2: { lia. }
  pose proof (Hmap_bound_4 j_v (seen_values_69 (prefix_69 input_l i))
    (prefix_69 input_l i) ltac:(lia)) as Hb.
  unfold prefix_69 in Hb.
  rewrite Zlength_sublist0 in Hb by lia.
  entailer!.
  - unfold search_inner_state_69. entailer!.
  - unfold prefix_69. lia.
Qed.
