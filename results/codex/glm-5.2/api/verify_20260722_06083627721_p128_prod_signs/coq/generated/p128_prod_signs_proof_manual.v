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
From SimpleC.EE.CAV.verify_20260722_06083627721_p128_prod_signs Require Import p128_prod_signs_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p128_prod_signs.
Local Open Scope sac.

(* ===== Helper lemmas ===== *)

Lemma fold_right_Zadd_app : forall (l1 l2 : list Z),
  fold_right Z.add 0 (l1 ++ l2) = fold_right Z.add 0 l1 + fold_right Z.add 0 l2.
Proof.
  intros l1 l2. induction l1 as [|a l1].
  - simpl. lia.
  - change (fold_right Z.add 0 ((a :: l1) ++ l2)) with (Z.add a (fold_right Z.add 0 (l1 ++ l2))).
    change (fold_right Z.add 0 (a :: l1)) with (Z.add a (fold_right Z.add 0 l1)).
    rewrite IHl1. rewrite Z.add_assoc. reflexivity.
Qed.

Lemma fold_right_Zmul_app : forall (l1 l2 : list Z),
  fold_right Z.mul 1 (l1 ++ l2) = fold_right Z.mul 1 l1 * fold_right Z.mul 1 l2.
Proof.
  intros l1 l2. induction l1 as [|a l1].
  - change (fold_right Z.mul 1 ([] ++ l2)) with (fold_right Z.mul 1 l2).
    change (fold_right Z.mul 1 []) with 1.
    rewrite Z.mul_1_l. reflexivity.
  - change (fold_right Z.mul 1 ((a :: l1) ++ l2)) with (Z.mul a (fold_right Z.mul 1 (l1 ++ l2))).
    change (fold_right Z.mul 1 (a :: l1)) with (Z.mul a (fold_right Z.mul 1 l1)).
    rewrite IHl1. rewrite Z.mul_assoc. reflexivity.
Qed.

Lemma fold_right_Zmul_sgn_bounded : forall l,
  -1 <= fold_right Z.mul 1 (map Z.sgn l) <= 1.
Proof.
  induction l.
  - simpl. lia.
  - change (fold_right Z.mul 1 (map Z.sgn (a :: l))) with (Z.sgn a * fold_right Z.mul 1 (map Z.sgn l)).
    destruct a.
    + change (Z.sgn Z0) with 0. rewrite Z.mul_0_l. lia.
    + change (Z.sgn (Zpos p)) with 1. rewrite Z.mul_1_l. destruct IHl as [Hlo Hhi]. lia.
    + change (Z.sgn (Zneg p)) with (Z.opp 1). rewrite Z.mul_opp_l, Z.mul_1_l. destruct IHl as [Hlo Hhi]. lia.
Qed.

Lemma sum_abs_prefix_step : forall (i : Z) (l : list Z),
  0 <= i < Zlength l ->
  sum_abs_prefix (i + 1) l = sum_abs_prefix i l + Z.abs (Znth i l 0).
Proof.
  intros i l Hi.
  unfold sum_abs_prefix.
  rewrite (sublist_split 0 (i + 1) i l) by lia.
  rewrite (sublist_single 0 i l) by lia.
  rewrite map_app.
  rewrite fold_right_Zadd_app.
  change (map Z.abs (cons (Znth i l 0) nil)) with (cons (Z.abs (Znth i l 0)) nil).
  change (fold_right Z.add 0 (cons (Z.abs (Znth i l 0)) nil)) with (Z.abs (Znth i l 0) + 0).
  rewrite Z.add_0_r. reflexivity.
Qed.

Lemma prod_sgn_prefix_step : forall (i : Z) (l : list Z),
  0 <= i < Zlength l ->
  prod_sgn_prefix (i + 1) l = prod_sgn_prefix i l * Z.sgn (Znth i l 0).
Proof.
  intros i l Hi.
  unfold prod_sgn_prefix.
  rewrite (sublist_split 0 (i + 1) i l) by lia.
  rewrite (sublist_single 0 i l) by lia.
  rewrite map_app.
  rewrite fold_right_Zmul_app.
  change (map Z.sgn (cons (Znth i l 0) nil)) with (cons (Z.sgn (Znth i l 0)) nil).
  change (fold_right Z.mul 1 (cons (Z.sgn (Znth i l 0)) nil)) with (Z.sgn (Znth i l 0) * 1).
  rewrite Z.mul_1_r. reflexivity.
Qed.

Lemma prod_sgn_prefix_bounded : forall (i : Z) (l : list Z),
  0 <= i <= Zlength l ->
  -1 <= prod_sgn_prefix i l <= 1.
Proof.
  intros i l Hi. unfold prod_sgn_prefix. apply fold_right_Zmul_sgn_bounded.
Qed.

Lemma sublist_all : forall (l : list Z),
  sublist 0 (Zlength l) l = l.
Proof.
  intros l. unfold sublist. simpl.
  rewrite Zlength_correct. rewrite firstn_all2 by lia. reflexivity.
Qed.

(* ===== Witness proofs ===== *)

Lemma proof_of_abs_return_wit_1 : abs_return_wit_1.
Proof.
  intros x_pre.
  repeat (split_pure_spatial || split_pures).
  - Intros_p Hge. Intros_p Hmin. Intros_p Hmax. cancel.
  - Intros_p Hge. Intros_p Hmin. Intros_p Hmax. dump_pre_spatial.
    change (x_pre = Z.abs x_pre). symmetry. apply Z.abs_eq. lia.
Qed.

Lemma proof_of_abs_return_wit_2 : abs_return_wit_2.
Proof.
  intros x_pre.
  repeat (split_pure_spatial || split_pures).
  - Intros_p Hlt. Intros_p Hmin. Intros_p Hmax. cancel.
  - Intros_p Hlt. Intros_p Hmin. Intros_p Hmax. dump_pre_spatial.
    change (- x_pre = Z.abs x_pre). symmetry. apply Z.abs_neq. lia.
Qed.

Lemma proof_of_p128_prod_signs_partial_solve_wit_2_pure : p128_prod_signs_partial_solve_wit_2_pure.
Proof.
  intros arr_size_pre arr_pre input_l sum prods i.
  Intros_p Hilt. Intros_p Hszlo. Intros_p Hszhi. Intros_p Hszneq0.
  Intros_p Hszlen. Intros_p Hintrange. Intros_p Hilo. Intros_p Hihi.
  Intros_p Hprefix.
  unfold prod_signs_int_range in Hintrange.
  destruct Hintrange as [Helem Hsumrange].
  assert (Hb : INT_MIN < Znth i input_l 0 <= INT_MAX) by (apply Helem; lia).
  split_pures.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p128_prod_signs_safety_wit_7 : p128_prod_signs_safety_wit_7.
Proof.
  intros arr_size_pre arr_pre input_l sum prods i retval.
  Intros_p Hretval. Intros_p Hilt. Intros_p Hszlo. Intros_p Hszhi. Intros_p Hszneq0.
  Intros_p Hszlen. Intros_p Hintrange. Intros_p Hilo. Intros_p Hihi. Intros_p Hprefix.
  unfold prod_signs_prefix in Hprefix.
  destruct Hprefix as [Hirange [Hsum Hprods]].
  unfold prod_signs_int_range in Hintrange.
  destruct Hintrange as [Helem Hsumrange].
  assert (Hkey : sum + retval = sum_abs_prefix (i + 1) input_l).
  { rewrite Hsum. rewrite sum_abs_prefix_step by lia. lia. }
  assert (Hbound : 0 <= sum_abs_prefix (i + 1) input_l <= INT_MAX).
  { apply Hsumrange. lia. }
  split_pures.
  - dump_pre_spatial. rewrite Hkey. lia.
  - dump_pre_spatial. rewrite Hkey. lia.
Qed.

Lemma proof_of_p128_prod_signs_safety_wit_13 : p128_prod_signs_safety_wit_13.
Proof.
  intros arr_size_pre arr_pre input_l sum prods i retval.
  Intros_p Hneg. Intros_p Hneq0. Intros_p Hretval. Intros_p Hilt. Intros_p Hszlo.
  Intros_p Hszhi. Intros_p Hszneq0. Intros_p Hszlen. Intros_p Hintrange. Intros_p Hilo.
  Intros_p Hihi. Intros_p Hprefix.
  unfold prod_signs_prefix in Hprefix.
  destruct Hprefix as [Hirange [Hsum Hprods]].
  assert (Hbound : -1 <= prods <= 1).
  { rewrite Hprods. apply prod_sgn_prefix_bounded. lia. }
  split_pures.
  - dump_pre_spatial. lia.
Qed.

Lemma proof_of_p128_prod_signs_safety_wit_17 : p128_prod_signs_safety_wit_17.
Proof.
  intros arr_size_pre arr_pre input_l sum prods i.
  Intros_p Hige. Intros_p Hszlo. Intros_p Hszhi. Intros_p Hneq0. Intros_p Hszlen.
  Intros_p Hintrange. Intros_p Hilo. Intros_p Hihi. Intros_p Hprefix.
  unfold prod_signs_prefix in Hprefix.
  destruct Hprefix as [Hirange [Hsum Hprods]].
  unfold prod_signs_int_range in Hintrange.
  destruct Hintrange as [Helem Hsumrange].
  assert (Hi_eq : i = arr_size_pre) by lia.
  rewrite Hi_eq in Hsum, Hprods.
  rewrite Hszlen in Hsum.
  assert (Hsum_bound : 0 <= sum <= INT_MAX).
  { rewrite Hsum. apply (Hsumrange (Zlength input_l)). lia. }
  assert (Hprods_bound : -1 <= prods <= 1).
  { rewrite Hprods. apply prod_sgn_prefix_bounded. lia. }
  split_pures.
  - dump_pre_spatial. destruct Hprods_bound as [Hplo Hphi].
    assert (Hcases : prods = 0 \/ prods = 1 \/ prods = -1) by lia.
    destruct Hcases as [Hz | [H1 | Hm1]]; subst prods;
      rewrite ?Z.mul_0_r, ?Z.mul_1_r, ?Z.mul_opp_r;
      destruct Hsum_bound as [Hslo Hshi]; lia.
  - dump_pre_spatial. destruct Hprods_bound as [Hplo Hphi].
    assert (Hcases : prods = 0 \/ prods = 1 \/ prods = -1) by lia.
    destruct Hcases as [Hz | [H1 | Hm1]]; subst prods;
      rewrite ?Z.mul_0_r, ?Z.mul_1_r, ?Z.mul_opp_r;
      destruct Hsum_bound as [Hslo Hshi]; lia.
Qed.

Lemma proof_of_p128_prod_signs_entail_wit_1 : p128_prod_signs_entail_wit_1.
Proof.
  intros arr_size_pre arr_pre input_l.
  Intros_p Hneq0. Intros_p Hszlo. Intros_p Hszhi. Intros_p Hszlen.
  Intros_p Hintrange.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. exact Hszlo.
    + dump_pre_spatial. exact Hszhi.
    + dump_pre_spatial. exact Hneq0.
    + dump_pre_spatial. exact Hszlen.
    + dump_pre_spatial. exact Hintrange.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold prod_signs_prefix, sum_abs_prefix, prod_sgn_prefix.
      rewrite Zsublist_nil by lia.
      simpl. split; [lia | split; reflexivity].
Qed.

Lemma proof_of_p128_prod_signs_entail_wit_2_1 : p128_prod_signs_entail_wit_2_1.
Proof.
  intros arr_size_pre arr_pre input_l sum prods i retval.
  Intros_p Hneg. Intros_p Hneq0. Intros_p Hretval. Intros_p Hilt. Intros_p Hszlo.
  Intros_p Hszhi. Intros_p Hszneq0. Intros_p Hszlen. Intros_p Hintrange. Intros_p Hilo.
  Intros_p Hihi. Intros_p Hprefix.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. exact Hszlo.
    + dump_pre_spatial. exact Hszhi.
    + dump_pre_spatial. exact Hszneq0.
    + dump_pre_spatial. exact Hszlen.
    + dump_pre_spatial. exact Hintrange.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold prod_signs_prefix.
      split; [lia | split].
      * unfold prod_signs_prefix in Hprefix.
        destruct Hprefix as [_ [Hs Hp]].
        rewrite Hs. rewrite sum_abs_prefix_step by lia. lia.
      * unfold prod_signs_prefix in Hprefix.
        destruct Hprefix as [_ [_ Hp]].
        rewrite Hp. rewrite prod_sgn_prefix_step by lia.
        assert (Hsgn : Z.sgn (Znth i input_l 0) = -1).
        { destruct (Znth i input_l 0); simpl; lia. }
        rewrite Hsgn. lia.
Qed.

Lemma proof_of_p128_prod_signs_entail_wit_2_2 : p128_prod_signs_entail_wit_2_2.
Proof.
  intros arr_size_pre arr_pre input_l sum prods i retval.
  Intros_p Hpos. Intros_p Hneq0. Intros_p Hretval. Intros_p Hilt. Intros_p Hszlo.
  Intros_p Hszhi. Intros_p Hszneq0. Intros_p Hszlen. Intros_p Hintrange. Intros_p Hilo.
  Intros_p Hihi. Intros_p Hprefix.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. exact Hszlo.
    + dump_pre_spatial. exact Hszhi.
    + dump_pre_spatial. exact Hszneq0.
    + dump_pre_spatial. exact Hszlen.
    + dump_pre_spatial. exact Hintrange.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold prod_signs_prefix.
      split; [lia | split].
      * unfold prod_signs_prefix in Hprefix.
        destruct Hprefix as [_ [Hs Hp]].
        rewrite Hs. rewrite sum_abs_prefix_step by lia. lia.
      * unfold prod_signs_prefix in Hprefix.
        destruct Hprefix as [_ [_ Hp]].
        rewrite Hp. rewrite prod_sgn_prefix_step by lia.
        assert (Hsgn : Z.sgn (Znth i input_l 0) = 1).
        { destruct (Znth i input_l 0); simpl; lia. }
        rewrite Hsgn. lia.
Qed.

Lemma proof_of_p128_prod_signs_entail_wit_2_3 : p128_prod_signs_entail_wit_2_3.
Proof.
  intros arr_size_pre arr_pre input_l sum prods i retval.
  Intros_p Hpos. Intros_p Heq0. Intros_p Hretval. Intros_p Hilt. Intros_p Hszlo.
  Intros_p Hszhi. Intros_p Hszneq0. Intros_p Hszlen. Intros_p Hintrange. Intros_p Hilo.
  Intros_p Hihi. Intros_p Hprefix.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. exact Hszlo.
    + dump_pre_spatial. exact Hszhi.
    + dump_pre_spatial. exact Hszneq0.
    + dump_pre_spatial. exact Hszlen.
    + dump_pre_spatial. exact Hintrange.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      unfold prod_signs_prefix.
      split; [lia | split].
      * unfold prod_signs_prefix in Hprefix.
        destruct Hprefix as [_ [Hs Hp]].
        rewrite Hs. rewrite sum_abs_prefix_step by lia. lia.
      * unfold prod_signs_prefix in Hprefix.
        destruct Hprefix as [_ [_ Hp]].
        rewrite prod_sgn_prefix_step by lia.
        assert (Hsgn : Z.sgn (Znth i input_l 0) = 0).
        { destruct (Znth i input_l 0); simpl; try reflexivity; lia. }
        rewrite Hsgn. lia.
Qed.

Lemma proof_of_p128_prod_signs_return_wit_1 : p128_prod_signs_return_wit_1.
Proof.
  intros arr_size_pre arr_pre input_l sum prods i.
  Intros_p Hige. Intros_p Hszlo. Intros_p Hszhi. Intros_p Hneq0. Intros_p Hszlen.
  Intros_p Hintrange. Intros_p Hilo. Intros_p Hihi. Intros_p Hprefix.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - dump_pre_spatial.
    unfold prod_signs_prefix in Hprefix.
    destruct Hprefix as [Hirange [Hsum Hprods]].
    assert (Hi_eq : i = arr_size_pre) by lia.
    rewrite Hi_eq in Hsum, Hprods.
    rewrite Hszlen in Hsum, Hprods.
    unfold sum_abs_prefix in Hsum.
    unfold prod_sgn_prefix in Hprods.
    rewrite sublist_all in Hsum, Hprods.
    unfold problem_128_spec.
    destruct input_l as [|h t].
    * exfalso. simpl in Hszlen. rewrite Zlength_nil in Hszlen. lia.
    * rewrite Hsum, Hprods. simpl. reflexivity.
Qed.

Lemma proof_of_p128_prod_signs_return_wit_2 : p128_prod_signs_return_wit_2.
Proof.
  intros arr_size_pre arr_pre input_l.
  Intros_p Heq0. Intros_p Hszlo. Intros_p Hszhi. Intros_p Hszlen.
  Intros_p Hintrange.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - dump_pre_spatial.
    unfold problem_128_spec.
    destruct input_l as [|h t].
    * reflexivity.
    * exfalso.
      assert (Hlen : Zlength (h :: t) = 0) by lia.
      rewrite Zlength_cons in Hlen.
      pose proof (Zlength_nonneg t).
      lia.
Qed.
