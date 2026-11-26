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
From SimpleC.EE.CAV.verify_20260721_01012924905_p128_prod_signs Require Import p128_prod_signs_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p128_prod_signs.
Local Open Scope sac.

(* ===== Helper Lemmas ===== *)

Lemma firstn_S_cons : forall (n : nat) (l : list Z),
  (n < length l)%nat ->
  firstn (S n) l = firstn n l ++ (nth n l 0 :: nil)%list.
Proof.
  induction n; intros l Hlen.
  - destruct l as [|h t].
    + simpl in Hlen. lia.
    + simpl. reflexivity.
  - destruct l as [|h t].
    + simpl in Hlen. lia.
    + simpl in Hlen. simpl. f_equal.
      assert (Hlt : (n < length t)%nat) by lia.
      apply IHn in Hlt. exact Hlt.
Qed.

Lemma sublist_0_S : forall (i : Z) (l : list Z),
  0 <= i -> i < Zlength l ->
  sublist 0 (i + 1) l = sublist 0 i l ++ (Znth i l 0 :: nil)%list.
Proof.
  intros i l Hge Hlt.
  unfold sublist, Znth.
  replace (Z.to_nat 0) with 0%nat by reflexivity.
  simpl.
  assert (Hzi : Z.to_nat (i + 1) = S (Z.to_nat i)).
  { rewrite Z2Nat.inj_add by lia.
    replace (Z.to_nat 1) with 1%nat by reflexivity.
    lia. }
  rewrite Hzi.
  rewrite Zlength_correct in Hlt.
  apply firstn_S_cons. lia.
Qed.

Lemma fold_right_Zadd_cons : forall (x : Z) (l : list Z),
  fold_right Z.add x l = fold_right Z.add 0 l + x.
Proof.
  intros x l. induction l as [|a l' IH]; simpl.
  - lia.
  - rewrite IH. lia.
Qed.

Lemma fold_right_Zmul_cons : forall (x : Z) (l : list Z),
  fold_right Z.mul x l = Z.mul (fold_right Z.mul 1 l) x.
Proof.
  intros x l. induction l as [|a l' IH].
  - destruct x; simpl; lia.
  - simpl. rewrite IH. ring.
Qed.

Lemma sum_abs_prefix_step : forall (i : Z) (l : list Z),
  0 <= i -> i < Zlength l ->
  sum_abs_prefix (i + 1) l = sum_abs_prefix i l + Z.abs (Znth i l 0).
Proof.
  intros i l Hge Hlt.
  unfold sum_abs_prefix.
  rewrite sublist_0_S by assumption.
  rewrite map_app. simpl.
  rewrite fold_right_app. simpl.
  rewrite fold_right_Zadd_cons.
  rewrite Z.add_0_r. reflexivity.
Qed.

Lemma prod_sgn_prefix_step : forall (i : Z) (l : list Z),
  0 <= i -> i < Zlength l ->
  prod_sgn_prefix (i + 1) l = Z.mul (prod_sgn_prefix i l) (Z.sgn (Znth i l 0)).
Proof.
  intros i l Hge Hlt.
  unfold prod_sgn_prefix.
  rewrite sublist_0_S by assumption.
  rewrite map_app. simpl.
  rewrite fold_right_app. simpl.
  rewrite fold_right_Zmul_cons.
  rewrite Z.mul_1_r. reflexivity.
Qed.

Lemma sublist_0_Zlength : forall (l : list Z),
  sublist 0 (Zlength l) l = l.
Proof.
  intros l. unfold sublist.
  replace (Z.to_nat 0) with 0%nat by reflexivity.
  simpl.
  rewrite Zlength_correct.
  assert (Hzn : Z.to_nat (Z.of_nat (length l)) = length l) by apply Nat2Z.id.
  rewrite Hzn.
  apply firstn_all.
Qed.

Lemma sgn_prod_range : forall (l : list Z),
  -1 <= fold_right Z.mul 1 (map Z.sgn l) <= 1.
Proof.
  intros l. induction l as [|a l' IH].
  - simpl. lia.
  - change (fold_right Z.mul 1 (map Z.sgn (a :: l')))
      with (Z.mul (Z.sgn a) (fold_right Z.mul 1 (map Z.sgn l'))).
    destruct a.
    + replace (Z.sgn Z0) with 0 by reflexivity. nia.
    + replace (Z.sgn (Zpos p)) with 1 by reflexivity. nia.
    + replace (Z.sgn (Zneg p)) with (-1) by reflexivity. nia.
Qed.

(* ===== Witness Proofs ===== *)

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

Lemma proof_of_p128_prod_signs_safety_wit_7 : p128_prod_signs_safety_wit_7.
Proof.
  intros arr_size_pre arr_pre input_l sum prods i retval.
  repeat (split_pure_spatial || split_pures).
  - Intros_p Hret. Intros_p Hlt. Intros_p Hpos. Intros_p Hge. Intros_p Hle.
    Intros_p Hlen. Intros_p Hprefix. Intros_p Hrange. dump_pre_spatial.
    unfold prod_signs_prefix in Hprefix. destruct Hprefix as [_ [Hsum _]].
    unfold prod_signs_int_range in Hrange. destruct Hrange as [_ Hrange2].
    assert (Hle2 : 0 <= i + 1 <= Zlength input_l) by lia.
    specialize (Hrange2 (i + 1) Hle2). destruct Hrange2 as [Hr2a Hr2b].
    assert (Hlt2 : i < Zlength input_l) by lia.
    pose proof (sum_abs_prefix_step i input_l Hge Hlt2) as Hstep.
    rewrite <- Hsum in Hstep. rewrite <- Hret in Hstep.
    lia.
  - Intros_p Hret. Intros_p Hlt. Intros_p Hpos. Intros_p Hge. Intros_p Hle.
    Intros_p Hlen. Intros_p Hprefix. Intros_p Hrange. dump_pre_spatial.
    unfold prod_signs_prefix in Hprefix. destruct Hprefix as [_ [Hsum _]].
    unfold prod_signs_int_range in Hrange. destruct Hrange as [_ Hrange2].
    assert (Hle2 : 0 <= i + 1 <= Zlength input_l) by lia.
    specialize (Hrange2 (i + 1) Hle2). destruct Hrange2 as [Hr2a Hr2b].
    assert (Hlt2 : i < Zlength input_l) by lia.
    pose proof (sum_abs_prefix_step i input_l Hge Hlt2) as Hstep.
    rewrite <- Hsum in Hstep. rewrite <- Hret in Hstep.
    lia.
Qed.

Lemma proof_of_p128_prod_signs_safety_wit_13 : p128_prod_signs_safety_wit_13.
Proof.
  intros arr_size_pre arr_pre input_l sum prods i retval.
  repeat (split_pure_spatial || split_pures).
  - Intros_p Hlt0. Intros_p Hne0. Intros_p Hret. Intros_p Hlt. Intros_p Hpos.
    Intros_p Hge. Intros_p Hle. Intros_p Hlen. Intros_p Hprefix. Intros_p Hrange.
    dump_pre_spatial.
    unfold prod_signs_prefix in Hprefix. destruct Hprefix as [_ [_ Hprods]].
    unfold prod_sgn_prefix in Hprods.
    pose proof (sgn_prod_range (sublist 0 i input_l)) as [Hsg1 Hsg2].
    rewrite <- Hprods in Hsg1, Hsg2. lia.
Qed.

Lemma proof_of_p128_prod_signs_safety_wit_17 : p128_prod_signs_safety_wit_17.
Proof.
  intros arr_size_pre arr_pre input_l sum prods i.
  repeat (split_pure_spatial || split_pures).
  - Intros_p Hge. Intros_p Hpos. Intros_p Hige. Intros_p Hile. Intros_p Hlen.
    Intros_p Hprefix. Intros_p Hrange. dump_pre_spatial.
    unfold prod_signs_prefix in Hprefix. destruct Hprefix as [_ [Hsum Hprods]].
    unfold prod_sgn_prefix in Hprods.
    unfold prod_signs_int_range in Hrange. destruct Hrange as [_ Hrange2].
    assert (Hle2 : 0 <= i <= Zlength input_l) by lia.
    specialize (Hrange2 i Hle2). destruct Hrange2 as [Hr2a Hr2b].
    pose proof (sgn_prod_range (sublist 0 i input_l)) as [Hsg1 Hsg2].
    rewrite <- Hprods in Hsg1, Hsg2. rewrite <- Hsum in Hr2a, Hr2b.
    nia.
  - Intros_p Hge. Intros_p Hpos. Intros_p Hige. Intros_p Hile. Intros_p Hlen.
    Intros_p Hprefix. Intros_p Hrange. dump_pre_spatial.
    unfold prod_signs_prefix in Hprefix. destruct Hprefix as [_ [Hsum Hprods]].
    unfold prod_sgn_prefix in Hprods.
    unfold prod_signs_int_range in Hrange. destruct Hrange as [_ Hrange2].
    assert (Hle2 : 0 <= i <= Zlength input_l) by lia.
    specialize (Hrange2 i Hle2). destruct Hrange2 as [Hr2a Hr2b].
    pose proof (sgn_prod_range (sublist 0 i input_l)) as [Hsg1 Hsg2].
    rewrite <- Hprods in Hsg1, Hsg2. rewrite <- Hsum in Hr2a, Hr2b.
    nia.
Qed.

Lemma proof_of_p128_prod_signs_entail_wit_1 : p128_prod_signs_entail_wit_1.
Proof.
  intros arr_size_pre arr_pre input_l.
  pre_process.
  split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold prod_signs_prefix. split; [|split].
      * lia.
      * unfold sum_abs_prefix. simpl. reflexivity.
      * unfold prod_sgn_prefix. simpl. reflexivity.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p128_prod_signs_entail_wit_2_1 : p128_prod_signs_entail_wit_2_1.
Proof.
  intros arr_size_pre arr_pre input_l sum prods i retval.
  pre_process. split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold prod_signs_prefix. split; [|split].
      * lia.
      * assert (Hprefix : prod_signs_prefix i input_l sum prods) by assumption.
        unfold prod_signs_prefix in Hprefix. destruct Hprefix as [_ [Hsum _]].
        assert (Hret : retval = Zabs (Znth i input_l 0)) by assumption.
        assert (Hge : 0 <= i) by lia.
        assert (Hlt2 : i < Zlength input_l) by lia.
        pose proof (sum_abs_prefix_step i input_l Hge Hlt2) as Hstep.
        rewrite <- Hsum in Hstep. rewrite <- Hret in Hstep. symmetry. exact Hstep.
      * assert (Hprefix : prod_signs_prefix i input_l sum prods) by assumption.
        unfold prod_signs_prefix in Hprefix. destruct Hprefix as [_ [_ Hprods]].
        assert (Hge : 0 <= i) by lia.
        assert (Hlt2 : i < Zlength input_l) by lia.
        pose proof (prod_sgn_prefix_step i input_l Hge Hlt2) as Hstep.
        rewrite <- Hprods in Hstep.
        assert (Hsgn : Z.sgn (Znth i input_l 0) = -1).
        { destruct (Znth i input_l 0) eqn:Hz; simpl in *; try lia; reflexivity. }
        rewrite Hsgn in Hstep. nia.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p128_prod_signs_entail_wit_2_2 : p128_prod_signs_entail_wit_2_2.
Proof.
  intros arr_size_pre arr_pre input_l sum prods i retval.
  pre_process. split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold prod_signs_prefix. split; [|split].
      * lia.
      * assert (Hprefix : prod_signs_prefix i input_l sum prods) by assumption.
        unfold prod_signs_prefix in Hprefix. destruct Hprefix as [_ [Hsum _]].
        assert (Hret : retval = Zabs (Znth i input_l 0)) by assumption.
        assert (Hge : 0 <= i) by lia.
        assert (Hlt2 : i < Zlength input_l) by lia.
        pose proof (sum_abs_prefix_step i input_l Hge Hlt2) as Hstep.
        rewrite <- Hsum in Hstep. rewrite <- Hret in Hstep. symmetry. exact Hstep.
      * assert (Hprefix : prod_signs_prefix i input_l sum prods) by assumption.
        unfold prod_signs_prefix in Hprefix. destruct Hprefix as [_ [_ Hprods]].
        assert (Hge : 0 <= i) by lia.
        assert (Hlt2 : i < Zlength input_l) by lia.
        pose proof (prod_sgn_prefix_step i input_l Hge Hlt2) as Hstep.
        rewrite <- Hprods in Hstep.
        assert (Hsgn : Z.sgn (Znth i input_l 0) = 1).
        { destruct (Znth i input_l 0) eqn:Hz; simpl in *; try lia; reflexivity. }
        rewrite Hsgn in Hstep. nia.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p128_prod_signs_entail_wit_2_3 : p128_prod_signs_entail_wit_2_3.
Proof.
  intros arr_size_pre arr_pre input_l sum prods i retval.
  pre_process. split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - split_pures.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
    + dump_pre_spatial.
      unfold prod_signs_prefix. split; [|split].
      * lia.
      * assert (Hprefix : prod_signs_prefix i input_l sum prods) by assumption.
        unfold prod_signs_prefix in Hprefix. destruct Hprefix as [_ [Hsum _]].
        assert (Hret : retval = Zabs (Znth i input_l 0)) by assumption.
        assert (Hge : 0 <= i) by lia.
        assert (Hlt2 : i < Zlength input_l) by lia.
        pose proof (sum_abs_prefix_step i input_l Hge Hlt2) as Hstep.
        rewrite <- Hsum in Hstep. rewrite <- Hret in Hstep. symmetry. exact Hstep.
      * assert (Hprefix : prod_signs_prefix i input_l sum prods) by assumption.
        unfold prod_signs_prefix in Hprefix. destruct Hprefix as [_ [_ Hprods]].
        assert (Hge : 0 <= i) by lia.
        assert (Hlt2 : i < Zlength input_l) by lia.
        pose proof (prod_sgn_prefix_step i input_l Hge Hlt2) as Hstep.
        rewrite <- Hprods in Hstep.
        assert (Hsgn : Z.sgn (Znth i input_l 0) = 0).
        { destruct (Znth i input_l 0) eqn:Hz; simpl in *; try lia; reflexivity. }
        rewrite Hsgn in Hstep. nia.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p128_prod_signs_return_wit_1 : p128_prod_signs_return_wit_1.
Proof.
  intros arr_size_pre arr_pre input_l sum prods i.
  pre_process. split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - dump_pre_spatial.
    assert (Hge : i >= arr_size_pre) by eassumption.
    assert (Hle : i <= arr_size_pre) by eassumption.
    assert (Hlen : arr_size_pre = Zlength input_l) by eassumption.
    assert (Hpos : 0 < arr_size_pre) by eassumption.
    assert (Hprefix : prod_signs_prefix i input_l sum prods) by eassumption.
    assert (Hi : i = Zlength input_l) by lia.
    unfold prod_signs_prefix in Hprefix.
    destruct Hprefix as [_ [Hsum Hprods]].
    rewrite Hi in Hsum, Hprods.
    unfold sum_abs_prefix in Hsum.
    unfold prod_sgn_prefix in Hprods.
    rewrite sublist_0_Zlength in Hsum, Hprods.
    unfold problem_128_spec.
    destruct input_l as [|h t].
    + rewrite Zlength_correct in Hlen. simpl in Hlen. lia.
    + cbv beta iota. rewrite <- Hsum, <- Hprods. reflexivity.
Qed.

Lemma proof_of_p128_prod_signs_return_wit_2 : p128_prod_signs_return_wit_2.
Proof.
  intros arr_size_pre arr_pre input_l.
  pre_process. split_pure_spatial.
  - cancel (IntArray.full arr_pre arr_size_pre input_l).
  - dump_pre_spatial.
    assert (Hlen : arr_size_pre = Zlength input_l) by eassumption.
    assert (Hsz : arr_size_pre = 0) by eassumption.
    rewrite Hsz in Hlen. symmetry in Hlen.
    apply Zlength_nil_inv in Hlen.
    subst input_l. simpl. reflexivity.
Qed.

Lemma proof_of_p128_prod_signs_partial_solve_wit_2_pure : p128_prod_signs_partial_solve_wit_2_pure.
Proof.
  intros arr_size_pre arr_pre input_l sum prods i.
  repeat (split_pure_spatial || split_pures).
  - Intros_p Hlt. Intros_p Hpos. Intros_p Hge. Intros_p Hle. Intros_p Hlen.
    Intros_p Hprefix. Intros_p Hrange. dump_pre_spatial.
    unfold prod_signs_int_range in Hrange. destruct Hrange as [Hrange1 _].
    assert (Hlt2 : i < Zlength input_l) by lia.
    specialize (Hrange1 i (conj Hge Hlt2)).
    destruct Hrange1 as [_ Hr1b]. exact Hr1b.
  - Intros_p Hlt. Intros_p Hpos. Intros_p Hge. Intros_p Hle. Intros_p Hlen.
    Intros_p Hprefix. Intros_p Hrange. dump_pre_spatial.
    unfold prod_signs_int_range in Hrange. destruct Hrange as [Hrange1 _].
    assert (Hlt2 : i < Zlength input_l) by lia.
    specialize (Hrange1 i (conj Hge Hlt2)).
    destruct Hrange1 as [Hr1a _]. exact Hr1a.
Qed.
