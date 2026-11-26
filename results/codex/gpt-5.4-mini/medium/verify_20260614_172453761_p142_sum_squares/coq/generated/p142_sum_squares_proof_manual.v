Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260614_172453761_p142_sum_squares Require Import p142_sum_squares_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p142_sum_squares.
Local Open Scope sac.

Lemma proof_of_p142_sum_squares_safety_wit_6 : p142_sum_squares_safety_wit_6.
Proof.
  pre_process.
  split_pures.
  - assert (Hrem3 : (Z.rem i 3 =? 0)%Z = true).
    {
      apply Z.eqb_eq.
      match goal with
      | Hmod : (_ % 3 = 0)%Z |- _ => exact Hmod
      end.
    }
    assert (Hrange_all :
      (forall j : Z, 0 <= j < Zlength input_l ->
         let x := Znth j input_l 0 in
         INT_MIN <= x * x <= INT_MAX /\
         INT_MIN <= x * x * x <= INT_MAX /\
         INT_MIN <= transformed_prefix_sum j input_l + transformed_value j x <= INT_MAX)
      /\
      (forall j : Z, 0 <= j <= Zlength input_l ->
         INT_MIN <= transformed_prefix_sum j input_l <= INT_MAX)).
    {
      change (sum_squares_int_range input_l).
      match goal with
      | Hrng : sum_squares_int_range input_l |- _ => exact Hrng
      end.
    }
    destruct Hrange_all as [Hrange _].
    specialize (Hrange i).
    assert (Hi : 0 <= i < Zlength input_l) by lia.
    specialize (Hrange Hi).
    destruct Hrange as [_ [_ Hpref]].
    match goal with
    | Hsum : sum = transformed_prefix_sum i input_l |- _ => rewrite Hsum
    end.
    unfold transformed_value in Hpref.
    rewrite Hrem3 in Hpref.
    simpl in Hpref.
    destruct Hpref as [_ Hpref].
    entailer!; lia.
  - assert (Hrem3 : (Z.rem i 3 =? 0)%Z = true).
    {
      apply Z.eqb_eq.
      match goal with
      | Hmod : (_ % 3 = 0)%Z |- _ => exact Hmod
      end.
    }
    assert (Hrange_all :
      (forall j : Z, 0 <= j < Zlength input_l ->
         let x := Znth j input_l 0 in
         INT_MIN <= x * x <= INT_MAX /\
         INT_MIN <= x * x * x <= INT_MAX /\
         INT_MIN <= transformed_prefix_sum j input_l + transformed_value j x <= INT_MAX)
      /\
      (forall j : Z, 0 <= j <= Zlength input_l ->
         INT_MIN <= transformed_prefix_sum j input_l <= INT_MAX)).
    {
      change (sum_squares_int_range input_l).
      match goal with
      | Hrng : sum_squares_int_range input_l |- _ => exact Hrng
      end.
    }
    destruct Hrange_all as [Hrange _].
    specialize (Hrange i).
    assert (Hi : 0 <= i < Zlength input_l) by lia.
    specialize (Hrange Hi).
    destruct Hrange as [_ [_ Hpref]].
    match goal with
    | Hsum : sum = transformed_prefix_sum i input_l |- _ => rewrite Hsum
    end.
    unfold transformed_value in Hpref.
    rewrite Hrem3 in Hpref.
    simpl in Hpref.
    destruct Hpref as [Hpref _].
    entailer!; lia.
Qed.

Lemma proof_of_p142_sum_squares_safety_wit_7 : p142_sum_squares_safety_wit_7.
Proof.
  pre_process.
  split_pures.
  - assert (Hrange_all :
      (forall j : Z, 0 <= j < Zlength input_l ->
         let x := Znth j input_l 0 in
         INT_MIN <= x * x <= INT_MAX /\
         INT_MIN <= x * x * x <= INT_MAX /\
         INT_MIN <= transformed_prefix_sum j input_l + transformed_value j x <= INT_MAX)
      /\
      (forall j : Z, 0 <= j <= Zlength input_l ->
         INT_MIN <= transformed_prefix_sum j input_l <= INT_MAX)).
    {
      change (sum_squares_int_range input_l).
      match goal with
      | Hrng : sum_squares_int_range input_l |- _ => exact Hrng
      end.
    }
    destruct Hrange_all as [Hrange _].
    specialize (Hrange i).
    assert (Hi : 0 <= i < Zlength input_l) by lia.
    specialize (Hrange Hi).
    destruct Hrange as [Hsq2 _].
    entailer!.
  - assert (Hrange_all :
      (forall j : Z, 0 <= j < Zlength input_l ->
         let x := Znth j input_l 0 in
         INT_MIN <= x * x <= INT_MAX /\
         INT_MIN <= x * x * x <= INT_MAX /\
         INT_MIN <= transformed_prefix_sum j input_l + transformed_value j x <= INT_MAX)
      /\
      (forall j : Z, 0 <= j <= Zlength input_l ->
         INT_MIN <= transformed_prefix_sum j input_l <= INT_MAX)).
    {
      change (sum_squares_int_range input_l).
      match goal with
      | Hrng : sum_squares_int_range input_l |- _ => exact Hrng
      end.
    }
    destruct Hrange_all as [Hrange _].
    specialize (Hrange i).
    assert (Hi : 0 <= i < Zlength input_l) by lia.
    specialize (Hrange Hi).
    destruct Hrange as [_ [Hsq3 _]].
    entailer!.
Qed.

Lemma proof_of_p142_sum_squares_safety_wit_11 : p142_sum_squares_safety_wit_11.
Proof.
  pre_process.
  split_pures.
  - assert (Hrem3 : (Z.rem i 3 =? 0)%Z = false).
    {
      apply Z.eqb_neq.
      intro Hrem3.
      match goal with
      | Hmod : (_ % 3 <> 0)%Z |- _ => exact (Hmod Hrem3)
      end.
    }
    assert (Hrem4 : (Z.rem i 4 =? 0)%Z = true).
    {
      apply Z.eqb_eq.
      match goal with
      | Hmod : (_ % 4 = 0)%Z |- _ => exact Hmod
      end.
    }
    assert (Hrange_all :
      (forall j : Z, 0 <= j < Zlength input_l ->
         let x := Znth j input_l 0 in
         INT_MIN <= x * x <= INT_MAX /\
         INT_MIN <= x * x * x <= INT_MAX /\
         INT_MIN <= transformed_prefix_sum j input_l + transformed_value j x <= INT_MAX)
      /\
      (forall j : Z, 0 <= j <= Zlength input_l ->
         INT_MIN <= transformed_prefix_sum j input_l <= INT_MAX)).
    {
      change (sum_squares_int_range input_l).
      match goal with
      | Hrng : sum_squares_int_range input_l |- _ => exact Hrng
      end.
    }
    destruct Hrange_all as [Hrange _].
    specialize (Hrange i).
    assert (Hi : 0 <= i < Zlength input_l) by lia.
    specialize (Hrange Hi).
    destruct Hrange as [_ [_ Hpref]].
    match goal with
    | Hsum : sum = transformed_prefix_sum i input_l |- _ => rewrite Hsum
    end.
    unfold transformed_value in Hpref.
    rewrite Hrem3 in Hpref.
    rewrite Hrem4 in Hpref.
    simpl in Hpref.
    destruct Hpref as [_ Hpref].
    entailer!.
  - assert (Hrem3 : (Z.rem i 3 =? 0)%Z = false).
    {
      apply Z.eqb_neq.
      intro Hrem3.
      match goal with
      | Hmod : (_ % 3 <> 0)%Z |- _ => exact (Hmod Hrem3)
      end.
    }
    assert (Hrem4 : (Z.rem i 4 =? 0)%Z = true).
    {
      apply Z.eqb_eq.
      match goal with
      | Hmod : (_ % 4 = 0)%Z |- _ => exact Hmod
      end.
    }
    assert (Hrange_all :
      (forall j : Z, 0 <= j < Zlength input_l ->
         let x := Znth j input_l 0 in
         INT_MIN <= x * x <= INT_MAX /\
         INT_MIN <= x * x * x <= INT_MAX /\
         INT_MIN <= transformed_prefix_sum j input_l + transformed_value j x <= INT_MAX)
      /\
      (forall j : Z, 0 <= j <= Zlength input_l ->
         INT_MIN <= transformed_prefix_sum j input_l <= INT_MAX)).
    {
      change (sum_squares_int_range input_l).
      match goal with
      | Hrng : sum_squares_int_range input_l |- _ => exact Hrng
      end.
    }
    destruct Hrange_all as [Hrange _].
    specialize (Hrange i).
    assert (Hi : 0 <= i < Zlength input_l) by lia.
    specialize (Hrange Hi).
    destruct Hrange as [_ [_ Hpref]].
    match goal with
    | Hsum : sum = transformed_prefix_sum i input_l |- _ => rewrite Hsum
    end.
    unfold transformed_value in Hpref.
    rewrite Hrem3 in Hpref.
    rewrite Hrem4 in Hpref.
    simpl in Hpref.
    destruct Hpref as [Hpref _].
    entailer!.
Qed.

Lemma proof_of_p142_sum_squares_safety_wit_12 : p142_sum_squares_safety_wit_12.
Proof.
  pre_process.
  split_pures.
  - assert (Hrange_all :
      (forall j : Z, 0 <= j < Zlength input_l ->
         let x := Znth j input_l 0 in
         INT_MIN <= x * x <= INT_MAX /\
         INT_MIN <= x * x * x <= INT_MAX /\
         INT_MIN <= transformed_prefix_sum j input_l + transformed_value j x <= INT_MAX)
      /\
      (forall j : Z, 0 <= j <= Zlength input_l ->
         INT_MIN <= transformed_prefix_sum j input_l <= INT_MAX)).
    {
      change (sum_squares_int_range input_l).
      match goal with
      | Hrng : sum_squares_int_range input_l |- _ => exact Hrng
      end.
    }
    destruct Hrange_all as [Hrange _].
    specialize (Hrange i).
    assert (Hi : 0 <= i < Zlength input_l) by lia.
    specialize (Hrange Hi).
    destruct Hrange as [_ [Hsq3 _]].
    entailer!.
  - assert (Hrange_all :
      (forall j : Z, 0 <= j < Zlength input_l ->
         let x := Znth j input_l 0 in
         INT_MIN <= x * x <= INT_MAX /\
         INT_MIN <= x * x * x <= INT_MAX /\
         INT_MIN <= transformed_prefix_sum j input_l + transformed_value j x <= INT_MAX)
      /\
      (forall j : Z, 0 <= j <= Zlength input_l ->
         INT_MIN <= transformed_prefix_sum j input_l <= INT_MAX)).
    {
      change (sum_squares_int_range input_l).
      match goal with
      | Hrng : sum_squares_int_range input_l |- _ => exact Hrng
      end.
    }
    destruct Hrange_all as [Hrange _].
    specialize (Hrange i).
    assert (Hi : 0 <= i < Zlength input_l) by lia.
    specialize (Hrange Hi).
    destruct Hrange as [_ [Hsq3 _]].
    entailer!.
Qed.

Lemma proof_of_p142_sum_squares_safety_wit_13 : p142_sum_squares_safety_wit_13.
Proof.
  pre_process.
  split_pures.
  - assert (Hrange_all :
      (forall j : Z, 0 <= j < Zlength input_l ->
         let x := Znth j input_l 0 in
         INT_MIN <= x * x <= INT_MAX /\
         INT_MIN <= x * x * x <= INT_MAX /\
         INT_MIN <= transformed_prefix_sum j input_l + transformed_value j x <= INT_MAX)
      /\
      (forall j : Z, 0 <= j <= Zlength input_l ->
         INT_MIN <= transformed_prefix_sum j input_l <= INT_MAX)).
    {
      change (sum_squares_int_range input_l).
      match goal with
      | Hrng : sum_squares_int_range input_l |- _ => exact Hrng
      end.
    }
    destruct Hrange_all as [Hrange _].
    specialize (Hrange i).
    assert (Hi : 0 <= i < Zlength input_l) by lia.
    specialize (Hrange Hi).
    destruct Hrange as [Hsq2 _].
    entailer!.
  - assert (Hrange_all :
      (forall j : Z, 0 <= j < Zlength input_l ->
         let x := Znth j input_l 0 in
         INT_MIN <= x * x <= INT_MAX /\
         INT_MIN <= x * x * x <= INT_MAX /\
         INT_MIN <= transformed_prefix_sum j input_l + transformed_value j x <= INT_MAX)
      /\
      (forall j : Z, 0 <= j <= Zlength input_l ->
         INT_MIN <= transformed_prefix_sum j input_l <= INT_MAX)).
    {
      change (sum_squares_int_range input_l).
      match goal with
      | Hrng : sum_squares_int_range input_l |- _ => exact Hrng
      end.
    }
    destruct Hrange_all as [Hrange _].
    specialize (Hrange i).
    assert (Hi : 0 <= i < Zlength input_l) by lia.
    specialize (Hrange Hi).
    destruct Hrange as [Hsq2 _].
    entailer!.
Qed.

Lemma proof_of_p142_sum_squares_safety_wit_14 : p142_sum_squares_safety_wit_14.
Proof.
  pre_process.
  split_pures.
  - assert (Hrem3 : (Z.rem i 3 =? 0)%Z = false).
    {
      apply Z.eqb_neq.
      intro Hrem3.
      match goal with
      | Hmod : (_ % 3 <> 0)%Z |- _ => exact (Hmod Hrem3)
      end.
    }
    assert (Hrem4 : (Z.rem i 4 =? 0)%Z = false).
    {
      apply Z.eqb_neq.
      intro Hrem4.
      match goal with
      | Hmod : (_ % 4 <> 0)%Z |- _ => exact (Hmod Hrem4)
      end.
    }
    assert (Hrange_all :
      (forall j : Z, 0 <= j < Zlength input_l ->
         let x := Znth j input_l 0 in
         INT_MIN <= x * x <= INT_MAX /\
         INT_MIN <= x * x * x <= INT_MAX /\
         INT_MIN <= transformed_prefix_sum j input_l + transformed_value j x <= INT_MAX)
      /\
      (forall j : Z, 0 <= j <= Zlength input_l ->
         INT_MIN <= transformed_prefix_sum j input_l <= INT_MAX)).
    {
      change (sum_squares_int_range input_l).
      match goal with
      | Hrng : sum_squares_int_range input_l |- _ => exact Hrng
      end.
    }
    destruct Hrange_all as [Hrange _].
    specialize (Hrange i).
    assert (Hi : 0 <= i < Zlength input_l) by lia.
    specialize (Hrange Hi).
    destruct Hrange as [_ [_ Hpref]].
    match goal with
    | Hsum : sum = transformed_prefix_sum i input_l |- _ => rewrite Hsum
    end.
    unfold transformed_value in Hpref.
    rewrite Hrem3 in Hpref.
    rewrite Hrem4 in Hpref.
    simpl in Hpref.
    destruct Hpref as [Hlow Hup].
    entailer!.
  - assert (Hrem3 : (Z.rem i 3 =? 0)%Z = false).
    {
      apply Z.eqb_neq.
      intro Hrem3.
      match goal with
      | Hmod : (_ % 3 <> 0)%Z |- _ => exact (Hmod Hrem3)
      end.
    }
    assert (Hrem4 : (Z.rem i 4 =? 0)%Z = false).
    {
      apply Z.eqb_neq.
      intro Hrem4.
      match goal with
      | Hmod : (_ % 4 <> 0)%Z |- _ => exact (Hmod Hrem4)
      end.
    }
    assert (Hrange_all :
      (forall j : Z, 0 <= j < Zlength input_l ->
         let x := Znth j input_l 0 in
         INT_MIN <= x * x <= INT_MAX /\
         INT_MIN <= x * x * x <= INT_MAX /\
         INT_MIN <= transformed_prefix_sum j input_l + transformed_value j x <= INT_MAX)
      /\
      (forall j : Z, 0 <= j <= Zlength input_l ->
         INT_MIN <= transformed_prefix_sum j input_l <= INT_MAX)).
    {
      change (sum_squares_int_range input_l).
      match goal with
      | Hrng : sum_squares_int_range input_l |- _ => exact Hrng
      end.
    }
    destruct Hrange_all as [Hrange _].
    specialize (Hrange i).
    assert (Hi : 0 <= i < Zlength input_l) by lia.
    specialize (Hrange Hi).
    destruct Hrange as [_ [_ Hpref]].
    match goal with
    | Hsum : sum = transformed_prefix_sum i input_l |- _ => rewrite Hsum
    end.
    unfold transformed_value in Hpref.
    rewrite Hrem3 in Hpref.
    rewrite Hrem4 in Hpref.
    simpl in Hpref.
    destruct Hpref as [Hlow Hup].
    entailer!.
Qed.

Lemma proof_of_p142_sum_squares_entail_wit_1 : p142_sum_squares_entail_wit_1.
Proof.
  pre_process.
Qed.

Lemma proof_of_p142_sum_squares_entail_wit_2_1 : p142_sum_squares_entail_wit_2_1.
Proof.
  pre_process.
  assert (Happend : forall (l0 : list Z) (s x : Z),
      transformed_sum_from (l0 ++ x :: nil) s =
      transformed_sum_from l0 s + transformed_value (s + Zlength l0) x).
  {
    induction l0 as [|a l0 IH]; intros s x; simpl.
    - rewrite Zlength_nil.
      simpl.
      rewrite Z.add_0_r.
      replace (s + 0) with s by lia.
      reflexivity.
    - rewrite IH.
      rewrite Zlength_cons.
      replace (Z.succ (Zlength l0)) with (1 + Zlength l0) by lia.
      repeat rewrite <- Z.add_assoc.
      reflexivity.
  }
  assert (Hinc : transformed_prefix_sum (i + 1) input_l =
                 transformed_prefix_sum i input_l +
                 transformed_value i (Znth i input_l 0)).
  {
    unfold transformed_prefix_sum.
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite (sublist_single 0 i input_l) by lia.
    rewrite Happend.
    rewrite Zlength_sublist0 by lia.
    simpl.
    lia.
  }
  match goal with Hsum : sum = transformed_prefix_sum i input_l |- _ => rewrite Hsum end.
  rewrite Hinc.
  assert (Hrem3 : (Z.rem i 3 =? 0)%Z = true).
  {
    apply Z.eqb_eq.
    match goal with
    | Hmod : (_ % 3 = 0)%Z |- _ => exact Hmod
    end.
  }
  unfold transformed_value.
  rewrite Hrem3.
  simpl.
  entailer!.
Qed.

Lemma proof_of_p142_sum_squares_entail_wit_2_2 : p142_sum_squares_entail_wit_2_2.
Proof.
  pre_process.
  assert (Happend : forall (l0 : list Z) (s x : Z),
      transformed_sum_from (l0 ++ x :: nil) s =
      transformed_sum_from l0 s + transformed_value (s + Zlength l0) x).
  {
    induction l0 as [|a l0 IH]; intros s x; simpl.
    - rewrite Zlength_nil.
      simpl.
      rewrite Z.add_0_r.
      replace (s + 0) with s by lia.
      reflexivity.
    - rewrite IH.
      rewrite Zlength_cons.
      replace (Z.succ (Zlength l0)) with (1 + Zlength l0) by lia.
      repeat rewrite <- Z.add_assoc.
      reflexivity.
  }
  assert (Hinc : transformed_prefix_sum (i + 1) input_l =
                 transformed_prefix_sum i input_l +
                 transformed_value i (Znth i input_l 0)).
  {
    unfold transformed_prefix_sum.
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite (sublist_single 0 i input_l) by lia.
    rewrite Happend.
    rewrite Zlength_sublist0 by lia.
    simpl.
    lia.
  }
  match goal with Hsum : sum = transformed_prefix_sum i input_l |- _ => rewrite Hsum end.
  rewrite Hinc.
  assert (Hrem4 : (Z.rem i 4 =? 0)%Z = true).
  {
    apply Z.eqb_eq.
    match goal with
    | Hmod : (_ % 4 = 0)%Z |- _ => exact Hmod
    end.
  }
  assert (Hrem3 : (Z.rem i 3 =? 0)%Z = false).
  {
    apply Z.eqb_neq.
    intro Hrem3.
    match goal with
    | Hmod : (_ % 3 <> 0)%Z |- _ => exact (Hmod Hrem3)
    end.
  }
  unfold transformed_value.
  rewrite Hrem3.
  rewrite Hrem4.
  simpl.
  entailer!.
Qed.

Lemma proof_of_p142_sum_squares_entail_wit_2_3 : p142_sum_squares_entail_wit_2_3.
Proof.
  pre_process.
  assert (Happend : forall (l0 : list Z) (s x : Z),
      transformed_sum_from (l0 ++ x :: nil) s =
      transformed_sum_from l0 s + transformed_value (s + Zlength l0) x).
  {
    induction l0 as [|a l0 IH]; intros s x; simpl.
    - rewrite Zlength_nil.
      simpl.
      rewrite Z.add_0_r.
      replace (s + 0) with s by lia.
      reflexivity.
    - rewrite IH.
      rewrite Zlength_cons.
      replace (Z.succ (Zlength l0)) with (1 + Zlength l0) by lia.
      repeat rewrite <- Z.add_assoc.
      reflexivity.
  }
  assert (Hinc : transformed_prefix_sum (i + 1) input_l =
                 transformed_prefix_sum i input_l +
                 transformed_value i (Znth i input_l 0)).
  {
    unfold transformed_prefix_sum.
    rewrite (sublist_split 0 (i + 1) i input_l) by lia.
    rewrite (sublist_single 0 i input_l) by lia.
    rewrite Happend.
    rewrite Zlength_sublist0 by lia.
    simpl.
    lia.
  }
  match goal with Hsum : sum = transformed_prefix_sum i input_l |- _ => rewrite Hsum end.
  rewrite Hinc.
  assert (Hrem3 : (Z.rem i 3 =? 0)%Z = false).
  {
    apply Z.eqb_neq.
    intro Hrem3.
    match goal with
    | Hmod : (_ % 3 <> 0)%Z |- _ => exact (Hmod Hrem3)
    end.
  }
  assert (Hrem4 : (Z.rem i 4 =? 0)%Z = false).
  {
    apply Z.eqb_neq.
    intro Hrem4.
    match goal with
    | Hmod : (_ % 4 <> 0)%Z |- _ => exact (Hmod Hrem4)
    end.
  }
  unfold transformed_value.
  rewrite Hrem3.
  rewrite Hrem4.
  simpl.
  entailer!.
Qed.

Lemma proof_of_p142_sum_squares_return_wit_1 : p142_sum_squares_return_wit_1.
Proof.
  pre_process.
  match goal with
  | Hsum : sum = transformed_prefix_sum i input_l,
    Hge : i >= lst_size_pre,
    Hle : i <= lst_size_pre |- _ =>
      assert (Hi : i = lst_size_pre) by lia;
      subst i
  end.
  match goal with Hsum : sum = transformed_prefix_sum lst_size_pre input_l |- _ => rewrite Hsum end.
  unfold problem_142_spec, transformed_prefix_sum, transformed_sum_from.
  match goal with Hlen : lst_size_pre = Zlength input_l |- _ => rewrite Hlen end.
  rewrite sublist_self by lia.
  simpl.
  entailer!.
Qed.
