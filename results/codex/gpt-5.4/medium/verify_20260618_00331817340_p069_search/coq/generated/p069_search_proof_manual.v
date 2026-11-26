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
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p069_search.
Local Open Scope sac.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import int_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import undef_uint_array_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import array_shape_strategy_proof.
Require Import SimpleC.EE.CAV.verify_20260618_00331817340_p069_search.p069_search_goal.

Lemma proof_of_p069_search_safety_wit_14 : p069_search_safety_wit_14.
Proof.
  pre_process.
  split_pures.
  - prop_apply (IntArray.full_Zlength lst_pre lst_size_pre input_l).
    Intros_p Hzlen.
    prop_apply (IntArray.full_length_range lst_pre lst_size_pre input_l).
    Intros_p Hrange.
    dump_pre_spatial.
    unfold search_inner_state_69 in H13.
    cbn in H13.
    destruct H13 as (Hi_range & Hj_range & Hvals & Hcnts & _).
    subst vals_l.
    rewrite sizeof_int in Hrange.
    assert (Hcount_bound: forall x l, 0 <= zcount_69 x l <= Zlength l).
    {
      intros x l.
      unfold zcount_69.
      split.
      - lia.
      - rewrite Zlength_correct.
        apply Nat2Z.inj_le.
        induction l as [| a l IH]; simpl.
        + lia.
        + destruct (Z.eqb x a); simpl; lia.
    }
    assert (Hupdate_bound:
      forall fuel vals0 cnts0 x0 k,
        0 <= k ->
        Znth k (update_first_count_69 fuel x0 vals0 cnts0) 0 <= Znth k cnts0 0 + 1).
    {
      induction fuel as [| fuel IH]; intros vals0 cnts0 x0 k Hk;
        destruct vals0 as [| v vs];
        destruct cnts0 as [| c cs];
        simpl; try lia.
      destruct (Z.eq_dec k 0) as [-> | Hneq].
      - destruct (Z.eqb x0 v) eqn:Heq; unfold Znth; simpl; lia.
      - assert (0 < k) by lia.
        destruct (Z.eqb x0 v) eqn:Heq; simpl.
        + rewrite !Znth_cons by lia.
          lia.
        + rewrite !Znth_cons by lia.
          specialize (IH vs cs x0 (k - 1) ltac:(lia)).
          lia.
    }
    assert (Hmap_nth:
      Znth j
        (map (fun v => zcount_69 v (firstn (Z.to_nat i) input_l))
          (seen_values_aux_69 nil (firstn (Z.to_nat i) input_l))) 0 =
      zcount_69
        (Znth j (seen_values_aux_69 nil (firstn (Z.to_nat i) input_l)) 0)
        (firstn (Z.to_nat i) input_l)).
    {
      unfold Znth.
      destruct
        (lt_dec (Z.to_nat j)
          (length (seen_values_aux_69 nil (firstn (Z.to_nat i) input_l))))
        as [Hj_nat | Hj_nat].
      2:{
        exfalso.
        apply Hj_nat.
        rewrite H8 in H0.
        rewrite Zlength_correct in H0.
        apply Nat2Z.inj_lt.
        lia.
      }
      rewrite
        (@map_nth_len
          Z Z
          (fun v => zcount_69 v (firstn (Z.to_nat i) input_l))
          (seen_values_aux_69 nil (firstn (Z.to_nat i) input_l))
          (Z.to_nat j) 0 0)
        by exact Hj_nat.
      reflexivity.
    }
    assert (Hbase_bound:
      Znth j
        (map (fun v => zcount_69 v (firstn (Z.to_nat i) input_l))
          (seen_values_aux_69 nil (firstn (Z.to_nat i) input_l))) 0 <= i).
    {
      rewrite Hmap_nth.
      destruct (Hcount_bound
        (Znth j (seen_values_aux_69 nil (firstn (Z.to_nat i) input_l)) 0)
        (firstn (Z.to_nat i) input_l)) as (_ & Hle).
      rewrite Zlength_correct in Hle.
      rewrite length_firstn in Hle.
      rewrite Nat2Z.inj_min in Hle.
      rewrite Zlength_correct in Hzlen.
      rewrite Z.min_l in Hle by lia.
      replace (Z.of_nat (Z.to_nat i)) with i in Hle by lia.
      exact Hle.
    }
    pose proof
      (Hupdate_bound
        (Z.to_nat j)
        (seen_values_aux_69 nil (firstn (Z.to_nat i) input_l))
        (map (fun v => zcount_69 v (firstn (Z.to_nat i) input_l))
          (seen_values_aux_69 nil (firstn (Z.to_nat i) input_l)))
        (Znth i input_l 0)
        j H9) as Hupd.
    rewrite Hcnts.
    assert (Hsize_bound: lst_size_pre <= 1073741824).
    {
      change Int.max_unsigned with 4294967295 in Hrange.
      lia.
    }
    assert (Hcnt_bound:
      Znth j
        (update_first_count_69 (Z.to_nat j) (Znth i input_l 0)
          (seen_values_aux_69 nil (firstn (Z.to_nat i) input_l))
          (map (fun v => zcount_69 v (firstn (Z.to_nat i) input_l))
            (seen_values_aux_69 nil (firstn (Z.to_nat i) input_l)))) 0 <= i + 1)
      by lia.
    replace (j - 0) with j by lia.
    lia.
  - dump_pre_spatial.
    unfold search_inner_state_69 in H13.
    cbn in H13.
    destruct H13 as (_ & _ & _ & Hcnts & _).
    assert (Hcount_nonneg: forall x l, 0 <= zcount_69 x l).
    {
      intros x l.
      unfold zcount_69.
      lia.
    }
    assert (Hupdate_nonneg:
      forall fuel vals0 cnts0 x0 k,
        0 <= k ->
        0 <= Znth k cnts0 0 ->
        0 <= Znth k (update_first_count_69 fuel x0 vals0 cnts0) 0).
    {
      induction fuel as [| fuel IH]; intros vals0 cnts0 x0 k Hk Hnonneg;
        destruct vals0 as [| v vs];
        destruct cnts0 as [| c cs];
        simpl in *; try lia.
      destruct (Z.eq_dec k 0) as [-> | Hneq].
      - destruct (Z.eqb x0 v) eqn:Heq; unfold Znth in *; simpl in *; lia.
      - assert (0 < k) by lia.
        destruct (Z.eqb x0 v) eqn:Heq; simpl.
        + rewrite !Znth_cons by lia.
          rewrite !Znth_cons in Hnonneg by lia.
          lia.
        + rewrite !Znth_cons by lia.
          rewrite !Znth_cons in Hnonneg by lia.
          apply IH; lia.
    }
    pose proof
      (Hupdate_nonneg
        (Z.to_nat j)
        (seen_values_aux_69 nil (firstn (Z.to_nat i) input_l))
        (map (fun v => zcount_69 v (firstn (Z.to_nat i) input_l))
          (seen_values_aux_69 nil (firstn (Z.to_nat i) input_l)))
        (Znth i input_l 0)
        j H9) as Hnonneg.
    assert (Hmap_nth:
      Znth j
        (map (fun v => zcount_69 v (firstn (Z.to_nat i) input_l))
          (seen_values_aux_69 nil (firstn (Z.to_nat i) input_l))) 0 =
      zcount_69
        (Znth j (seen_values_aux_69 nil (firstn (Z.to_nat i) input_l)) 0)
        (firstn (Z.to_nat i) input_l)).
    {
      unfold Znth.
      destruct
        (lt_dec (Z.to_nat j)
          (length (seen_values_aux_69 nil (firstn (Z.to_nat i) input_l))))
        as [Hj_nat | Hj_nat].
      2:{
        exfalso.
        apply Hj_nat.
        rewrite H8 in H0.
        rewrite Zlength_correct in H0.
        apply Nat2Z.inj_lt.
        lia.
      }
      rewrite
        (@map_nth_len
          Z Z
          (fun v => zcount_69 v (firstn (Z.to_nat i) input_l))
          (seen_values_aux_69 nil (firstn (Z.to_nat i) input_l))
          (Z.to_nat j) 0 0)
        by exact Hj_nat.
      reflexivity.
    }
    assert (Hbase_nonneg:
      0 <= Znth j
        (map (fun v => zcount_69 v (firstn (Z.to_nat i) input_l))
          (seen_values_aux_69 nil (firstn (Z.to_nat i) input_l))) 0).
    {
      rewrite Hmap_nth.
      apply Hcount_nonneg.
    }
    specialize (Hnonneg Hbase_nonneg).
    rewrite Hcnts.
    replace (j - 0) with j by lia.
    lia.
Qed.
