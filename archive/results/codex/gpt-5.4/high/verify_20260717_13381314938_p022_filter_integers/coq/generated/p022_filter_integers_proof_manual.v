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
From SimpleC.EE.CAV.verify_20260717_13381314938_p022_filter_integers Require Import p022_filter_integers_goal.
From SimpleC.EE.CAV.verify_20260717_13381314938_p022_filter_integers Require Import p022_filter_integers_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p022_filter_integers.
Local Open Scope sac.

Lemma proof_of_filter_integers_entail_wit_1 : filter_integers_entail_wit_1.
Proof.
  right.
  intros.
  entailer!.
Qed.

Lemma proof_of_filter_integers_entail_wit_2_1 : filter_integers_entail_wit_2_1.
Proof.
  right.
  intros.
  split_pure_spatial.
  all: try match goal with
  | |- Zlength (_ +:: _) = _ =>
      rewrite Zlength_app_cons;
      rewrite PreH12;
      lia
  end.
  assert (Hfilter_app :
        forall ts vs t v,
          Zlength ts = Zlength vs ->
          filter_integer_payloads (ts ++ t :: nil) (vs ++ v :: nil) =
          (if Z.eqb t 0
           then app (filter_integer_payloads ts vs) (v :: nil)
           else filter_integer_payloads ts vs)).
    {
      intros ts.
      induction ts as [|th ts IH]; intros vs t v Hlen.
      - destruct vs as [|vh vs].
        + simpl. destruct (Z.eqb t 0); reflexivity.
        + rewrite !Zlength_correct in Hlen.
          simpl in Hlen.
          lia.
      - destruct vs as [|vh vs].
        + rewrite !Zlength_correct in Hlen.
          simpl in Hlen.
          lia.
        + rewrite !Zlength_correct in Hlen.
          simpl in Hlen.
          assert (Hlen' : Zlength ts = Zlength vs).
          {
            rewrite !Zlength_correct.
            lia.
          }
          destruct (Z.eqb th 0) eqn:Hth.
          * simpl.
            rewrite IH by exact Hlen'.
            destruct (Z.eqb t 0) eqn:Ht; simpl.
            -- rewrite Hth.
               simpl.
               change ((vh :: filter_integer_payloads ts vs) +:: v)
                 with (vh :: (filter_integer_payloads ts vs +:: v)).
               reflexivity.
            -- reflexivity.
          * simpl.
            rewrite IH by exact Hlen'.
            destruct (Z.eqb t 0) eqn:Ht.
            -- rewrite Hth.
               simpl.
               reflexivity.
            -- rewrite Hth.
               simpl.
               reflexivity.
    }
    set (n := Z.to_nat i).
    assert (Hn_tags_lt : (n < length tags)%nat).
    {
      subst n.
      rewrite Zlength_correct in PreH7.
      lia.
    }
    assert (Hn_values_lt : (n < length values)%nat).
    {
      subst n.
      rewrite Zlength_correct in PreH8.
      lia.
    }
    destruct (skipn n tags) as [|tag tag_rest] eqn:Hskip_tags.
    {
      apply f_equal with (f := @length Z) in Hskip_tags.
      rewrite length_skipn in Hskip_tags.
      simpl in Hskip_tags.
      lia.
    }
    destruct (skipn n values) as [|value value_rest] eqn:Hskip_values.
    {
      apply f_equal with (f := @length Z) in Hskip_values.
      rewrite length_skipn in Hskip_values.
      simpl in Hskip_values.
      lia.
    }
    assert (Htags_full : tags = firstn n tags ++ tag :: tag_rest).
    {
      transitivity (firstn n tags ++ skipn n tags).
      - symmetry.
        apply firstn_skipn.
      - rewrite Hskip_tags.
        reflexivity.
    }
    assert (Hvalues_full : values = firstn n values ++ value :: value_rest).
    {
      transitivity (firstn n values ++ skipn n values).
      - symmetry.
        apply firstn_skipn.
      - rewrite Hskip_values.
        reflexivity.
    }
    assert (Htag_zero : tag = 0).
    {
      unfold Znth in PreH1.
      rewrite Htags_full in PreH1.
      rewrite app_nth2 in PreH1.
      2: {
        rewrite firstn_length_le by lia.
        lia.
      }
      replace (Z.to_nat i - length (firstn n tags))%nat with 0%nat in PreH1.
      2: {
        subst n.
        rewrite firstn_length_le by (rewrite Zlength_correct in PreH7; lia).
        lia.
      }
      simpl in PreH1.
      exact PreH1.
    }
    assert (Hvalue_eq : value = Znth i values 0).
    {
      unfold Znth.
      rewrite Hvalues_full.
      rewrite app_nth2.
      2: {
        rewrite firstn_length_le by lia.
        lia.
      }
      replace (Z.to_nat i - length (firstn n values))%nat with 0%nat.
      2: {
        subst n.
        rewrite firstn_length_le by (rewrite Zlength_correct in PreH8; lia).
        lia.
      }
      simpl.
      reflexivity.
    }
    assert (Htags_prefix :
      firstn (S n) tags = firstn n tags ++ tag :: nil).
    {
      rewrite Htags_full at 1.
      replace (S n) with (length (firstn n tags) + 1)%nat.
      2: {
        rewrite firstn_length_le by lia.
        lia.
      }
      rewrite firstn_app.
      rewrite firstn_all2.
      2: {
        rewrite firstn_length_le by lia.
        lia.
      }
      replace
        (Datatypes.length (firstn n tags) + 1 - Datatypes.length (firstn n tags))%nat
        with 1%nat by lia.
      simpl.
      reflexivity.
    }
    assert (Hvalues_prefix :
      firstn (S n) values = firstn n values ++ value :: nil).
    {
      rewrite Hvalues_full at 1.
      replace (S n) with (length (firstn n values) + 1)%nat.
      2: {
        rewrite firstn_length_le by lia.
        lia.
      }
      rewrite firstn_app.
      rewrite firstn_all2.
      2: {
        rewrite firstn_length_le by lia.
        lia.
      }
      replace
        (Datatypes.length (firstn n values) + 1 - Datatypes.length (firstn n values))%nat
        with 1%nat by lia.
      simpl.
      reflexivity.
    }
    unfold problem_22_prefix_c in *.
    rewrite PreH13.
    subst n.
    replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
    rewrite Htags_prefix.
    rewrite Hvalues_prefix.
    rewrite Hfilter_app.
    2: {
      rewrite !Zlength_correct.
      rewrite !firstn_length_le by (rewrite ?Zlength_correct in *; lia).
      reflexivity.
    }
    rewrite Htag_zero.
    simpl.
    rewrite Hvalue_eq.
    reflexivity.
Qed.

Lemma proof_of_filter_integers_entail_wit_2_2 : filter_integers_entail_wit_2_2.
Proof.
  right.
  intros.
  entailer!.
  assert (Hfilter_app :
      forall ts vs t v,
        Zlength ts = Zlength vs ->
        filter_integer_payloads (ts ++ t :: nil) (vs ++ v :: nil) =
        (if Z.eqb t 0
         then app (filter_integer_payloads ts vs) (v :: nil)
         else filter_integer_payloads ts vs)).
  {
    intros ts.
    induction ts as [|th ts IH]; intros vs t v Hlen.
    - destruct vs as [|vh vs].
      + simpl. destruct (Z.eqb t 0); reflexivity.
      + rewrite !Zlength_correct in Hlen.
        simpl in Hlen.
        lia.
    - destruct vs as [|vh vs].
      + rewrite !Zlength_correct in Hlen.
        simpl in Hlen.
        lia.
      + rewrite !Zlength_correct in Hlen.
        simpl in Hlen.
        assert (Hlen' : Zlength ts = Zlength vs).
        {
          rewrite !Zlength_correct.
          lia.
        }
        destruct (Z.eqb th 0) eqn:Hth.
        * simpl.
          rewrite IH by exact Hlen'.
          destruct (Z.eqb t 0) eqn:Ht; simpl.
          -- rewrite Hth.
             simpl.
             change ((vh :: filter_integer_payloads ts vs) +:: v)
               with (vh :: (filter_integer_payloads ts vs +:: v)).
             reflexivity.
          -- reflexivity.
        * simpl.
          rewrite IH by exact Hlen'.
          destruct (Z.eqb t 0) eqn:Ht.
          -- rewrite Hth.
             simpl.
             reflexivity.
          -- rewrite Hth.
             simpl.
             reflexivity.
  }
  set (n := Z.to_nat i).
  assert (Hn_tags_lt : (n < length tags)%nat).
  {
    subst n.
    rewrite Zlength_correct in PreH7.
    lia.
  }
  assert (Hn_values_lt : (n < length values)%nat).
  {
    subst n.
    rewrite Zlength_correct in PreH8.
    lia.
  }
  destruct (skipn n tags) as [|tag tag_rest] eqn:Hskip_tags.
  {
    apply f_equal with (f := @length Z) in Hskip_tags.
    rewrite length_skipn in Hskip_tags.
    simpl in Hskip_tags.
    lia.
  }
  destruct (skipn n values) as [|value value_rest] eqn:Hskip_values.
  {
    apply f_equal with (f := @length Z) in Hskip_values.
    rewrite length_skipn in Hskip_values.
    simpl in Hskip_values.
    lia.
  }
  assert (Htags_full : tags = firstn n tags ++ tag :: tag_rest).
  {
    transitivity (firstn n tags ++ skipn n tags).
    - symmetry.
      apply firstn_skipn.
    - rewrite Hskip_tags.
      reflexivity.
  }
  assert (Hvalues_full : values = firstn n values ++ value :: value_rest).
  {
    transitivity (firstn n values ++ skipn n values).
    - symmetry.
      apply firstn_skipn.
    - rewrite Hskip_values.
      reflexivity.
  }
  assert (Htag_nz : Z.eqb tag 0 = false).
  {
    apply Z.eqb_neq.
    intro Htag.
    apply PreH1.
    unfold Znth.
    rewrite Htags_full.
    rewrite app_nth2.
    2: {
      rewrite firstn_length_le by lia.
      lia.
    }
    replace (Z.to_nat i - length (firstn n tags))%nat with 0%nat.
    2: {
      subst n.
      rewrite firstn_length_le by (rewrite Zlength_correct in PreH7; lia).
      lia.
    }
    simpl.
    exact Htag.
  }
  assert (Htags_prefix :
    firstn (S n) tags = firstn n tags ++ tag :: nil).
  {
    rewrite Htags_full at 1.
    replace (S n) with (length (firstn n tags) + 1)%nat.
    2: {
      rewrite firstn_length_le by lia.
      lia.
    }
    rewrite firstn_app.
    rewrite firstn_all2.
    2: {
      rewrite firstn_length_le by lia.
      lia.
    }
    replace
      (Datatypes.length (firstn n tags) + 1 - Datatypes.length (firstn n tags))%nat
      with 1%nat by lia.
    simpl.
    reflexivity.
  }
  assert (Hvalues_prefix :
    firstn (S n) values = firstn n values ++ value :: nil).
  {
    rewrite Hvalues_full at 1.
    replace (S n) with (length (firstn n values) + 1)%nat.
    2: {
      rewrite firstn_length_le by lia.
      lia.
    }
    rewrite firstn_app.
    rewrite firstn_all2.
    2: {
      rewrite firstn_length_le by lia.
      lia.
    }
    replace
      (Datatypes.length (firstn n values) + 1 - Datatypes.length (firstn n values))%nat
      with 1%nat by lia.
    simpl.
    reflexivity.
  }
  unfold problem_22_prefix_c in *.
  rewrite PreH13.
  subst n.
  replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
  rewrite Htags_prefix.
  rewrite Hvalues_prefix.
  rewrite Hfilter_app.
  2: {
    rewrite !Zlength_correct.
    rewrite !firstn_length_le by (rewrite ?Zlength_correct in *; lia).
    reflexivity.
  }
  rewrite Htag_nz.
  reflexivity.
Qed.

Lemma proof_of_filter_integers_return_wit_1 : filter_integers_return_wit_1.
Proof.
  intros.
  right.
  Exists output_2, output_size, data_2.
  entailer!.
  unfold problem_22_spec_c.
  unfold problem_22_prefix_c in PreH12.
  assert (Hi_eq : i = values_size_pre) by lia.
  subst i.
  replace (Z.to_nat values_size_pre) with (length tags) in PreH12.
  2: {
    rewrite Zlength_correct in PreH6.
    lia.
  }
  rewrite firstn_all2 in PreH12 by reflexivity.
  replace (Z.to_nat values_size_pre) with (length values) in PreH12.
  2: {
    rewrite Zlength_correct in PreH7.
    lia.
  }
  rewrite firstn_all2 in PreH12 by reflexivity.
  exact PreH12.
Qed.
