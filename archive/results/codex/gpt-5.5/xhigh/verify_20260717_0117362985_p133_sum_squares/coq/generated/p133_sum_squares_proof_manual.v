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
From SimpleC.EE.CAV.verify_20260717_0117362985_p133_sum_squares Require Import p133_sum_squares_goal.
From SimpleC.EE.CAV.verify_20260717_0117362985_p133_sum_squares Require Import p133_sum_squares_proof_auto.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p133_sum_squares.
Local Open Scope sac.

Lemma proof_of_sum_squares_safety_wit_3 : sum_squares_safety_wit_3.
Proof.
  pre_process.
  entailer!.
  all: unfold problem_133_pre_z in PreH6;
       destruct PreH6 as [_ Hpre];
       specialize (Hpre i ltac:(lia));
       destruct Hpre as [Hd _].
  - intro Hzero; lia.
  - apply or_intror. intro Hminus; lia.
Qed. 

Lemma proof_of_sum_squares_safety_wit_4 : sum_squares_safety_wit_4.
Proof.
  pre_process.
  entailer!.
  all: unfold problem_133_pre_z in PreH6;
       destruct PreH6 as [_ Hpre];
       specialize (Hpre i ltac:(lia));
       destruct Hpre as [Hd _].
  - intro Hzero; lia.
  - apply or_intror. intro Hminus; lia.
Qed. 

Lemma proof_of_sum_squares_safety_wit_6 : sum_squares_safety_wit_6.
Proof.
  pre_process.
  entailer!.
  all: unfold problem_133_pre_z in PreH7;
       destruct PreH7 as [_ Hpre];
       specialize (Hpre i ltac:(lia));
       destruct Hpre as [_ [_ [Hz _]]];
       unfold ceil_ratio_133 in Hz;
       assert (Hltb: (0 <? Z.rem (Znth i nums 0) (Znth i dens 0)) = true)
         by (apply Z.ltb_lt; lia);
       rewrite Hltb in Hz;
       lia.
Qed. 

Lemma proof_of_sum_squares_safety_wit_8 : sum_squares_safety_wit_8.
Proof.
  pre_process.
  entailer!.
  all: unfold problem_133_pre_z in PreH7;
       destruct PreH7 as [_ Hpre];
       specialize (Hpre i ltac:(lia));
       destruct Hpre as [_ [_ [_ [_ Hrange]]]];
       assert (Hfirstn_succ:
         forall (l : list Z) (j : Z) (d : Z),
           0 <= j < Zlength l ->
           firstn (Z.to_nat (j + 1)) l =
             firstn (Z.to_nat j) l ++ cons (Znth j l d) nil) by
         (intros l j d Hj;
          rewrite Zlength_correct in Hj;
          replace (Z.to_nat (j + 1)) with (S (Z.to_nat j)) by lia;
          unfold Znth;
          assert (Hnth:
            firstn (S (Z.to_nat j)) l =
              firstn (Z.to_nat j) l ++ cons (nth (Z.to_nat j) l d) nil) by
            (remember (Z.to_nat j) as n;
             assert (n < length l)%nat by lia;
             clear Heqn Hj j;
             revert l H;
             induction n as [|n IH]; intros [|a l] Hlt; simpl in *; try lia; auto;
             rewrite IH by lia;
             reflexivity);
          exact Hnth);
       assert (Happend:
         forall ns ds n d,
           length ns = length ds ->
           sum_squares_ratio_133 (ns ++ cons n nil) (ds ++ cons d nil) =
             sum_squares_ratio_133 ns ds + ceil_ratio_133 n d * ceil_ratio_133 n d) by
         (induction ns as [|n0 ns IH]; intros [|d0 ds] n d Hlen; simpl in *; try discriminate;
          [ring | inversion Hlen; rewrite IH by assumption; ring]);
       assert (Hstep:
         problem_133_prefix_z nums dens (i + 1)
           (sum + ((Z.quot (Znth i nums 0) (Znth i dens 0)) + 1) *
                  ((Z.quot (Znth i nums 0) (Znth i dens 0)) + 1))) by
         (unfold problem_133_prefix_z in *;
          rewrite (Hfirstn_succ nums i 0) by lia;
          rewrite (Hfirstn_succ dens i 0) by lia;
          rewrite Happend;
          [unfold ceil_ratio_133;
           assert (Hltb: (0 <? Z.rem (Znth i nums 0) (Znth i dens 0)) = true)
             by (apply Z.ltb_lt; lia);
           rewrite Hltb; lia
          |rewrite !length_firstn; rewrite !Zlength_correct in *; lia]).
  all: unfold problem_133_prefix_z in Hstep; lia.
Qed. 

Lemma proof_of_sum_squares_safety_wit_9 : sum_squares_safety_wit_9.
Proof.
  pre_process.
  entailer!.
  all: unfold problem_133_pre_z in PreH7;
       destruct PreH7 as [_ Hpre];
       specialize (Hpre i ltac:(lia));
       destruct Hpre as [_ [_ [_ [Hzsq _]]]];
       unfold ceil_ratio_133 in Hzsq;
       assert (Hltb: (0 <? Z.rem (Znth i nums 0) (Znth i dens 0)) = true)
         by (apply Z.ltb_lt; lia);
       rewrite Hltb in Hzsq;
       lia.
Qed. 

Lemma proof_of_sum_squares_safety_wit_10 : sum_squares_safety_wit_10.
Proof.
  pre_process.
  entailer!.
  all: unfold problem_133_pre_z in PreH7;
       destruct PreH7 as [_ Hpre];
       specialize (Hpre i ltac:(lia));
       destruct Hpre as [_ [_ [_ [_ Hrange]]]];
       assert (Hfirstn_succ:
         forall (l : list Z) (j : Z) (d : Z),
           0 <= j < Zlength l ->
           firstn (Z.to_nat (j + 1)) l =
             firstn (Z.to_nat j) l ++ cons (Znth j l d) nil) by
         (intros l j d Hj;
          rewrite Zlength_correct in Hj;
          replace (Z.to_nat (j + 1)) with (S (Z.to_nat j)) by lia;
          unfold Znth;
          assert (Hnth:
            firstn (S (Z.to_nat j)) l =
              firstn (Z.to_nat j) l ++ cons (nth (Z.to_nat j) l d) nil) by
            (remember (Z.to_nat j) as n;
             assert (n < length l)%nat by lia;
             clear Heqn Hj j;
             revert l H;
             induction n as [|n IH]; intros [|a l] Hlt; simpl in *; try lia; auto;
             rewrite IH by lia;
             reflexivity);
          exact Hnth);
       assert (Happend:
         forall ns ds n d,
           length ns = length ds ->
           sum_squares_ratio_133 (ns ++ cons n nil) (ds ++ cons d nil) =
             sum_squares_ratio_133 ns ds + ceil_ratio_133 n d * ceil_ratio_133 n d) by
         (induction ns as [|n0 ns IH]; intros [|d0 ds] n d Hlen; simpl in *; try discriminate;
          [ring | inversion Hlen; rewrite IH by assumption; ring]);
       assert (Hstep:
         problem_133_prefix_z nums dens (i + 1)
           (sum + (Z.quot (Znth i nums 0) (Znth i dens 0)) *
                  (Z.quot (Znth i nums 0) (Znth i dens 0)))) by
         (unfold problem_133_prefix_z in *;
          rewrite (Hfirstn_succ nums i 0) by lia;
          rewrite (Hfirstn_succ dens i 0) by lia;
          rewrite Happend;
          [unfold ceil_ratio_133;
           assert (Hltb: (0 <? Z.rem (Znth i nums 0) (Znth i dens 0)) = false)
             by (apply Z.ltb_ge; lia);
           rewrite Hltb; lia
          |rewrite !length_firstn; rewrite !Zlength_correct in *; lia]).
  all: unfold problem_133_prefix_z in Hstep; lia.
Qed. 

Lemma proof_of_sum_squares_safety_wit_11 : sum_squares_safety_wit_11.
Proof.
  pre_process.
  entailer!.
  all: unfold problem_133_pre_z in PreH7;
       destruct PreH7 as [_ Hpre];
       specialize (Hpre i ltac:(lia));
       destruct Hpre as [_ [_ [_ [Hzsq _]]]];
       unfold ceil_ratio_133 in Hzsq;
       assert (Hltb: (0 <? Z.rem (Znth i nums 0) (Znth i dens 0)) = false)
         by (apply Z.ltb_ge; lia);
       rewrite Hltb in Hzsq;
       lia.
Qed. 

Lemma proof_of_sum_squares_entail_wit_1 : sum_squares_entail_wit_1.
Proof.
  pre_process.
Qed. 

Lemma proof_of_sum_squares_entail_wit_2_1 : sum_squares_entail_wit_2_1.
Proof.
  pre_process.
  entailer!.
  assert (Hfirstn_succ:
    forall (l : list Z) (j : Z) (d : Z),
      0 <= j < Zlength l ->
      firstn (Z.to_nat (j + 1)) l =
        firstn (Z.to_nat j) l ++ cons (Znth j l d) nil).
  {
    intros l j d Hj.
    rewrite Zlength_correct in Hj.
    replace (Z.to_nat (j + 1)) with (S (Z.to_nat j)) by lia.
    unfold Znth.
    assert (Hnth:
      firstn (S (Z.to_nat j)) l =
        firstn (Z.to_nat j) l ++ cons (nth (Z.to_nat j) l d) nil).
    {
      remember (Z.to_nat j) as n.
      assert (n < length l)%nat by lia.
      clear Heqn Hj j.
      revert l H.
      induction n as [|n IH]; intros [|a l] Hlt; simpl in *; try lia; auto.
      rewrite IH by lia.
      reflexivity.
    }
    exact Hnth.
  }
  assert (Happend:
    forall ns ds n d,
      length ns = length ds ->
      sum_squares_ratio_133 (ns ++ cons n nil) (ds ++ cons d nil) =
        sum_squares_ratio_133 ns ds + ceil_ratio_133 n d * ceil_ratio_133 n d).
  {
    induction ns as [|n0 ns IH]; intros [|d0 ds] n d Hlen; simpl in *; try discriminate.
    - ring.
    - inversion Hlen.
      rewrite IH by assumption.
      ring.
  }
  unfold problem_133_prefix_z in *.
  rewrite (Hfirstn_succ nums i 0) by lia.
  rewrite (Hfirstn_succ dens i 0) by lia.
  rewrite Happend.
  - unfold ceil_ratio_133.
    assert (Hltb: (0 <? Z.rem (Znth i nums 0) (Znth i dens 0)) = true)
      by (apply Z.ltb_lt; lia).
    rewrite Hltb.
    lia.
  - rewrite !length_firstn.
    rewrite !Zlength_correct in *.
    lia.
Qed. 

Lemma proof_of_sum_squares_entail_wit_2_2 : sum_squares_entail_wit_2_2.
Proof.
  pre_process.
  entailer!.
  assert (Hfirstn_succ:
    forall (l : list Z) (j : Z) (d : Z),
      0 <= j < Zlength l ->
      firstn (Z.to_nat (j + 1)) l =
        firstn (Z.to_nat j) l ++ cons (Znth j l d) nil).
  {
    intros l j d Hj.
    rewrite Zlength_correct in Hj.
    replace (Z.to_nat (j + 1)) with (S (Z.to_nat j)) by lia.
    unfold Znth.
    assert (Hnth:
      firstn (S (Z.to_nat j)) l =
        firstn (Z.to_nat j) l ++ cons (nth (Z.to_nat j) l d) nil).
    {
      remember (Z.to_nat j) as n.
      assert (n < length l)%nat by lia.
      clear Heqn Hj j.
      revert l H.
      induction n as [|n IH]; intros [|a l] Hlt; simpl in *; try lia; auto.
      rewrite IH by lia.
      reflexivity.
    }
    exact Hnth.
  }
  assert (Happend:
    forall ns ds n d,
      length ns = length ds ->
      sum_squares_ratio_133 (ns ++ cons n nil) (ds ++ cons d nil) =
        sum_squares_ratio_133 ns ds + ceil_ratio_133 n d * ceil_ratio_133 n d).
  {
    induction ns as [|n0 ns IH]; intros [|d0 ds] n d Hlen; simpl in *; try discriminate.
    - ring.
    - inversion Hlen.
      rewrite IH by assumption.
      ring.
  }
  unfold problem_133_prefix_z in *.
  rewrite (Hfirstn_succ nums i 0) by lia.
  rewrite (Hfirstn_succ dens i 0) by lia.
  rewrite Happend.
  - unfold ceil_ratio_133.
    assert (Hltb: (0 <? Z.rem (Znth i nums 0) (Znth i dens 0)) = false)
      by (apply Z.ltb_ge; lia).
    rewrite Hltb.
    lia.
  - rewrite !length_firstn.
    rewrite !Zlength_correct in *.
    lia.
Qed. 

Lemma proof_of_sum_squares_return_wit_1 : sum_squares_return_wit_1.
Proof.
  pre_process.
  entailer!.
  assert (Hi : i = size_pre) by lia.
  subst i.
  unfold problem_133_prefix_z in PreH9.
  unfold problem_133_spec_z.
  rewrite Zlength_correct in PreH4.
  rewrite Zlength_correct in PreH5.
  rewrite firstn_all2 in PreH9 by lia.
  rewrite firstn_all2 in PreH9 by lia.
  exact PreH9.
Qed. 
