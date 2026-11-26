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
From SimpleC.EE.CAV.verify_20260721_19142712363_p023_strlen Require Import p023_strlen_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p023_strlen.
Local Open Scope sac.

Lemma proof_of_p023_strlen_entail_wit_2 : p023_strlen_entail_wit_2.
Proof.
  pre_process.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (n + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial. exact H0.
    + dump_pre_spatial. exact H1.
    + dump_pre_spatial. lia.
    + dump_pre_spatial.
      assert (Hi_lt_n : i < n).
      { destruct (Z.eq_dec i n) as [Heq | Hneq].
        - exfalso.
          assert (Hge : n >= Zlength l) by (rewrite H4; lia).
          assert (Hterm : Znth n (l ++ 0 :: nil) 0 = 0).
          { rewrite (app_Znth2 0 l (0 :: nil) n Hge).
            rewrite H4.
            replace (n - n) with 0 by lia.
            apply Znth0_cons. }
          rewrite Heq in H.
          rewrite Hterm in H.
          congruence.
        - lia. }
      lia.
    + dump_pre_spatial. exact H4.
    + dump_pre_spatial. exact H5.
    + dump_pre_spatial.
      intros k Hk.
      destruct (Z.eq_dec k i) as [Heq | Hneq].
      * subst k.
        assert (Hi_lt_n : i < n).
        { destruct (Z.eq_dec i n) as [Hi | Hni].
          - exfalso.
            assert (Hge : n >= Zlength l) by (rewrite H4; lia).
            assert (Hterm : Znth n (l ++ 0 :: nil) 0 = 0).
            { rewrite (app_Znth2 0 l (0 :: nil) n Hge).
              rewrite H4.
              replace (n - n) with 0 by lia.
              apply Znth0_cons. }
            rewrite Hi in H.
            rewrite Hterm in H.
            congruence.
          - lia. }
        assert (Hilt : 0 <= i < Zlength l) by (rewrite H4; lia).
        rewrite (app_Znth1 0 l (0 :: nil) i Hilt) in H.
        exact H.
      * apply H6. split; [exact (proj1 Hk) | lia].
Qed.

Lemma proof_of_p023_strlen_return_wit_1 : p023_strlen_return_wit_1.
Proof.
  pre_process.
  assert (Hi : i = n).
  { destruct (Z.eq_dec i n) as [Heq | Hneq].
    - exact Heq.
    - exfalso.
      assert (Hilt : 0 <= i < Zlength l) by (rewrite H4; lia).
      rewrite (app_Znth1 0 l (0 :: nil) i Hilt) in H.
      unfold problem_23_pre in H5.
      assert (Hne : Znth i l 0 <> 0) by (apply H5; split; [lia | rewrite H4; lia]).
      congruence. }
  split_pure_spatial.
  - cancel (CharArray.full str_pre (n + 1) (app l (cons 0 nil))).
  - split_pures.
    + dump_pre_spatial.
      intros k Hk.
      unfold problem_23_pre in H5.
      apply H5.
      split; [exact (proj1 Hk) | rewrite H4; exact (proj2 Hk)].
    + dump_pre_spatial. exact Hi.
    + dump_pre_spatial.
      unfold problem_23_spec.
      rewrite H4. exact Hi.
Qed.
