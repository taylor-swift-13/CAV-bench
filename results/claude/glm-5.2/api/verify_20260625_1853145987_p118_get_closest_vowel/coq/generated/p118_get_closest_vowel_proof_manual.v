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
From SimpleC.EE.CAV.verify_20260625_1853145987_p118_get_closest_vowel Require Import p118_get_closest_vowel_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge p118_get_closest_vowel.
Local Open Scope sac.

Ltac solve_is_vowel :=
  subst;
  unfold is_vowel;
  first [ left; reflexivity
        | right; left; reflexivity
        | right; right; left; reflexivity
        | right; right; right; left; reflexivity
        | right; right; right; right; left; reflexivity
        | right; right; right; right; right; left; reflexivity
        | right; right; right; right; right; right; left; reflexivity
        | right; right; right; right; right; right; right; left; reflexivity
        | right; right; right; right; right; right; right; right; left; reflexivity
        | right; right; right; right; right; right; right; right; right; reflexivity ].

Ltac solve_ascii_bound :=
  match goal with
  | H : ascii_range ?l |- context [Znth ?idx (app ?l (cons 0 nil)) 0] =>
    assert (Hz : Znth idx (app l (cons 0 nil)) 0 = Znth idx l 0)
      by (rewrite app_Znth1; [ reflexivity | lia ]);
    rewrite Hz;
    assert (Hb : 0 <= Znth idx l 0 < 256) by (apply H; lia);
    lia
  end.

Lemma proof_of_is_vowel_code_return_wit_1 : is_vowel_code_return_wit_1.
Proof.
  pre_process. Left. split_pure_spatial.
  - cancel emp.
  - split_pures. + dump_pre_spatial. reflexivity. + dump_pre_spatial. unfold is_vowel; tauto.
Qed.

Lemma proof_of_is_vowel_code_return_wit_2 : is_vowel_code_return_wit_2.
Proof. pre_process. Right. split_pure_spatial. - cancel emp. - split_pures. + dump_pre_spatial. reflexivity. + dump_pre_spatial. solve_is_vowel. Qed.
Lemma proof_of_is_vowel_code_return_wit_3 : is_vowel_code_return_wit_3.
Proof. pre_process. Right. split_pure_spatial. - cancel emp. - split_pures. + dump_pre_spatial. reflexivity. + dump_pre_spatial. solve_is_vowel. Qed.
Lemma proof_of_is_vowel_code_return_wit_4 : is_vowel_code_return_wit_4.
Proof. pre_process. Right. split_pure_spatial. - cancel emp. - split_pures. + dump_pre_spatial. reflexivity. + dump_pre_spatial. solve_is_vowel. Qed.
Lemma proof_of_is_vowel_code_return_wit_5 : is_vowel_code_return_wit_5.
Proof. pre_process. Right. split_pure_spatial. - cancel emp. - split_pures. + dump_pre_spatial. reflexivity. + dump_pre_spatial. solve_is_vowel. Qed.
Lemma proof_of_is_vowel_code_return_wit_6 : is_vowel_code_return_wit_6.
Proof. pre_process. Right. split_pure_spatial. - cancel emp. - split_pures. + dump_pre_spatial. reflexivity. + dump_pre_spatial. solve_is_vowel. Qed.
Lemma proof_of_is_vowel_code_return_wit_7 : is_vowel_code_return_wit_7.
Proof. pre_process. Right. split_pure_spatial. - cancel emp. - split_pures. + dump_pre_spatial. reflexivity. + dump_pre_spatial. solve_is_vowel. Qed.
Lemma proof_of_is_vowel_code_return_wit_8 : is_vowel_code_return_wit_8.
Proof. pre_process. Right. split_pure_spatial. - cancel emp. - split_pures. + dump_pre_spatial. reflexivity. + dump_pre_spatial. solve_is_vowel. Qed.
Lemma proof_of_is_vowel_code_return_wit_9 : is_vowel_code_return_wit_9.
Proof. pre_process. Right. split_pure_spatial. - cancel emp. - split_pures. + dump_pre_spatial. reflexivity. + dump_pre_spatial. solve_is_vowel. Qed.
Lemma proof_of_is_vowel_code_return_wit_10 : is_vowel_code_return_wit_10.
Proof. pre_process. Right. split_pure_spatial. - cancel emp. - split_pures. + dump_pre_spatial. reflexivity. + dump_pre_spatial. solve_is_vowel. Qed.
Lemma proof_of_is_vowel_code_return_wit_11 : is_vowel_code_return_wit_11.
Proof. pre_process. Right. split_pure_spatial. - cancel emp. - split_pures. + dump_pre_spatial. reflexivity. + dump_pre_spatial. solve_is_vowel. Qed.

Lemma proof_of_p118_get_closest_vowel_entail_wit_1 : p118_get_closest_vowel_entail_wit_1.
Proof.
  pre_process. subst retval. split_pure_spatial.
  - cancel ((&("n")) # Int |-> len).
    cancel (CharArray.full word_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity.
    unfold no_candidate_after; intros j [Hj1 Hj2]; exfalso; lia.
Qed.

Lemma proof_of_p118_get_closest_vowel_entail_wit_2_1 : p118_get_closest_vowel_entail_wit_2_1.
Proof.
  pre_process. split_pure_spatial.
  - cancel (CharArray.full word_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity; try solve_ascii_bound.
    unfold no_candidate_after; intros j [Hj1 Hj2].
    destruct (Z.eq_dec i j) as [Heq | Hneq].
    + subst j. unfold closest_vowel_candidate; intro Hc.
      destruct Hc as [Hr [Hl [Hc Hv]]].
      unfold is_consonant in Hl; destruct Hl as [Ha Hn].
      assert (Hz : Znth (i - 1) (app l (cons 0 nil)) 0 = Znth (i - 1) l 0)
        by (rewrite app_Znth1; [ reflexivity | lia ]).
      exfalso. eapply Hn. rewrite <- Hz. assumption.
    + assert (Hij : i < j) by lia.
      match goal with H : no_candidate_after i l |- _ => apply (H j); split; assumption end.
Qed.

Lemma proof_of_p118_get_closest_vowel_entail_wit_2_2 : p118_get_closest_vowel_entail_wit_2_2.
Proof.
  pre_process. split_pure_spatial.
  - cancel (CharArray.full word_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity; try solve_ascii_bound.
    unfold no_candidate_after; intros j [Hj1 Hj2].
    destruct (Z.eq_dec i j) as [Heq | Hneq].
    + subst j. unfold closest_vowel_candidate; intro Hc.
      destruct Hc as [Hr [Hl [Hc Hv]]].
      unfold is_consonant in Hv; destruct Hv as [Ha Hn].
      assert (Hz : Znth (i + 1) (app l (cons 0 nil)) 0 = Znth (i + 1) l 0)
        by (rewrite app_Znth1; [ reflexivity | lia ]).
      exfalso. eapply Hn. rewrite <- Hz. assumption.
    + assert (Hij : i < j) by lia.
      match goal with H : no_candidate_after i l |- _ => apply (H j); split; assumption end.
Qed.

Lemma proof_of_p118_get_closest_vowel_entail_wit_2_3 : p118_get_closest_vowel_entail_wit_2_3.
Proof.
  pre_process. split_pure_spatial.
  - cancel (CharArray.full word_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity; try solve_ascii_bound.
    unfold no_candidate_after; intros j [Hj1 Hj2].
    destruct (Z.eq_dec i j) as [Heq | Hneq].
    + subst j. unfold closest_vowel_candidate; intro Hc.
      destruct Hc as [Hr [Hl [Hc Hv]]].
      assert (Hz : Znth i (app l (cons 0 nil)) 0 = Znth i l 0)
        by (rewrite app_Znth1; [ reflexivity | lia ]).
      exfalso. rewrite <- Hz in Hc. eauto.
    + assert (Hij : i < j) by lia.
      match goal with H : no_candidate_after i l |- _ => apply (H j); split; assumption end.
Qed.

Lemma proof_of_p118_get_closest_vowel_return_wit_1 : p118_get_closest_vowel_return_wit_1.
Proof.
  pre_process. Exists nil 0. split_pure_spatial.
  - replace (0 + 1) with 1 by reflexivity.
    rewrite (CharArray.undef_seg_empty retval 1).
    cancel (CharArray.full retval 1 (app nil (cons 0 nil))).
    cancel (CharArray.full word_pre (len + 1) (app l (cons 0 nil))).
    cancel emp.
  - split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity;
      try (intros k [Hk1 Hk2]; exfalso; lia).
    unfold problem_118_spec; right; split.
    + intros k [Hk1 Hk2].
      match goal with H : no_candidate_after i l |- _ => apply (H k); split; lia end.
    + reflexivity.
Qed.

Lemma proof_of_p118_get_closest_vowel_return_wit_2 : p118_get_closest_vowel_return_wit_2.
Proof.
  pre_process.
  Exists (cons (signed_last_nbits (Znth i (app l (cons 0 nil)) 0) 8) nil) 1.
  split_pure_spatial.
  - replace ((0 + 1) + 1) with 2 by reflexivity.
    replace (1 + 1) with 2 by reflexivity.
    rewrite (CharArray.undef_seg_empty retval 2).
    rewrite app_nil_l.
    cancel (CharArray.full retval 2
              (app (cons (signed_last_nbits (Znth i (app l (cons 0 nil)) 0) 8) nil)
                   (cons 0 nil))).
    cancel (CharArray.full word_pre (len + 1) (app l (cons 0 nil))).
    cancel emp.
  - split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity; try (simpl; reflexivity).
    all: match goal with
    | |- (forall _ : Z, _) =>
      intros k [Hk1 Hk2]; simpl;
      assert (Hz : Znth i (app l (cons 0 nil)) 0 = Znth i l 0)
        by (rewrite app_Znth1; [ reflexivity | lia ]);
      rewrite Hz; unfold signed_last_nbits;
      assert (Hmod : Znth i l 0 mod 2 ^ 8 = Znth i l 0)
        by (replace (2 ^ 8) with 256 by reflexivity;
            assert (0 <= Znth i l 0 < 256) by lia;
            apply Z.mod_small; assumption);
      rewrite Hmod; destruct (zlt (Znth i l 0) (2 ^ (8 - 1))); lia
    | |- problem_118_spec _ _ =>
      unfold problem_118_spec; left; exists i; split;
      [ unfold closest_vowel_candidate; split; [ lia | ];
        split;
        [ unfold is_consonant; split;
          [ unfold alpha_range in *;
            match goal with H : (forall _, _ -> _) |- _ => apply (H (i - 1)); lia end
          | intro Hv;
            assert (Hz : Znth (i - 1) (app l (cons 0 nil)) 0 = Znth (i - 1) l 0)
              by (rewrite app_Znth1; [ reflexivity | lia ]);
            exfalso; eapply Hv; rewrite <- Hz; assumption ]
        | split;
          [ assert (Hz : Znth i (app l (cons 0 nil)) 0 = Znth i l 0)
              by (rewrite app_Znth1; [ reflexivity | lia ]);
            rewrite Hz; assumption
          | unfold is_consonant; split;
            [ unfold alpha_range in *;
              match goal with H : (forall _, _ -> _) |- _ => apply (H (i + 1)); lia end
            | intro Hv;
              assert (Hz : Znth (i + 1) (app l (cons 0 nil)) 0 = Znth (i + 1) l 0)
                by (rewrite app_Znth1; [ reflexivity | lia ]);
              exfalso; rewrite <- Hz in Hv; eapply Hv; assumption ] ] ]
      | split;
        [ assumption
        | assert (Hz : Znth i (app l (cons 0 nil)) 0 = Znth i l 0)
            by (rewrite app_Znth1; [ reflexivity | lia ]);
          assert (Halpha : is_alpha (Znth i l 0))
            by (unfold alpha_range in *;
                match goal with H : (forall _, _ -> _) |- _ => apply (H i); lia end);
          unfold is_alpha in Halpha;
          destruct Halpha as [[Ha Hb] | [Ha Hb]];
          assert (Hsln : signed_last_nbits (Znth i (app l (cons 0 nil)) 0) 8 = Znth i l 0)
            by (rewrite Hz; unfold signed_last_nbits;
                assert (Hmod : Znth i l 0 mod 2 ^ 8 = Znth i l 0)
                  by (replace (2 ^ 8) with 256 by reflexivity;
                      assert (0 <= Znth i l 0 < 256) by lia;
                      apply Z.mod_small; assumption);
                rewrite Hmod; destruct (zlt (Znth i l 0) (2 ^ (8 - 1))); lia);
          rewrite Hsln; reflexivity ]
    end.
Qed.

Lemma proof_of_p118_get_closest_vowel_return_wit_3 : p118_get_closest_vowel_return_wit_3.
Proof.
  pre_process. Exists nil 0. split_pure_spatial.
  - replace (0 + 1) with 1 by reflexivity.
    rewrite (CharArray.undef_seg_empty retval 1).
    cancel (CharArray.full retval 1 (app nil (cons 0 nil))).
    cancel (CharArray.full word_pre (len + 1) (app l (cons 0 nil))).
    cancel emp.
  - split_pures; dump_pre_spatial; try assumption; try lia; try reflexivity;
      try (intros k [Hk1 Hk2]; exfalso; lia).
    unfold problem_118_spec; right; split.
    + intros k [Hk1 Hk2]; exfalso; lia.
    + reflexivity.
Qed.
