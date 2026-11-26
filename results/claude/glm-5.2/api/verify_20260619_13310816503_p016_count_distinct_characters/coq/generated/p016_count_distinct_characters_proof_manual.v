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
From SimpleC.EE.CAV.verify_20260619_13310816503_p016_count_distinct_characters Require Import p016_count_distinct_characters_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p016_count_distinct_characters.
Local Open Scope sac.

Lemma lower_upper_z : forall x, 65 <= x <= 90 -> lower x = x + 32.
Proof.
  intros x H; unfold lower, is_upper_zb.
  replace (65 <=? x) with true by (symmetry; apply Z.leb_le; lia).
  replace (x <=? 90) with true by (symmetry; apply Z.leb_le; lia).
  reflexivity.
Qed.

Lemma lower_lt_z : forall x, x < 65 -> lower x = x.
Proof.
  intros x H; unfold lower, is_upper_zb.
  replace (65 <=? x) with false by (symmetry; apply Z.leb_gt; lia).
  reflexivity.
Qed.

Lemma lower_gt_z : forall x, x > 90 -> lower x = x.
Proof.
  intros x H; unfold lower, is_upper_zb.
  replace (x <=? 90) with false by (symmetry; apply Z.leb_gt; lia).
  destruct (65 <=? x); reflexivity.
Qed.

Lemma lower_seen_state_extend_match : forall j i l c seen,
  0 <= j ->
  lower_seen_state j i l c seen ->
  lower (Znth j l 0) = c ->
  lower_seen_state (j + 1) i l c 1.
Proof.
  intros j i l c seen Hj Hst Heq.
  unfold lower_seen_state in *.
  destruct Hst as [_ [Hc [_ _]]].
  split.
  - right; reflexivity.
  - split.
    + assumption.
    + split.
      * intros _. exists j; split; [lia|assumption].
      * intros Habs; discriminate Habs.
Qed.

Lemma lower_seen_state_extend_nomatch : forall j i l c seen,
  lower_seen_state j i l c seen ->
  lower (Znth j l 0) <> c ->
  lower_seen_state (j + 1) i l c seen.
Proof.
  intros j i l c seen Hst Hneq.
  unfold lower_seen_state in *.
  destruct Hst as [Hs [Hc [Hex Hall]]].
  repeat split; try assumption.
  - intros H1. destruct (Hex H1) as [k [? ?]]. exists k; split; [lia|assumption].
  - intros H0 k Hk. destruct (Z.eq_dec k j) as [->|Hne].
    + exact Hneq.
    + apply Hall; [assumption|lia].
Qed.

Ltac solve_pure_basic :=
  dump_pre_spatial;
  repeat match goal with H : ?x = ?y |- _ => subst x || subst y end;
  repeat match goal with
         | Hlo : 0 <= ?i, Hhi : ?i < Zlength ?l |- context[Znth ?i (app ?l (cons 0 nil)) 0] =>
             rewrite (app_Znth1 0 l (cons 0 nil) i) by lia
         | Hlo : 0 <= ?i, Hhi : ?i < ?len, Hlen : Zlength ?l = ?len |- context[Znth ?i (app ?l (cons 0 nil)) 0] =>
             rewrite (app_Znth1 0 l (cons 0 nil) i) by lia
         | Hlo : 0 <= ?j, Hij : ?j < ?i, Hi : ?i < Zlength ?l |- context[Znth ?j (app ?l (cons 0 nil)) 0] =>
             rewrite (app_Znth1 0 l (cons 0 nil) j) by lia
         | Hlo : 0 <= ?i, Hhi : ?i < Zlength ?l, H : context[Znth ?i (app ?l (cons 0 nil)) 0] |- _ =>
             rewrite (app_Znth1 0 l (cons 0 nil) i) in H by lia
         | Hlo : 0 <= ?i, Hhi : ?i < ?len, Hlen : Zlength ?l = ?len, H : context[Znth ?i (app ?l (cons 0 nil)) 0] |- _ =>
             rewrite (app_Znth1 0 l (cons 0 nil) i) in H by lia
         | Hlo : 0 <= ?j, Hij : ?j < ?i, Hi : ?i < Zlength ?l, H : context[Znth ?j (app ?l (cons 0 nil)) 0] |- _ =>
             rewrite (app_Znth1 0 l (cons 0 nil) j) in H by lia
         end;
  unfold problem_16_pre, problem_16_spec, count_distinct_lower_upto,
         distinct_lower_prefix, lower, is_upper_zb in *;
  repeat match goal with
         | Hlo : ?x >= 65, Hhi : ?x <= 90 |- context[lower ?x] => change (lower x) with (if ((65 <=? x) && (x <=? 90))%bool then x + 32 else x)
         | Hlo : ?x >= 65, Hhi : ?x <= 90 |- context[if ((65 <=? ?x) && (?x <=? 90))%bool then _ else _] =>
             replace (((65 <=? x) && (x <=? 90))%bool) with true by
               (symmetry; apply Bool.andb_true_iff; split; apply Z.leb_le; lia); simpl
         | Hlo : ?x < 65 |- context[if ((65 <=? ?x) && (?x <=? 90))%bool then _ else _] =>
             replace (((65 <=? x) && (x <=? 90))%bool) with false by
               (symmetry; apply Bool.andb_false_iff; left; apply Z.leb_gt; lia); simpl
         | Hlo : ?x > 90 |- context[if ((65 <=? ?x) && (?x <=? 90))%bool then _ else _] =>
             replace (((65 <=? x) && (x <=? 90))%bool) with false by
               (symmetry; apply Bool.andb_false_iff; right; apply Z.leb_gt; lia); simpl
         end;
  simpl in *; try rewrite sublist_nil; simpl in *;
  try match goal with
      | |- ?x + 32 = (if ((65 <=? ?x) && (?x <=? 90))%bool then ?x + 32 else ?x) =>
          destruct (Z.leb_spec0 65 x); [destruct (Z.leb_spec0 x 90); simpl; lia | lia]
      | |- (0 = 0 \/ 0 = 1) /\
           ?x + 32 = (if ((65 <=? ?x) && (?x <=? 90))%bool then ?x + 32 else ?x) /\ _ =>
          split; [left; reflexivity| split; [destruct (Z.leb_spec0 65 x); [destruct (Z.leb_spec0 x 90); simpl; lia | lia] | split; [intros HH; discriminate HH | intros _ k RANGE; lia]]]
      end;
  try match goal with
      | |- lower_seen_state 0 _ _ _ 0 =>
          unfold lower_seen_state; repeat split; intros; try lia; try discriminate; try (left; reflexivity)
      end;
  try match goal with
      | Hlo : ?x >= 65, Hhi : ?x <= 90 |- ?x + 32 = lower ?x => rewrite lower_upper_z by lia; lia
      | Hlo : ?x < 65 |- ?x = lower ?x => rewrite lower_lt_z by lia; lia
      | Hhi : ?x > 90 |- ?x = lower ?x => rewrite lower_gt_z by lia; lia
      end;
  try lia; try tauto; try congruence; try assumption;
  try (unfold lower_seen_state; repeat split; intros; try lia; try discriminate; try (left; reflexivity);
       repeat match goal with
              | |- context[if ((65 <=? ?x) && (?x <=? 90))%bool then _ else _] =>
                  destruct (Z.leb_spec0 65 x); destruct (Z.leb_spec0 x 90); simpl in *; try lia
              | H : context[if ((65 <=? ?x) && (?x <=? 90))%bool then _ else _] |- _ =>
                  destruct (Z.leb_spec0 65 x); destruct (Z.leb_spec0 x 90); simpl in *; try lia
              end; try lia; try congruence).

Ltac solve_entail :=
  pre_process;
  repeat match goal with H : _ = _ |- _ => subst end;
  split_pure_spatial;
  [ match goal with
    | |- context[CharArray.full ?p ?n ?xs] => cancel (CharArray.full p n xs)
    end
  | split_pures; solve_pure_basic ].

Lemma proof_of_p016_count_distinct_characters_entail_wit_1 : p016_count_distinct_characters_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
    cancel ((( &( "n" ) )) # Int |-> len).
  - split_pures; solve_pure_basic.
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_2_1 : p016_count_distinct_characters_entail_wit_2_1.
Proof. solve_entail. Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_2_2 : p016_count_distinct_characters_entail_wit_2_2.
Proof. solve_entail. Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_2_3 : p016_count_distinct_characters_entail_wit_2_3.
Proof. solve_entail. Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_3_1 : p016_count_distinct_characters_entail_wit_3_1.
Proof.
  solve_entail;
  try assumption; try (rewrite lower_upper_z by lia; lia);
  try (exists j; split; [lia| rewrite lower_upper_z by lia; lia]).
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_3_2 : p016_count_distinct_characters_entail_wit_3_2.
Proof.
  solve_entail;
  try assumption; try (rewrite lower_upper_z by lia; lia);
  try (exists j; split; [lia| rewrite lower_lt_z by lia; lia]).
Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_3_3 : p016_count_distinct_characters_entail_wit_3_3.
Proof.
  solve_entail;
  try assumption; try (rewrite lower_upper_z by lia; lia);
  try (exists j; split; [lia| rewrite lower_gt_z by lia; lia]).
Qed.

Ltac solve_nonmatch_step :=
  pre_process;
  repeat match goal with H : ?x = ?y |- _ => subst x || subst y end;
  split_pure_spatial;
  [ match goal with
    | |- context[CharArray.full ?p ?n ?xs] => cancel (CharArray.full p n xs)
    end
  | dump_pre_spatial;
    repeat match goal with
           | Hlo : 0 <= ?i, Hhi : ?i < Zlength ?l |- context[Znth ?i (app ?l (cons 0 nil)) 0] =>
               rewrite (app_Znth1 0 l (cons 0 nil) i) by lia
           | Hlo : 0 <= ?j, Hij : ?j < ?i, Hi : ?i < Zlength ?l |- context[Znth ?j (app ?l (cons 0 nil)) 0] =>
               rewrite (app_Znth1 0 l (cons 0 nil) j) by lia
           | Hlo : 0 <= ?i, Hhi : ?i < Zlength ?l, H : context[Znth ?i (app ?l (cons 0 nil)) 0] |- _ =>
               rewrite (app_Znth1 0 l (cons 0 nil) i) in H by lia
           | Hlo : 0 <= ?j, Hij : ?j < ?i, Hi : ?i < Zlength ?l, H : context[Znth ?j (app ?l (cons 0 nil)) 0] |- _ =>
               rewrite (app_Znth1 0 l (cons 0 nil) j) in H by lia
           end;
    unfold problem_16_pre, count_distinct_lower_upto, distinct_lower_prefix,
           lower_seen_state, lower, is_upper_zb in *;
    repeat match goal with
           | H : (?A /\ ?B /\ ?C /\ ?D) |- _ => destruct H as [? [? [? ?]]]
           end;
    repeat split; try lia; try assumption;
    try (intros HS; match goal with H : _ -> exists _, _ |- _ => specialize (H HS) end;
         match goal with H : exists _, _ |- _ => destruct H as [? [? ?]] end;
         eexists; split; [lia|eassumption]);
    try (intros HS k Hk;
         match goal with Hle : ?jj <= ?ii, Hki : k < ?jj + 1 |- _ => assert (k < jj \/ k = jj) by lia end;
         match goal with Hcase : _ \/ _ |- _ => destruct Hcase as [Hlt|Heq] end;
         [ match goal with H : _ -> forall _, _ |- _ => eapply H; [exact HS|lia] end
         | subst k;
           repeat match goal with
                  | |- context[if ((65 <=? ?x) && (?x <=? 90))%bool then _ else _] =>
                      destruct (Z.leb_spec0 65 x); destruct (Z.leb_spec0 x 90); simpl in *; try lia
                  | H : context[if ((65 <=? ?x) && (?x <=? 90))%bool then _ else _] |- _ =>
                      destruct (Z.leb_spec0 65 x); destruct (Z.leb_spec0 x 90); simpl in *; try lia
                  end; try (exfalso; lia); congruence ]) ].

Ltac finish_step_pure :=
  repeat match goal with H : _ /\ _ |- _ => destruct H end;
  try match goal with
      | Hs : ?seen = 1, Hex : ?seen = 1 -> exists k : Z, _ |- exists k : Z, _ =>
          specialize (Hex Hs); destruct Hex as [kk [? ?]]; exists kk; split; [lia|assumption]
      end;
  try match goal with
      | Hs : ?seen = 0, Hall : ?seen = 0 -> forall k : Z, _ |- forall k : Z, _ =>
          let kk := fresh "kk" in let Hk := fresh "Hk" in
          intros kk Hk;
          match goal with Hle : ?j <= ?i, Hki : kk < ?j + 1 |- _ => destruct (Z.eq_dec kk j) as [Heqkk|Hneqkk] end;
          [ subst kk;
            repeat match goal with
            | |- context[if ((65 <=? ?x) && (?x <=? 90))%bool then _ else _] => destruct (Z.leb_spec0 65 x); destruct (Z.leb_spec0 x 90); simpl in *; try lia
            | H : context[if ((65 <=? ?x) && (?x <=? 90))%bool then _ else _] |- _ => destruct (Z.leb_spec0 65 x); destruct (Z.leb_spec0 x 90); simpl in *; try lia
            end; try (exfalso; lia); congruence
          | eapply Hall; [exact Hs|lia] ]
      end;
  try lia; try congruence; try assumption.

Ltac solve_nonmatch_direct :=
  pre_process;
  repeat match goal with H : ?x = ?y |- _ => subst x || subst y end;
  split_pure_spatial;
  [ match goal with |- context[CharArray.full ?p ?n ?xs] => cancel (CharArray.full p n xs) end
  | split_pures; solve_pure_basic;
    try match goal with
        | Hst : lower_seen_state ?j ?i ?l ?c ?seen,
          Heq : lower (Znth ?j ?l 0) = ?c
          |- lower_seen_state (?j + 1) ?i ?l ?c 1 =>
            apply lower_seen_state_extend_match with (seen := seen); try lia; assumption
        | Hst : lower_seen_state ?j ?i ?l ?c ?seen,
          Heq : ?c = lower (Znth ?j ?l 0)
          |- lower_seen_state (?j + 1) ?i ?l ?c 1 =>
            apply lower_seen_state_extend_match with (seen := seen); try lia; [assumption|congruence]
        end;
    try match goal with
        | Hst : lower_seen_state ?j ?i ?l ?c ?seen,
          Hne : lower (Znth ?j ?l 0) <> ?c
          |- lower_seen_state (?j + 1) ?i ?l ?c ?seen =>
            apply lower_seen_state_extend_nomatch; assumption
        | Hst : lower_seen_state ?j ?i ?l ?c ?seen,
          Hne : ?c <> lower (Znth ?j ?l 0)
          |- lower_seen_state (?j + 1) ?i ?l ?c ?seen =>
            apply lower_seen_state_extend_nomatch; [assumption|congruence]
        end ].

Lemma proof_of_p016_count_distinct_characters_entail_wit_3_4 : p016_count_distinct_characters_entail_wit_3_4.
Proof. solve_nonmatch_direct. Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_3_5 : p016_count_distinct_characters_entail_wit_3_5.
Proof. solve_nonmatch_direct. Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_3_6 : p016_count_distinct_characters_entail_wit_3_6.
Proof. solve_nonmatch_direct. Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_4 : p016_count_distinct_characters_entail_wit_4.
Proof. solve_entail. Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_5_1 : p016_count_distinct_characters_entail_wit_5_1.
Proof. solve_entail. Qed.

Lemma proof_of_p016_count_distinct_characters_entail_wit_5_2 : p016_count_distinct_characters_entail_wit_5_2.
Proof. solve_entail. Qed.

Lemma proof_of_p016_count_distinct_characters_return_wit_1 : p016_count_distinct_characters_return_wit_1.
Proof. solve_entail. Qed.
