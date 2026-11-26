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
From SimpleC.EE.CAV.verify_20260626_1550424945_p163_generate_integers Require Import p163_generate_integers_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p163_generate_integers.
Local Open Scope sac.

(* Helper lemmas *)

Lemma filter_all_false : forall {A: Type} (f: A -> bool) (l: list A),
  (forall x, In x l -> f x = false) -> filter f l = nil.
Proof.
  intros A f l. induction l as [| x xs IH]; simpl; intros H.
  - reflexivity.
  - rewrite (H x (or_introl eq_refl)). simpl. apply IH. intros y Hy. apply H. right. exact Hy.
Qed.

Lemma Zlength_filter_le : forall {A: Type} (f: A -> bool) (l: list A),
  Zlength (filter f l) <= Zlength l.
Proof.
  intros A f l. induction l as [| x xs IH].
  - simpl. lia.
  - simpl. destruct (f x); simpl; rewrite ?Zlength_cons; lia.
Qed.

Lemma Zlength_filter_excl : forall {A: Type} (f: A -> bool) (l: list A) (x: A),
  In x l -> f x = false -> Zlength (filter f l) < Zlength l.
Proof.
  intros A f l. induction l as [| a xs IH]; intros x Hin Hfx.
  - simpl in Hin. destruct Hin.
  - simpl in Hin. destruct Hin as [Ha | Hs].
    + subst a. simpl. rewrite Hfx. simpl.
      pose proof (Zlength_filter_le f xs). rewrite Zlength_cons. lia.
    + assert (Hlen : Zlength (filter f (a :: xs)) <= Zlength (filter f xs) + 1).
      { simpl. destruct (f a); simpl; rewrite ?Zlength_cons; lia. }
      assert (Hih : Zlength (filter f xs) < Zlength xs) by (apply (IH x Hs Hfx)).
      rewrite Zlength_cons. lia.
Qed.

Lemma even_in_2_4_6_8 : forall i, 0 < i -> i < 10 -> i mod 2 = 0 ->
  i = 2 \/ i = 4 \/ i = 6 \/ i = 8.
Proof.
  intros i Hi1 Hi2 Hi3.
  assert (Hdiv : i = 2 * (i / 2)) by (apply Z.div_exact; [lia | exact Hi3]).
  assert (Hq1 : 0 < i / 2) by nia.
  assert (Hq2 : i / 2 <= 4) by nia.
  destruct (Z.eq_dec (i / 2) 1) as [H1 | H1]; [left; rewrite Hdiv; rewrite H1; lia |].
  destruct (Z.eq_dec (i / 2) 2) as [H2 | H2]; [right; left; rewrite Hdiv; rewrite H2; lia |].
  destruct (Z.eq_dec (i / 2) 3) as [H3 | H3]; [right; right; left; rewrite Hdiv; rewrite H3; lia |].
  destruct (Z.eq_dec (i / 2) 4) as [H4 | H4]; [right; right; right; rewrite Hdiv; rewrite H4; lia |].
  exfalso. nia.
Qed.

Lemma generate_prefix_list_self : forall a, generate_prefix_list a a = nil.
Proof.
  intros a. unfold generate_prefix_list, digit_candidates.
  apply filter_all_false. intros d Hd. unfold andb.
  destruct (Z.leb a d) eqn:E1; destruct (Z.ltb d a) eqn:E2; try reflexivity.
  apply Z.leb_le in E1. apply Z.ltb_lt in E2. lia.
Qed.

Lemma generate_prefix_list_step : forall a i,
  0 < i -> i < 10 -> i mod 2 = 0 -> a <= i ->
  generate_prefix_list a (i + 1) = generate_prefix_list a i ++ (cons i nil).
Proof.
  intros a i Hi1 Hi2 Hi3 Hai.
  assert (Hi : i = 2 \/ i = 4 \/ i = 6 \/ i = 8) by (apply even_in_2_4_6_8; assumption).
  destruct Hi as [Hi | [Hi | [Hi | Hi]]]; subst; unfold generate_prefix_list, digit_candidates.
  - (* i = 2 *)
    assert (H22 : (Z.ltb 2 2) = false) by reflexivity.
    assert (H23 : (Z.ltb 2 3) = true) by reflexivity.
    assert (H42 : (Z.ltb 4 2) = false) by reflexivity.
    assert (H43 : (Z.ltb 4 3) = false) by reflexivity.
    assert (H62 : (Z.ltb 6 2) = false) by reflexivity.
    assert (H63 : (Z.ltb 6 3) = false) by reflexivity.
    assert (H82 : (Z.ltb 8 2) = false) by reflexivity.
    assert (H83 : (Z.ltb 8 3) = false) by reflexivity.
    destruct (Z.leb a 2) eqn:E1; destruct (Z.leb a 4) eqn:E2;
    destruct (Z.leb a 6) eqn:E3; destruct (Z.leb a 8) eqn:E4;
    simpl; rewrite ?E1, ?E2, ?E3, ?E4;
    rewrite ?H22, ?H23, ?H42, ?H43, ?H62, ?H63, ?H82, ?H83;
    repeat rewrite andb_false_r; repeat rewrite andb_true_r;
    simpl; try (exfalso; apply Z.leb_gt in E1; lia); reflexivity.
  - (* i = 4 *)
    assert (H24 : (Z.ltb 2 4) = true) by reflexivity.
    assert (H25 : (Z.ltb 2 5) = true) by reflexivity.
    assert (H44 : (Z.ltb 4 4) = false) by reflexivity.
    assert (H45 : (Z.ltb 4 5) = true) by reflexivity.
    assert (H64 : (Z.ltb 6 4) = false) by reflexivity.
    assert (H65 : (Z.ltb 6 5) = false) by reflexivity.
    assert (H84 : (Z.ltb 8 4) = false) by reflexivity.
    assert (H85 : (Z.ltb 8 5) = false) by reflexivity.
    destruct (Z.leb a 2) eqn:E1; destruct (Z.leb a 4) eqn:E2;
    destruct (Z.leb a 6) eqn:E3; destruct (Z.leb a 8) eqn:E4;
    simpl; rewrite ?E1, ?E2, ?E3, ?E4;
    rewrite ?H24, ?H25, ?H44, ?H45, ?H64, ?H65, ?H84, ?H85;
    repeat rewrite andb_false_r; repeat rewrite andb_true_r;
    simpl; try (exfalso; (apply Z.leb_gt in E2; lia)
         || (apply Z.leb_gt in E3; apply Z.leb_le in E2; lia)
         || (apply Z.leb_gt in E4; apply Z.leb_le in E2; lia)
         || (apply Z.leb_gt in E1; lia)); reflexivity.
  - (* i = 6 *)
    assert (H26 : (Z.ltb 2 6) = true) by reflexivity.
    assert (H27 : (Z.ltb 2 7) = true) by reflexivity.
    assert (H46 : (Z.ltb 4 6) = true) by reflexivity.
    assert (H47 : (Z.ltb 4 7) = true) by reflexivity.
    assert (H66 : (Z.ltb 6 6) = false) by reflexivity.
    assert (H67 : (Z.ltb 6 7) = true) by reflexivity.
    assert (H86 : (Z.ltb 8 6) = false) by reflexivity.
    assert (H87 : (Z.ltb 8 7) = false) by reflexivity.
    destruct (Z.leb a 2) eqn:E1; destruct (Z.leb a 4) eqn:E2;
    destruct (Z.leb a 6) eqn:E3; destruct (Z.leb a 8) eqn:E4;
    simpl; rewrite ?E1, ?E2, ?E3, ?E4;
    rewrite ?H26, ?H27, ?H46, ?H47, ?H66, ?H67, ?H86, ?H87;
    repeat rewrite andb_false_r; repeat rewrite andb_true_r;
    simpl; try (exfalso; (apply Z.leb_gt in E3; lia)
         || (apply Z.leb_gt in E4; apply Z.leb_le in E3; lia)
         || (apply Z.leb_gt in E2; lia)
         || (apply Z.leb_gt in E1; lia)); reflexivity.
  - (* i = 8 *)
    assert (H28 : (Z.ltb 2 8) = true) by reflexivity.
    assert (H29 : (Z.ltb 2 9) = true) by reflexivity.
    assert (H48 : (Z.ltb 4 8) = true) by reflexivity.
    assert (H49 : (Z.ltb 4 9) = true) by reflexivity.
    assert (H68 : (Z.ltb 6 8) = true) by reflexivity.
    assert (H69 : (Z.ltb 6 9) = true) by reflexivity.
    assert (H88 : (Z.ltb 8 8) = false) by reflexivity.
    assert (H89 : (Z.ltb 8 9) = true) by reflexivity.
    destruct (Z.leb a 2) eqn:E1; destruct (Z.leb a 4) eqn:E2;
    destruct (Z.leb a 6) eqn:E3; destruct (Z.leb a 8) eqn:E4;
    simpl; rewrite ?E1, ?E2, ?E3, ?E4;
    rewrite ?H28, ?H29, ?H48, ?H49, ?H68, ?H69, ?H88, ?H89;
    repeat rewrite andb_false_r; repeat rewrite andb_true_r;
    simpl; try (exfalso; (apply Z.leb_gt in E4; lia)
         || (apply Z.leb_gt in E3; lia)
         || (apply Z.leb_gt in E2; lia)
         || (apply Z.leb_gt in E1; lia)); reflexivity.
Qed.

Lemma generate_prefix_list_no_change : forall a i,
  (i >= 10 \/ (i < 10 /\ i mod 2 <> 0)) -> 0 < i ->
  generate_prefix_list a (i + 1) = generate_prefix_list a i.
Proof.
  intros a i [Hge | [Hlt Hodd]] Hi1.
  - (* i >= 10: all elements in (2 :: 4 :: 6 :: 8 :: nil) are < i, so d<?i and d<?(i+1) are both true *)
    unfold generate_prefix_list, digit_candidates.
    assert (H2i  : (Z.ltb 2 i)  = true) by (apply Z.ltb_lt; lia).
    assert (H4i  : (Z.ltb 4 i)  = true) by (apply Z.ltb_lt; lia).
    assert (H6i  : (Z.ltb 6 i)  = true) by (apply Z.ltb_lt; lia).
    assert (H8i  : (Z.ltb 8 i)  = true) by (apply Z.ltb_lt; lia).
    assert (H2i1 : (Z.ltb 2 (i+1)) = true) by (apply Z.ltb_lt; lia).
    assert (H4i1 : (Z.ltb 4 (i+1)) = true) by (apply Z.ltb_lt; lia).
    assert (H6i1 : (Z.ltb 6 (i+1)) = true) by (apply Z.ltb_lt; lia).
    assert (H8i1 : (Z.ltb 8 (i+1)) = true) by (apply Z.ltb_lt; lia).
    destruct (Z.leb a 2) eqn:E1; destruct (Z.leb a 4) eqn:E2;
    destruct (Z.leb a 6) eqn:E3; destruct (Z.leb a 8) eqn:E4;
    simpl; rewrite ?E1, ?E2, ?E3, ?E4;
    rewrite ?H2i, ?H4i, ?H6i, ?H8i, ?H2i1, ?H4i1, ?H6i1, ?H8i1;
    repeat rewrite andb_true_r; repeat rewrite andb_false_r;
    simpl; reflexivity.
  - (* i < 10 and i is odd: i not in (2 :: 4 :: 6 :: 8 :: nil), so d<?i = d<?(i+1) for all d in list *)
    unfold generate_prefix_list, digit_candidates.
    assert (Hneq : forall d, In d (2 :: 4 :: 6 :: 8 :: nil) -> d <> i).
    { intros d Hd. simpl in Hd. destruct Hd as [H | [H | [H | [H | []]]]]; subst;
      intro Hc; subst; exfalso; apply Hodd; reflexivity. }
    assert (Hltb_eq : forall d, In d (2 :: 4 :: 6 :: 8 :: nil) -> (Z.ltb d i) = (Z.ltb d (i+1))).
    { intros d Hd. assert (d < i \/ i <= d) by lia.
      destruct H as [Hdlt | Hdle].
      - assert (E1 : Z.ltb d i = true) by (apply Z.ltb_lt; exact Hdlt).
        assert (E2 : Z.ltb d (i+1) = true) by (apply Z.ltb_lt; lia).
        rewrite E1, E2. reflexivity.
      - assert (E1 : Z.ltb d i = false) by (destruct (Z.ltb d i) eqn:E; [apply Z.ltb_lt in E; lia | reflexivity]).
        assert (Hdichot : d < i+1 \/ i+1 <= d) by lia.
        destruct Hdichot as [Hdlt2 | Hdle2].
        + exfalso. assert (Heq : d = i) by lia. apply (Hneq d Hd Heq).
        + assert (E2 : Z.ltb d (i+1) = false) by (destruct (Z.ltb d (i+1)) eqn:E; [apply Z.ltb_lt in E; lia | reflexivity]).
          rewrite E1, E2. reflexivity. }
    destruct (Z.leb a 2) eqn:E1; destruct (Z.leb a 4) eqn:E2;
    destruct (Z.leb a 6) eqn:E3; destruct (Z.leb a 8) eqn:E4;
    simpl; rewrite ?E1, ?E2, ?E3, ?E4;
    rewrite (Hltb_eq 2 (or_introl eq_refl));
    rewrite (Hltb_eq 4 (or_intror (or_introl eq_refl)));
    rewrite (Hltb_eq 6 (or_intror (or_intror (or_introl eq_refl))));
    rewrite (Hltb_eq 8 (or_intror (or_intror (or_intror (or_introl eq_refl)))));
    simpl; reflexivity.
Qed.

Lemma generate_prefix_list_length_le_3 : forall a i,
  0 < i -> i < 10 -> i mod 2 = 0 ->
  Zlength (generate_prefix_list a i) <= 3.
Proof.
  intros a i Hi1 Hi2 Hi3.
  unfold generate_prefix_list, digit_candidates.
  assert (Hin : In i (2 :: 4 :: 6 :: 8 :: nil)).
  { destruct (even_in_2_4_6_8 i Hi1 Hi2 Hi3) as [H | [H | [H | H]]].
    - left. symmetry. exact H.
    - right. left. symmetry. exact H.
    - right. right. left. symmetry. exact H.
    - right. right. right. left. symmetry. exact H. }
  assert (Hlt : Zlength (filter (fun d => andb (Z.leb a d) (Z.ltb d i)) (2 :: 4 :: 6 :: 8 :: nil)) < Zlength (2 :: 4 :: 6 :: 8 :: nil)).
  { apply Zlength_filter_excl with (x := i).
    + exact Hin.
    + destruct (Z.ltb i i) eqn:E.
      * apply Z.ltb_lt in E. lia.
      * rewrite andb_false_r. reflexivity. }
  assert (Hlen : Zlength (2 :: 4 :: 6 :: 8 :: nil) = 4) by (rewrite !Zlength_cons, Zlength_nil; reflexivity).
  rewrite Hlen in Hlt. lia.
Qed.

(* Main proofs *)

Lemma proof_of_p163_generate_integers_entail_wit_1_1 : p163_generate_integers_entail_wit_1_1.
Proof.
  pre_process.
  split_pure_spatial.
  - repeat (split_pure_spatial || cancel).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. unfold z_min, Z.min. lia.
    + dump_pre_spatial. unfold z_max, Z.max. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p163_generate_integers_entail_wit_1_2 : p163_generate_integers_entail_wit_1_2.
Proof.
  pre_process.
  split_pure_spatial.
  - repeat (split_pure_spatial || cancel).
  - split_pures.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. unfold z_min, Z.min. lia.
    + dump_pre_spatial. unfold z_max, Z.max. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. lia.
    + dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p163_generate_integers_entail_wit_2 : p163_generate_integers_entail_wit_2.
Proof.
  pre_process.
  Exists (generate_prefix_list a a).
  repeat (split_pure_spatial || split_pures).
  - rewrite generate_prefix_list_self.
    rewrite (IntArray.seg_empty retval 0 0).
    sep_apply_l_atomic (undef_uint_array_strategy17_correctness retval 10).
    cancel.
  - dump_pre_spatial. unfold generate_prefix. split.
    + lia.
    + rewrite generate_prefix_list_self. reflexivity.
  - dump_pre_spatial. rewrite generate_prefix_list_self. reflexivity.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. assumption.
  - dump_pre_spatial. assumption.
  - dump_pre_spatial. reflexivity.
Qed.

Lemma proof_of_p163_generate_integers_entail_wit_3_1 : p163_generate_integers_entail_wit_3_1.
Proof.
  pre_process.
  Exists (output_l_2 ++ (cons i nil)).
  repeat (split_pure_spatial || split_pures).
  - cancel. cancel. cancel. cancel.
  - dump_pre_spatial. unfold generate_prefix in *. split.
    + lia.
    + rewrite <- (generate_prefix_list_step a i).
      * assumption.
      * lia.
      * assumption.
      * assumption.
      * assumption.
  - dump_pre_spatial. rewrite Zlength_app. rewrite Zlength_cons. rewrite Zlength_nil.
    rewrite <- H0. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial.
    assert (0 < i) by lia.
    apply generate_prefix_list_length_le_3; assumption.
  - dump_pre_spatial. assumption.
  - dump_pre_spatial. assumption.
  - dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p163_generate_integers_entail_wit_3_2 : p163_generate_integers_entail_wit_3_2.
Proof.
  pre_process.
  Exists output_l_2.
  repeat (split_pure_spatial || split_pures).
  - cancel. cancel. cancel. cancel.
  - dump_pre_spatial. unfold generate_prefix in *. split.
    + lia.
    + apply f_equal. apply generate_prefix_list_no_change.
      + left. assumption.
      + lia.
  - dump_pre_spatial. assumption.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. assumption.
  - dump_pre_spatial. assumption.
  - dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p163_generate_integers_entail_wit_3_3 : p163_generate_integers_entail_wit_3_3.
Proof.
  pre_process.
  Exists output_l_2.
  repeat (split_pure_spatial || split_pures).
  - cancel. cancel. cancel. cancel.
  - dump_pre_spatial. unfold generate_prefix in *. split.
    + lia.
    + apply f_equal. apply generate_prefix_list_no_change.
      + right. split; [assumption | assumption].
      + lia.
  - dump_pre_spatial. assumption.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. assumption.
  - dump_pre_spatial. assumption.
  - dump_pre_spatial. assumption.
Qed.

Lemma proof_of_p163_generate_integers_return_wit_1 : p163_generate_integers_return_wit_1.
Proof.
  pre_process.
  Exists output_l_2. Exists 10. Exists output_size_2. Exists data_ptr.
  repeat (split_pure_spatial || split_pures).
  - cancel. cancel. cancel. cancel.
  - dump_pre_spatial. assumption.
  - dump_pre_spatial. assumption.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. lia.
  - dump_pre_spatial. reflexivity.
  - (* problem_163_spec a0 b0 output_l_2 *)
    dump_pre_spatial.
    unfold problem_163_spec.
    assert (Hi : i = b + 1) by lia.
    rewrite Hi in H0.
    unfold generate_prefix in H0.
    destruct H0 as [_ Hgen].
    unfold z_min in *. unfold z_max in *.
    rewrite <- Hgen.
    unfold generate_list, generate_prefix_list, digit_candidates.
    split.
    + (* forall d, In d (filter ...) <-> ... *)
      intros d. rewrite filter_In. split.
      * intros [Hin Hcond]. unfold andb in Hcond.
        destruct (Z.leb (Z.min a0 b0) d) eqn:E1; destruct (Z.ltb d (Z.max a0 b0 + 1)) eqn:E2; try discriminate.
        apply Z.leb_le in E1. apply Z.ltb_lt in E2.
        split; [split; [assumption | lia] | split; [lia | ]].
        assert (d <> 0) by lia.
        (* d > 0, d < 10, d mod 2 = 0 from d in [2;4;6;8] *)
        simpl in Hin. destruct Hin as [H | [H | [H | H]]]; subst; lia.
      * intros [Hrange [Hlt10 Hmod]].
        assert (Hin : In d (2 :: 4 :: 6 :: 8 :: nil)).
        { simpl. assert (0 < d) by lia. lia. }
        split; [assumption |].
        unfold andb.
        assert (Z.leb (Z.min a0 b0) d = true) by (apply Z.leb_le; assumption).
        assert (Z.ltb d (Z.max a0 b0 + 1) = true) by (apply Z.ltb_lt; lia).
        rewrite H. rewrite H0. reflexivity.
    + (* Sorted Z.le (filter ...) *)
      apply filter_sorted.
      simpl. constructor; [lia | constructor; [lia | constructor; [lia | constructor; [lia | constructor]]]].
    + (* NoDup (filter ...) *)
      apply NoDup_filter.
      simpl. repeat constructor.
Qed.

