Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Arith.PeanoNat.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Lia.
From AUXLib Require Import ListLib.
Require Import SimpleC.StdLib.string_lib.
Require Import p007_filter_by_substring.

Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope list_scope.

Lemma Zlength_nil' {A : Type} : Zlength (@nil A) = 0.
Proof. intros. rewrite Zlength_correct. reflexivity. Qed.

Lemma Znth_S_cons {A : Type} :
  forall (a : A) l i d, 0 <= i -> Znth (i + 1) (a :: l) d = Znth i l d.
Proof.
  intros a l i d Hi. rewrite Znth_cons by lia.
  destruct (Z.eq_dec (i + 1) 0).
  - lia.
  - replace (i + 1 - 1) with i by lia. reflexivity.
Qed.

Lemma Znth_In_Zlength {A : Type} :
  forall (l : list A) (default : A) i,
  0 <= i < Zlength l ->
  In (Znth i l default) l.
Proof.
  intros l default i Hi.
  unfold Znth.
  apply nth_In.
  replace (List.length l) with (Z.to_nat (Zlength l)).
  - apply Z2Nat.inj_lt; lia.
  - rewrite Zlength_correct. rewrite Nat2Z.id. reflexivity.
Qed.

Lemma Forall_Znth_Zlength {A : Type} :
  forall (P : A -> Prop) (l : list A) (default : A) i,
  Forall P l ->
  0 <= i < Zlength l ->
  P (Znth i l default).
Proof.
  intros P l default i HForall Hi.
  apply Forall_forall with (x := Znth i l default) in HForall.
  - exact HForall.
  - apply Znth_In_Zlength. exact Hi.
Qed.

(* ascii_of_z_7 is injective on 0..127 *)
Lemma ascii_of_z_7_inj :
  forall x y,
    0 <= x <= 127 -> 0 <= y <= 127 ->
    ascii_of_z_7 x = ascii_of_z_7 y -> x = y.
Proof.
  intros x y Hx Hy Heq.
  unfold ascii_of_z_7 in Heq.
  apply (f_equal nat_of_ascii) in Heq.
  rewrite !nat_ascii_embedding in Heq by lia.
  rewrite <- (Z2Nat.id x), <- (Z2Nat.id y) by lia.
  f_equal. exact Heq.
Qed.

(* string_of_list_z_7 preserves length *)
Lemma string_of_list_z_7_length :
  forall l, String.length (string_of_list_z_7 l) = Z.to_nat (Zlength l).
Proof.
  induction l as [|c l IH]; simpl; auto.
  rewrite IH. rewrite Zlength_cons. rewrite Z2Nat.inj_succ by (apply Zlength_nonneg). reflexivity.
Qed.

(* Nth character of string_of_list_z_7 corresponds to Znth *)
Lemma string_of_list_z_7_get :
  forall l i,
    0 <= i < Zlength l ->
    String.get (Z.to_nat i) (string_of_list_z_7 l) =
    Some (ascii_of_z_7 (Znth i l 0)).
Proof.
  induction l as [|c l IH]; intros i Hi.
  - rewrite Zlength_correct in Hi; simpl in Hi. lia.
  - simpl. destruct (Z.eq_dec i 0).
    + subst. rewrite Znth0_cons. simpl. auto.
    + destruct (Z.to_nat i) eqn:E.
      * exfalso. assert (i = 0) by (apply Z2Nat.inj; lia). contradiction.
      * simpl. rewrite Znth_cons by lia.
        rewrite Zlength_cons in Hi.
        replace n0 with (Z.to_nat (i - 1)).
        -- apply IH. lia.
        -- assert (Haux : Z.to_nat i = S (Z.to_nat (i - 1))).
           { assert (H : i = Z.succ (i - 1)) by lia.
             assert (H2 : Z.to_nat i = Z.to_nat (Z.succ (i - 1))) by (rewrite H at 1; reflexivity).
             rewrite H2. rewrite Z2Nat.inj_succ by lia. reflexivity. }
           rewrite E in Haux. inversion Haux. reflexivity.
Qed.

Lemma valid_string_cons_inv : forall c l, valid_string (c :: l) -> valid_string l.
Proof.
  intros c l [Hascii Hnul]. split; intros j Hj.
  - assert (Hj' : 0 <= j + 1 < Zlength (c :: l)) by (rewrite Zlength_cons; lia).
    specialize (Hascii (j + 1) Hj'). unfold Znth in Hascii.
    replace (Z.to_nat (j + 1)) with (S (Z.to_nat j)) in Hascii by lia.
    simpl in Hascii. exact Hascii.
  - assert (Hj' : 0 <= j + 1 < Zlength (c :: l)) by (rewrite Zlength_cons; lia).
    specialize (Hnul (j + 1) Hj'). unfold Znth in Hnul.
    replace (Z.to_nat (j + 1)) with (S (Z.to_nat j)) in Hnul by lia.
    simpl in Hnul. exact Hnul.
Qed.

Lemma substring_0_length : forall s m,
  String.length (String.substring 0 m s) = Nat.min m (String.length s).
Proof.
  intros s. induction s as [|c s' IH]; intros m.
  - destruct m; reflexivity.
  - destruct m.
    + reflexivity.
    + simpl. rewrite IH. reflexivity.
Qed.

(* Prefix of string_of_list_z_7 corresponds to substring_at at position 0 *)
Lemma prefix_string_of_list_z_7_iff_substring_at_0 :
  forall str sub,
    valid_string str -> valid_string sub ->
    String.prefix (string_of_list_z_7 sub) (string_of_list_z_7 str) = true <->
    substring_at str sub 0.
Proof.
  intros str sub Hvalstr Hvalsub.
  split; intros H.
  - pose proof H as Hprefix.
    assert (Hlen : string_length sub <= string_length str).
    { apply String.prefix_correct in Hprefix.
      apply f_equal with (f := String.length) in Hprefix.
      rewrite substring_0_length, string_of_list_z_7_length, string_of_list_z_7_length in Hprefix.
      apply Nat.min_l_iff in Hprefix.
      unfold string_length in *.
      pose proof (Zlength_nonneg sub).
      pose proof (Zlength_nonneg str).
      apply Z2Nat.inj_le in Hprefix; [|lia|lia].
      lia. }
    unfold substring_at. split; [|split].
    + pose proof (Zlength_nonneg str). unfold string_length. lia.
    + unfold string_length in *. lia.
    + intros k Hk.
      apply String.prefix_correct in Hprefix.
      apply f_equal with (f := String.get (Z.to_nat k)) in Hprefix.
      rewrite String.substring_correct1 in Hprefix
        by (rewrite string_of_list_z_7_length; unfold string_length in *; destruct Hk as [Hk1 Hk2]; apply Z2Nat.inj_lt; [apply Hk1 | apply Zlength_nonneg | apply Hk2]).
      rewrite Nat.add_0_r in Hprefix.
      rewrite string_of_list_z_7_get in Hprefix by (unfold string_length in *; lia).
      rewrite string_of_list_z_7_get in Hprefix by (unfold string_length in *; lia).
      inversion Hprefix. apply ascii_of_z_7_inj in H1.
      * exact H1.
      * unfold valid_string, all_ascii in Hvalstr. destruct Hvalstr as [Hascii _].
        assert (Hkstr : 0 <= k < Zlength str) by (unfold string_length in *; lia).
        pose proof (Hascii k Hkstr) as Hc.
        destruct Hc as [Hc1 Hc2]. split; [exact Hc1 | exact Hc2].
      * unfold valid_string, all_ascii in Hvalsub. destruct Hvalsub as [Hascii _].
        assert (Hksub : 0 <= k < Zlength sub) by (unfold string_length in *; lia).
        pose proof (Hascii k Hksub) as Hc.
        destruct Hc as [Hc1 Hc2]. split; [exact Hc1 | exact Hc2].
  - revert str Hvalstr H. induction sub as [|c sub' IH]; intros str Hvalstr H.
    + destruct (string_of_list_z_7 str); reflexivity.
    + unfold substring_at in H. destruct H as [Hlen [Hlen2 Hchar]].
      revert Hlen Hlen2 Hchar. destruct str as [|c' str']; intros Hlen Hlen2 Hchar.
      * exfalso. unfold string_length in Hlen, Hlen2. rewrite Zlength_cons in *. rewrite Zlength_correct in *; simpl in *.
        replace (Zlength ([] : list Z)) with 0 in Hlen2 by (rewrite Zlength_correct; simpl; reflexivity).
        pose proof (Zlength_nonneg sub'). lia.
      * assert (Hvalsub' : valid_string sub') by (apply valid_string_cons_inv in Hvalsub; exact Hvalsub).
        assert (Hvalstr' : valid_string str') by (apply valid_string_cons_inv in Hvalstr; exact Hvalstr).
        simpl. destruct (ascii_dec (ascii_of_z_7 c) (ascii_of_z_7 c')) eqn:Heq.
        -- apply IH; auto.
           unfold substring_at. unfold string_length in *. split; [|split].
           ++ pose proof (Zlength_nonneg str'). lia.
           ++ rewrite !Zlength_cons in Hlen2. lia.
           ++ intros k Hk. specialize (Hchar (k + 1)).
              replace (0 + (k + 1)) with (k + 1) in Hchar by lia.
              rewrite Znth_S_cons in Hchar by lia.
              rewrite Znth_S_cons in Hchar by lia.
              apply Hchar. unfold string_length in *. rewrite Zlength_cons in *. lia.
        -- exfalso.
           assert (H0 : 0 <= 0 < string_length (c :: sub'))
             by (unfold string_length; rewrite Zlength_cons; pose proof (Zlength_nonneg sub'); lia).
           specialize (Hchar 0 H0). rewrite Znth0_cons in Hchar. rewrite Znth0_cons in Hchar.
           apply n. rewrite Hchar. reflexivity.
Qed.

(* contains_substring over string_of_list_z_7 corresponds to existence of substring_at *)
Lemma contains_substring_z_equiv :
  forall str sub,
    valid_string str -> valid_string sub ->
    contains_substring (string_of_list_z_7 str) (string_of_list_z_7 sub) = true <->
    exists i, substring_at str sub i.
Proof.
  intros str sub Hvalstr Hvalsub.
  split.
  - (* Forward: contains_substring -> exists substring_at *)
    intros H.
    induction str as [|c str' IH]; destruct sub as [|c_sub sub_rest] eqn:Esub; simpl in H.
    + exists 0. unfold substring_at. split; [|split].
      * unfold string_length; simpl. rewrite Zlength_correct; simpl. lia.
      * unfold string_length; simpl. rewrite Zlength_correct; simpl. lia.
      * intros k Hk. unfold string_length in Hk; simpl in Hk. rewrite Zlength_correct in Hk; simpl in Hk. lia.
    + discriminate.
    + exists 0. unfold substring_at. split; [|split].
      * unfold string_length; simpl. rewrite Zlength_correct; simpl. lia.
      * unfold string_length; simpl. rewrite Zlength_correct; simpl. rewrite Zlength_cons. pose proof (Zlength_nonneg str'); lia.
      * intros k Hk. unfold string_length in Hk; simpl in Hk. rewrite Zlength_correct in Hk; simpl in Hk. lia.
    + destruct (String.prefix (string_of_list_z_7 (c_sub :: sub_rest)) (string_of_list_z_7 (c :: str'))) eqn:Hp.
      * exists 0. apply (proj1 (prefix_string_of_list_z_7_iff_substring_at_0 _ _ Hvalstr Hvalsub)). exact Hp.
      * assert (Hvalstr' : valid_string str') by (apply valid_string_cons_inv in Hvalstr; exact Hvalstr).
        destruct (ascii_dec (ascii_of_z_7 c_sub) (ascii_of_z_7 c)) eqn:Heq.
        -- assert (Hp2 : String.prefix (string_of_list_z_7 sub_rest) (string_of_list_z_7 str') = false).
           { destruct (String.prefix (string_of_list_z_7 sub_rest) (string_of_list_z_7 str')) eqn:Hp2; auto.
             simpl in Hp. rewrite Heq, Hp2 in Hp. discriminate. }
           simpl in H. rewrite Hp2 in H. apply IH in H; auto.
           destruct H as [i Hi].
           exists (i + 1).
           unfold substring_at in *. destruct Hi as [Hi1 [Hi2 Hi3]].
           split; [|split].
           ++ unfold string_length in *; simpl in *. rewrite !Zlength_cons in *. lia.
           ++ unfold string_length in *; simpl in *. rewrite !Zlength_cons in *. lia.
           ++ intros k Hk. replace (i + 1 + k) with (i + k + 1) by lia.
              rewrite Znth_S_cons by lia. apply Hi3.
              unfold string_length in *. rewrite !Zlength_cons in *. lia.
        -- simpl in H. apply IH in H; auto.
           destruct H as [i Hi].
           exists (i + 1).
           unfold substring_at in *. destruct Hi as [Hi1 [Hi2 Hi3]].
           split; [|split].
           ++ unfold string_length in *; simpl in *. rewrite !Zlength_cons in *. lia.
           ++ unfold string_length in *; simpl in *. rewrite !Zlength_cons in *. lia.
           ++ intros k Hk. replace (i + 1 + k) with (i + k + 1) by lia.
              rewrite Znth_S_cons by lia. apply Hi3.
              unfold string_length in *. rewrite !Zlength_cons in *. lia.
  - (* Backward: exists substring_at -> contains_substring *)
    intros [i Hi].
    unfold substring_at in Hi. destruct Hi as [Hi1 [Hi2 Hi3]].
    generalize dependent str.
    induction (Z.to_nat i) as [|m IH] eqn:Ei; intros str Hvalstr Hi.
    + assert (Hi0 : i = 0) by (apply Z2Nat.inj; lia). subst i.
      assert (Hsub0 : substring_at str sub 0).
      { unfold substring_at in Hi. destruct Hi as [Hi1 [Hi2 Hi3]].
        split; [|split].
        - unfold string_length in *. lia.
        - unfold string_length in *. lia.
        - intros k Hk. apply Hi3. unfold string_length in *. lia. }
      destruct (String.prefix (string_of_list_z_7 sub) (string_of_list_z_7 str)) eqn:Hp; auto.
      exfalso.
      apply (proj2 (prefix_string_of_list_z_7_iff_substring_at_0 _ _ Hvalstr Hvalsub)) in Hsub0.
      rewrite Hp in Hsub0. discriminate.
    + assert (HiS : i = Z.of_nat (S m)) by (apply Z2Nat.inj; [lia | apply Z.of_nat_nonneg | rewrite Z2Nat.id by apply Z.of_nat_nonneg; rewrite Ei; reflexivity]).
      rewrite HiS. replace (Z.of_nat (S m)) with (Z.of_nat m + 1) by lia. clear HiS.
      destruct str as [|c str'].
      * simpl in *. lia.
      * simpl. destruct (String.prefix (string_of_list_z_7 sub) (String (ascii_of_z_7 c) (string_of_list_z_7 str'))) eqn:Hp; auto.
        apply IH with (str := str').
        -- unfold valid_string in Hvalstr |- *. destruct Hvalstr as [Ha Hn].
           split; auto. intros j Hj. apply Ha. rewrite Zlength_cons. lia.
        -- unfold substring_at. split; [|split].
           ++ lia.
           ++ rewrite Zlength_cons in Hi2. lia.
           ++ intros k Hk. rewrite Zlength_cons in Hi3.
              specialize (Hi3 k ltac:(lia)). rewrite Znth_cons in Hi3 by lia.
              rewrite Znth_cons by lia. exact Hi3.
Qed.

(* strstr_result with non-zero return implies the row contains the substring *)
Lemma contains_substring_from_strstr_nonzero :
  forall row sub ret p,
    valid_string row -> valid_string sub ->
    strstr_result row sub ret p -> ret <> 0 ->
    contains_substring (string_of_list_z_7 row) (string_of_list_z_7 sub) = true.
Proof.
  intros row sub ret p Hvalrow Hvalsub Hres Hneq.
  unfold strstr_result in Hres.
  destruct Hres as [[i [Hi1 [Hi2 [Hi3 Hi4]]]] | [Hno Hz]].
  - apply contains_substring_z_equiv; auto. exists i. exact Hi1.
  - subst ret. contradiction.
Qed.

(* strstr_result with zero return implies the row does NOT contain the substring *)
Lemma contains_substring_from_strstr_zero :
  forall row sub p,
    valid_string row -> valid_string sub ->
    strstr_result row sub 0 p ->
    contains_substring (string_of_list_z_7 row) (string_of_list_z_7 sub) = false.
Proof.
  intros row sub p Hvalrow Hvalsub Hres.
  unfold strstr_result in Hres.
  destruct Hres as [[i [Hi1 [Hi2 [Hi3 Hi4]]]] | [Hno Hz]].
  - subst. contradiction.
  - destruct (contains_substring (string_of_list_z_7 row) (string_of_list_z_7 sub)) eqn:Heq; auto.
    apply contains_substring_z_equiv in Heq; auto.
    destruct Heq as [i Hi]. apply Hno. lia.
Qed.

(* Filter over a snoc list *)
Lemma filter_substring_rows_7_app_snoc :
  forall l sub x,
    filter_substring_rows_7 (l ++ [x]) sub =
      filter_substring_rows_7 l sub ++
      (if contains_substring (string_of_list_z_7 (row_payload_z_7 x)) (string_of_list_z_7 sub) then [x] else nil).
Proof.
  intros l sub x.
  induction l as [|h t IH]; simpl.
  - destruct (contains_substring (string_of_list_z_7 (row_payload_z_7 x)) (string_of_list_z_7 sub)); reflexivity.
  - rewrite IH.
    destruct (contains_substring (string_of_list_z_7 (row_payload_z_7 h)) (string_of_list_z_7 sub));
    destruct (contains_substring (string_of_list_z_7 (row_payload_z_7 x)) (string_of_list_z_7 sub));
    simpl; reflexivity.
Qed.

(* Step update when the current row matches *)
Lemma filter_substring_prefix_7_step_match :
  forall rows sub i,
    0 <= i < Zlength rows ->
    contains_substring (string_of_list_z_7 (row_payload_z_7 (Znth i rows nil))) (string_of_list_z_7 sub) = true ->
    filter_substring_prefix_7 rows sub (i + 1) =
      filter_substring_prefix_7 rows sub i ++ [Znth i rows nil].
Proof.
  intros rows sub i Hi Hmatch.
  unfold filter_substring_prefix_7.
  assert (Hfirstn : firstn (Z.to_nat (i + 1)) rows = firstn (Z.to_nat i) rows ++ [Znth i rows nil]).
  {
    rewrite Z.to_nat_add.
    assert (Z.to_nat 1 = 1%nat) by reflexivity.
    rewrite H.
    assert (Hi_nat : Z.to_nat i < Zlength rows).
    { rewrite Zlength_correct in *. lia. }
    pose proof (firstn_snoc (Z.to_nat i) rows (Znth i rows nil) Hi_nat) as Hsnoc.
    rewrite Nat.add_1_r in Hsnoc.
    exact Hsnoc.
  }
  rewrite Hfirstn.
  rewrite filter_substring_rows_7_app_snoc.
  rewrite Hmatch.
  reflexivity.
Qed.

(* Step update when the current row does NOT match *)
Lemma filter_substring_prefix_7_step_no_match :
  forall rows sub i,
    0 <= i < Zlength rows ->
    contains_substring (string_of_list_z_7 (row_payload_z_7 (Znth i rows nil))) (string_of_list_z_7 sub) = false ->
    filter_substring_prefix_7 rows sub (i + 1) =
      filter_substring_prefix_7 rows sub i.
Proof.
  intros rows sub i Hi Hnomatch.
  unfold filter_substring_prefix_7.
  assert (Hfirstn : firstn (Z.to_nat (i + 1)) rows = firstn (Z.to_nat i) rows ++ [Znth i rows nil]).
  {
    rewrite Z.to_nat_add.
    assert (Z.to_nat 1 = 1%nat) by reflexivity.
    rewrite H.
    assert (Hi_nat : Z.to_nat i < Zlength rows).
    { rewrite Zlength_correct in *. lia. }
    pose proof (firstn_snoc (Z.to_nat i) rows (Znth i rows nil) Hi_nat) as Hsnoc.
    rewrite Nat.add_1_r in Hsnoc.
    exact Hsnoc.
  }
  rewrite Hfirstn.
  rewrite filter_substring_rows_7_app_snoc.
  rewrite Hnomatch.
  reflexivity.
Qed.

(* Functional correctness: the filtered rows satisfy the high-level spec *)
Lemma filter_substring_spec_correct :
  forall rows sub,
    problem_7_spec_z rows sub (filter_substring_rows_7 rows sub).
Proof.
  intros rows sub.
  unfold problem_7_spec_z, problem_7_spec.
  assert (Hmain :
    forall rows,
      rows_to_strings_z_7 (filter_substring_rows_7 rows sub) =
      filter_by_substring_impl (rows_to_strings_z_7 rows) (string_of_list_z_7 sub)).
  { induction rows as [|r rs IH]; simpl.
    - reflexivity.
    - rewrite IH. destruct (contains_substring (row_string_z_7 r) (string_of_list_z_7 sub)) eqn:Hp; simpl.
      + rewrite Hp. reflexivity.
      + rewrite Hp. reflexivity. }
  apply Hmain.
Qed.
