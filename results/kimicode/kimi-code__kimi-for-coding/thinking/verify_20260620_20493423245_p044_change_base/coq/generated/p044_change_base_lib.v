Require Import Coq.ZArith.ZArith.
Require Import Coq.Lists.List.
Require Import Coq.micromega.Lia.
From AUXLib Require Import ListLib.
Require Import p044_change_base.
Import ListNotations.
Local Open Scope Z_scope.

Lemma base_digits_equation_case :
  forall n base : Z,
    2 <= base ->
    0 < n ->
    base_digits n base =
    if n <? base then [48 + n]
    else base_digits (n / base) base ++ [48 + (n mod base)].
Proof.
  intros n base Hbase Hn.
  rewrite base_digits_equation.
  destruct (base <=? 1) eqn:Hcase1.
  - apply Z.leb_le in Hcase1. lia.
  - destruct (n <=? 0) eqn:Hcase2.
    + apply Z.leb_le in Hcase2. lia.
    + reflexivity.
Qed.

Lemma base_digits_pos_equation_case :
  forall n base : Z,
    2 <= base ->
    0 < n ->
    base_digits_pos n base =
    if n <? base then [48 + n]
    else base_digits_pos (n / base) base ++ [48 + (n mod base)].
Proof.
  intros n base Hbase Hn.
  unfold base_digits_pos at 1.
  destruct (n <=? 0) eqn:Hcase.
  - apply Z.leb_le in Hcase. lia.
  - rewrite base_digits_equation_case by auto.
    destruct (n <? base) eqn:Hlt.
    + reflexivity.
    + unfold base_digits_pos.
      destruct (n / base <=? 0) eqn:Hcase2.
      * apply Z.leb_le in Hcase2.
        apply Z.ltb_ge in Hlt.
        assert (Hdiv : 0 < n / base) by (apply Z.div_str_pos; lia).
        lia.
      * reflexivity.
Qed.

Lemma base_digits_pos_length_nonneg :
  forall n base : Z,
    2 <= base ->
    0 <= n ->
    0 <= Zlength (base_digits_pos n base).
Proof.
  intros. apply Zlength_nonneg.
Qed.

Lemma base_digits_pos_length_pos :
  forall n base : Z,
    2 <= base ->
    0 < n ->
    1 <= Zlength (base_digits_pos n base).
Proof.
  intros n base Hbase Hn.
  rewrite base_digits_pos_equation_case by auto.
  destruct (n <? base) eqn:Hlt.
  - rewrite Zlength_cons, Zlength_nil. lia.
  - rewrite Zlength_app. rewrite Zlength_cons. rewrite Zlength_nil.
    pose proof (Zlength_nonneg (base_digits_pos (n / base) base)).
    lia.
Qed.

Lemma base_digits_pos_length_bound :
  forall n : Z,
    0 <= n ->
    forall base : Z,
      2 <= base ->
      Zlength (base_digits_pos n base) <= n + 1.
Proof.
  intros n Hn base Hbase.
  revert n Hn base Hbase.
  apply (Zlt_0_ind (fun n => forall base, 2 <= base -> Zlength (base_digits_pos n base) <= n + 1)).
  - intros x IH Hx_nonneg b Hbase_b.
    destruct (Z.eq_dec x 0) as [Hx0 | Hx0].
    + subst x. unfold base_digits_pos. destruct (0 <=? 0) eqn:Hcase0.
      * rewrite Zlength_nil. lia.
      * lia.
    + assert (Hxpos' : 0 < x) by lia.
      rewrite base_digits_pos_equation_case by auto.
      destruct (x <? b) eqn:Hlt.
      * rewrite Zlength_cons, Zlength_nil. lia.
      * rewrite Zlength_app. rewrite Zlength_cons. rewrite Zlength_nil.
        apply Z.ltb_ge in Hlt.
        assert (Hxdiv : 0 <= x / b < x).
        {
          split.
          - apply Z.div_pos; lia.
          - apply Z.div_lt; lia.
        }
        assert (Hle : Zlength (base_digits_pos (x / b) b) <= x / b + 1).
        {
          apply (IH (x / b) Hxdiv b Hbase_b).
        }
        assert (Hdiv_le : x / b + 1 <= x).
        {
          assert (Hdiv_lt : x / b < x) by (apply Z.div_lt; lia).
          lia.
        }
        lia.
Qed.

Lemma base_digits_pos_succ :
  forall n base : Z,
    2 <= base ->
    0 < n ->
    base_digits_pos n base = base_digits_pos (n / base) base ++ [48 + (n mod base)].
Proof.
  intros n base Hbase Hn.
  rewrite base_digits_pos_equation_case by auto.
  destruct (n <? base) eqn:Hlt.
  - apply Z.ltb_lt in Hlt.
    assert (Hdiv : n / base = 0) by (apply Z.div_small; lia).
    assert (Hmod : n mod base = n) by (apply Z.mod_small; lia).
    rewrite Hdiv, Hmod.
    assert (Hnil : base_digits_pos 0 base = []) by (unfold base_digits_pos; reflexivity).
    rewrite Hnil. simpl. reflexivity.
  - reflexivity.
Qed.

Lemma base_fill_state_step :
  forall orig base x digits : Z,
    forall suffix : list Z,
    2 <= base ->
    0 < x ->
    base_fill_state orig base x digits suffix ->
    base_fill_state orig base (x / base) (digits - 1) (48 + (x mod base) :: suffix).
Proof.
  intros orig base x digits suffix Hbase Hxpos Hstate.
  unfold base_fill_state in *.
  destruct Hstate as [Hx1 [Hdigits1 [Hlen Heq]]].
  split. { apply Z.div_pos; lia. }
  split.
  { rewrite Hlen. assert (Hpos : 1 <= Zlength (base_digits_pos x base)) by (apply base_digits_pos_length_pos; auto). lia. }
  split.
  { rewrite Hlen. rewrite base_digits_pos_succ by lia.
    rewrite Zlength_app. rewrite Zlength_cons. rewrite Zlength_nil.
    lia. }
  rewrite Heq.
  rewrite base_digits_pos_succ by lia.
  replace (48 + x mod base :: suffix) with ([48 + x mod base] ++ suffix) by reflexivity.
  rewrite <- app_assoc.
  reflexivity.
Qed.

Lemma base_count_state_init :
  forall x base : Z,
    2 <= base ->
    0 < x ->
    base_count_state x base x 0.
Proof.
  intros x base Hbase Hxpos.
  unfold base_count_state, base_digits_pos.
  destruct (x <=? 0) eqn:Hcase.
  - apply Z.leb_le in Hcase. lia.
  - simpl. lia.
Qed.

Lemma base_count_state_step :
  forall x base t digits : Z,
    2 <= base ->
    0 < t ->
    base_count_state x base t digits ->
    base_count_state x base (t / base) (digits + 1).
Proof.
  intros x base t digits Hbase Htpos Hstate.
  unfold base_count_state in *.
  destruct Hstate as [Ht1 [Hdigits1 Heq]].
  split. { apply Z.div_pos; lia. }
  split. { lia. }
  assert (Hlen : Zlength (base_digits_pos t base) = Zlength (base_digits_pos (t / base) base) + 1).
  { rewrite base_digits_pos_succ by lia. rewrite Zlength_app. rewrite Zlength_cons. rewrite Zlength_nil. lia. }
  lia.
Qed.

Lemma base_fill_state_init :
  forall x base total : Z,
    2 <= base ->
    0 < x ->
    total = Zlength (base_digits_pos x base) ->
    base_fill_state x base x total [].
Proof.
  intros x base total Hbase Hxpos Htotal.
  unfold base_fill_state.
  split. { lia. }
  split. { rewrite Htotal. apply base_digits_pos_length_nonneg; auto. lia. }
  split. { exact Htotal. }
  rewrite app_nil_r.
  unfold base_digits_pos. destruct (x <=? 0) eqn:Hcase.
  - apply Z.leb_le in Hcase. lia.
  - reflexivity.
Qed.

Lemma digit_char_range :
  forall x base : Z,
    2 <= base < 10 ->
    0 <= x < base ->
    48 <= 48 + x < 48 + base.
Proof.
  intros. lia.
Qed.

Lemma base_digits_pos_char_range :
  forall x : Z,
    0 <= x ->
    forall base k : Z,
      2 <= base < 10 ->
      0 <= k < Zlength (base_digits_pos x base) ->
      48 <= Znth k (base_digits_pos x base) 0 < 48 + base.
Proof.
  intros x Hx base k Hbase Hk.
  revert x Hx base k Hbase Hk.
  apply (Zlt_0_ind (fun x => forall base k : Z,
    2 <= base < 10 ->
    0 <= k < Zlength (base_digits_pos x base) ->
    48 <= Znth k (base_digits_pos x base) 0 < 48 + base)).
  - intros n IH Hn_nonneg b k0 Hbase_b Hk0.
    destruct (Z.eq_dec n 0) as [Hn0 | Hn0].
    + subst n. unfold base_digits_pos in Hk0. rewrite Zlength_nil in Hk0. lia.
    + rewrite base_digits_pos_equation_case by lia.
      destruct (n <? b) eqn:Hlt.
      * apply Z.ltb_lt in Hlt.
        assert (Hlen : Zlength (base_digits_pos n b) = 1).
        { rewrite base_digits_pos_equation_case by lia.
          rewrite (proj2 (Z.ltb_lt n b) Hlt).
          simpl. rewrite Zlength_cons, Zlength_nil. lia. }
        rewrite Hlen in Hk0.
        assert (Hk0_eq : k0 = 0) by lia.
        subst k0. change (Znth 0 [48 + n] 0) with (48 + n). lia.
      * apply Z.ltb_ge in Hlt.
        assert (Hlen : Zlength (base_digits_pos n b) = Zlength (base_digits_pos (n / b) b) + 1).
        { rewrite base_digits_pos_equation_case by lia.
          rewrite (proj2 (Z.ltb_ge n b) Hlt).
          simpl. rewrite Zlength_app, Zlength_cons, Zlength_nil. lia. }
        rewrite Hlen in Hk0.
        destruct (Z_lt_ge_dec k0 (Zlength (base_digits_pos (n / b) b))) as [Hkl | Hkr].
        -- rewrite app_Znth1 by lia.
           assert (Hrange : 48 <= Znth k0 (base_digits_pos (n / b) b) 0 < 48 + b).
           { apply IH.
             - split; [apply Z.div_pos; lia | apply Z.div_lt; lia].
             - lia.
             - lia. }
           exact Hrange.
        -- assert (Hk' : k0 = Zlength (base_digits_pos (n / b) b)) by lia.
           rewrite Hk'. rewrite app_Znth2 by lia. rewrite Z.sub_diag.
           change (Znth 0 [48 + (n mod b)] 0) with (48 + (n mod b)).
           assert (Hmod : 0 <= n mod b < b) by (apply Z.mod_pos_bound; lia).
           apply digit_char_range; lia.
Qed.

Lemma base_digits_pos_nonzero :
  forall x base k : Z,
    2 <= base < 10 ->
    0 < x ->
    0 <= k < Zlength (base_digits_pos x base) ->
    Znth k (base_digits_pos x base) 0 <> 0.
Proof.
  intros x base k Hbase Hxpos Hk.
  assert (Hx_nonneg : 0 <= x) by lia.
  pose proof (base_digits_pos_char_range x Hx_nonneg base k Hbase Hk) as Hrange.
  lia.
Qed.

Lemma digits_value_app :
  forall (base : Z) (c : Z) (l : list Z),
    2 <= base ->
    digits_value base (l ++ [c]) = digits_value base l * base + digit_value c.
Proof.
  intros base c l Hbase.
  induction l as [| c' l' IH].
  - simpl. ring.
  - simpl. rewrite IH. rewrite Zlength_app. rewrite Zlength_cons. rewrite Zlength_nil.
    assert (Hl' : 0 <= Zlength l') by apply Zlength_nonneg.
    rewrite Z.pow_add_r by lia. nia.
Qed.

Lemma digits_value_base_digits_pos :
  forall x : Z,
    0 <= x ->
    forall base : Z,
      2 <= base ->
      digits_value base (base_digits_pos x base) = x.
Proof.
  intros x Hx base Hbase.
  revert x Hx base Hbase.
  apply (Zlt_0_ind (fun x => forall base, 2 <= base -> digits_value base (base_digits_pos x base) = x)).
  - intros n IH Hn_nonneg b Hbase_b.
    destruct (Z.eq_dec n 0) as [Hn0 | Hn0].
    + subst n. unfold base_digits_pos. simpl. reflexivity.
    + assert (Hnpos' : 0 < n) by lia.
      rewrite base_digits_pos_succ by lia.
      rewrite digits_value_app by lia.
      assert (Heq : digits_value b (base_digits_pos (n / b) b) = n / b).
      { apply IH.
        - split; [apply Z.div_pos; lia | apply Z.div_lt; lia].
        - lia. }
      rewrite Heq.
      replace (digit_value (48 + (n mod b))) with (n mod b) by (unfold digit_value; lia).
      rewrite Z.mul_comm. rewrite <- Z.div_mod by lia. reflexivity.
Qed.

Lemma digits_value_cons :
  forall base c l,
    digits_value base (c :: l) = digits_value base l + digit_value c * base ^ Zlength l.
Proof. reflexivity. Qed.

Lemma fold_left_digits_value_general :
  forall (l : list Z) (base acc : Z),
    2 <= base ->
    fold_left (fun acc c => acc * base + (c - 48)) l acc =
      acc * base ^ Zlength l + digits_value base l.
Proof.
  intros l base acc Hbase.
  revert acc.
  induction l as [| c l' IH].
  - intros acc. simpl. ring.
  - intros acc.
    assert (Hfold : fold_left (fun acc c => acc * base + (c - 48)) (c :: l') acc =
                fold_left (fun acc c => acc * base + (c - 48)) l' (acc * base + (c - 48))) by reflexivity.
    rewrite Hfold.
    rewrite IH.
    rewrite Zlength_cons.
    rewrite digits_value_cons.
    assert (Hl' : 0 <= Zlength l') by apply Zlength_nonneg.
    replace (base ^ Z.succ (Zlength l')) with (base * base ^ Zlength l') by (symmetry; apply Z.pow_succ_r; lia).
    set (p := base ^ Zlength l').
    set (d := digits_value base l').
    set (dv := digit_value c).
    clearbody p d dv.
    ring.
Qed.

Lemma fold_left_digits_value :
  forall (l : list Z) (base : Z),
    2 <= base ->
    fold_left (fun acc c => acc * base + (c - 48)) l 0 = digits_value base l.
Proof.
  intros l base Hbase.
  rewrite fold_left_digits_value_general by lia.
  ring.
Qed.

Lemma problem_44_spec_base_digits_pos :
  forall x base : Z,
    2 <= base < 10 ->
    0 <= x ->
    problem_44_spec x base (base_digits_pos x base).
Proof.
  intros x base Hbase Hxpos.
  unfold problem_44_spec.
  split.
  - apply Forall_forall. intros c Hc.
    apply In_Znth in Hc. destruct Hc as [k [Hk Heq]].
    subst c.
    pose proof (base_digits_pos_char_range x Hxpos base k Hbase) as Hrange.
    assert (0 <= k < Zlength (base_digits_pos x base)) by lia.
    specialize (Hrange Hxpos H). lia.
  - rewrite fold_left_digits_value by lia.
    apply digits_value_base_digits_pos; lia.
Qed.

Lemma replace_Znth_repeat_app :
  forall (A : Type) (n : Z) (a b d : A) (prefix suffix : list A),
    n = Zlength prefix ->
    replace_Znth n a (prefix ++ b :: suffix) = prefix ++ a :: suffix.
Proof.
  intros A n a b d prefix suffix Hn.
  subst n.
  induction prefix as [| x prefix' IH].
  - reflexivity.
  - simpl. rewrite Zlength_cons.
    assert (Hpos : Z.succ (Zlength prefix') > 0) by (pose proof (Zlength_nonneg prefix'); lia).
    rewrite replace_Znth_cons by exact Hpos.
    replace (Z.succ (Zlength prefix') - 1) with (Zlength prefix') by lia.
    simpl. f_equal. apply IH.
Qed.

Lemma app_cons_assoc :
  forall (A : Type) (l1 l2 : list A) (a : A),
    l1 ++ a :: l2 = (l1 ++ a :: nil) ++ l2.
Proof.
  intros. rewrite <- app_assoc. reflexivity.
Qed.

Lemma repeat_Z_tail_zero :
  forall n : Z,
    0 <= n ->
    repeat_Z 0 (n + 1) = repeat_Z 0 n ++ 0 :: nil.
Proof.
  intros n Hn.
  unfold repeat_Z.
  replace (Z.to_nat (n + 1)) with (S (Z.to_nat n)) by (rewrite Z2Nat.inj_add by lia; lia).
  rewrite repeat_cons. reflexivity.
Qed.
