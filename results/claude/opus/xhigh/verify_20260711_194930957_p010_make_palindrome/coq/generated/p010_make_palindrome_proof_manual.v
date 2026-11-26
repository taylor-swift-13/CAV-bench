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
From SimpleC.EE.CAV.verify_20260711_194930957_p010_make_palindrome Require Import p010_make_palindrome_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import string_bridge.
Require Import p010_make_palindrome.
Local Open Scope sac.

(* ================================================================= *)
(*  Pure math helper library                                          *)
(* ================================================================= *)

(* ---- Zlength / Znth basic list lemmas not in scope ---- *)

Lemma Zlength_map_Z : forall {A B} (f : A -> B) (l : list A),
  Zlength (map f l) = Zlength l.
Proof. intros. rewrite !Zlength_correct, length_map. reflexivity. Qed.

Lemma Zlength_rev_Z : forall {A} (l : list A), Zlength (rev l) = Zlength l.
Proof. intros. rewrite !Zlength_correct, length_rev. reflexivity. Qed.

Lemma Znth_map_Z : forall {A B} (f : A -> B) (d : A) (i : Z) (l : list A),
  Znth i (map f l) (f d) = f (Znth i l d).
Proof. intros. unfold Znth. rewrite map_nth. reflexivity. Qed.

Lemma Znth_rev_Z : forall {A} (d : A) (i : Z) (l : list A),
  0 <= i < Zlength l -> Znth i (rev l) d = Znth (Zlength l - 1 - i) l d.
Proof.
  intros A d i l Hi. unfold Znth.
  assert (Hlt : (Z.to_nat i < length l)%nat).
  { rewrite Zlength_correct in Hi. apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia. lia. }
  rewrite rev_nth by lia.
  f_equal.
  apply Nat2Z.inj.
  rewrite Nat2Z.inj_sub by lia.
  rewrite Nat2Z.inj_succ.
  rewrite Z2Nat.id by lia.
  rewrite Z2Nat.id.
  2:{ lia. }
  rewrite Zlength_correct. lia.
Qed.

Lemma Znth_firstn_Z : forall {A} (d : A) (i n : Z) (l : list A),
  0 <= i < n -> Znth i (firstn (Z.to_nat n) l) d = Znth i l d.
Proof.
  intros A d i n l Hi. unfold Znth. apply nth_firstn.
  apply Nat2Z.inj_lt. rewrite !Z2Nat.id by lia. lia.
Qed.

Lemma Zlength_firstn_le : forall {A} (n : Z) (l : list A),
  0 <= n <= Zlength l -> Zlength (firstn (Z.to_nat n) l) = n.
Proof.
  intros A n l Hn. rewrite Zlength_correct, length_firstn.
  rewrite Zlength_correct in Hn.
  rewrite Nat.min_l.
  2:{ apply Nat2Z.inj_le. rewrite Z2Nat.id by lia. lia. }
  rewrite Z2Nat.id by lia. reflexivity.
Qed.

(* ---- ascii injectivity on the byte range ---- *)

Lemma ascii_of_inj : forall a b,
  0 <= a < 256 -> 0 <= b < 256 -> ascii_of a = ascii_of b -> a = b.
Proof.
  intros a b Ha Hb H. unfold ascii_of in H.
  apply (f_equal nat_of_ascii) in H.
  assert (Hna : (Z.to_nat a < 256)%nat).
  { change 256%nat with (Z.to_nat 256). apply Z2Nat.inj_lt; lia. }
  assert (Hnb : (Z.to_nat b < 256)%nat).
  { change 256%nat with (Z.to_nat 256). apply Z2Nat.inj_lt; lia. }
  rewrite (nat_ascii_embedding _ Hna) in H.
  rewrite (nat_ascii_embedding _ Hnb) in H.
  apply Z2Nat.inj; lia.
Qed.

(* ---- string_bridge <-> list bridge ---- *)

Lemma las_string_of_list : forall m,
  list_ascii_of_string (string_of_list m) = map ascii_of m.
Proof. induction m; simpl; [reflexivity | rewrite IHm; reflexivity]. Qed.

Lemma las_app : forall a b,
  list_ascii_of_string (a ++ b) = list_ascii_of_string a ++ list_ascii_of_string b.
Proof. induction a; simpl; intros; [reflexivity | rewrite IHa; reflexivity]. Qed.

Lemma string_of_list_app : forall a b : list Z,
  string_of_list (a ++ b) = (string_of_list a ++ string_of_list b)%string.
Proof. induction a; simpl; intros; [reflexivity | rewrite IHa; reflexivity]. Qed.

Lemma sola_las : forall s, string_of_list_ascii (list_ascii_of_string s) = s.
Proof. induction s; simpl; [reflexivity | rewrite IHs; reflexivity]. Qed.

Lemma las_sola : forall xs, list_ascii_of_string (string_of_list_ascii xs) = xs.
Proof. induction xs; simpl; [reflexivity | rewrite IHxs; reflexivity]. Qed.

Lemma prefix_append : forall s t : string, prefix s (s ++ t) = true.
Proof.
  induction s as [| ah at' IHs]; intros t.
  - destruct t; reflexivity.
  - simpl. destruct (ascii_dec ah ah); [apply IHs | congruence].
Qed.

Lemma prefix_app_exists : forall a b : string,
  prefix a b = true -> exists c, b = (a ++ c)%string.
Proof.
  induction a as [| ah at' IHa]; intros b H.
  - exists b. reflexivity.
  - destruct b as [| x b']; simpl in H.
    + discriminate.
    + destruct (ascii_dec ah x) as [Hax | Hax]; [subst x | discriminate].
      destruct (IHa b' H) as [c Hc]. exists c. simpl. rewrite Hc. reflexivity.
Qed.

Lemma palindrome_iff : forall p,
  palindrome p <-> list_ascii_of_string p = rev (list_ascii_of_string p).
Proof.
  intros p. unfold palindrome. split; intro H.
  - apply (f_equal list_ascii_of_string) in H.
    rewrite las_sola in H. exact H.
  - rewrite <- H at 1. rewrite sola_las. reflexivity.
Qed.

(* ---- pal_suffix symmetry ---- *)

Lemma pal_suffix_sym : forall best l,
  pal_suffix best l ->
  forall k, 0 <= k < Zlength l - best ->
    Znth (best + k) l 0 = Znth (Zlength l - 1 - k) l 0.
Proof.
  intros best l Hp k Hk. unfold pal_suffix in Hp. destruct Hp as [Hrange Hpal].
  destruct (Z_lt_le_dec k (Zlength l - best - 1 - k)) as [Hlt | Hge].
  - apply Hpal; lia.
  - destruct (Z.eq_dec k (Zlength l - best - 1 - k)) as [Heq | Hne].
    + assert (best + k = Zlength l - 1 - k) by lia. rewrite H. reflexivity.
    + set (k' := Zlength l - best - 1 - k).
      assert (Hk' : 0 <= k' < Zlength l - best) by (unfold k'; lia).
      assert (Hmid' : k' < Zlength l - best - 1 - k') by (unfold k'; lia).
      specialize (Hpal k' Hk' Hmid').
      replace (best + k') with (Zlength l - 1 - k) in Hpal by (unfold k'; lia).
      replace (Zlength l - 1 - k') with (best + k) in Hpal by (unfold k'; lia).
      symmetry. exact Hpal.
Qed.

(* ---- pal_suffix at last index (single char suffix) ---- *)

Lemma pal_suffix_last : forall l, 1 <= Zlength l -> pal_suffix (Zlength l - 1) l.
Proof.
  intros l Hl. unfold pal_suffix. split; [lia |].
  intros k Hk Hmid. lia.
Qed.

(* ================================================================= *)
(*  make_pal_output facts                                            *)
(* ================================================================= *)

(* sublist 0 best l = firstn (Z.to_nat best) l ; used to match memory *)
Lemma sublist0_firstn : forall {A} (best : Z) (l : list A),
  sublist 0 best l = firstn (Z.to_nat best) l.
Proof. intros. unfold sublist. simpl. reflexivity. Qed.

Lemma sublist_nn : forall {A} (n : Z) (l : list A), sublist n n l = nil.
Proof.
  intros. unfold sublist. apply skipn_all2.
  rewrite length_firstn. apply Nat.le_min_l.
Qed.

Lemma sublist_split_last : forall (l : list Z) (i : Z),
  0 <= i < Zlength l -> sublist 0 (i + 1) l = app (sublist 0 i l) (cons (Znth i l 0) nil).
Proof.
  intros l i Hi. rewrite (sublist_split 0 (i + 1) i l) by lia.
  rewrite (sublist_single 0 i l) by lia. reflexivity.
Qed.

Lemma sublist_cons_front : forall (l : list Z) (lo hi : Z),
  0 <= lo < hi -> hi <= Zlength l ->
  sublist lo hi l = cons (Znth lo l 0) (sublist (lo + 1) hi l).
Proof.
  intros l lo hi Hlo Hhi.
  rewrite (sublist_split lo hi (lo + 1) l) by lia.
  rewrite (sublist_single 0 lo l) by lia. reflexivity.
Qed.

Lemma make_pal_output_sublist : forall best l,
  make_pal_output best l = app l (rev (sublist 0 best l)).
Proof. intros. unfold make_pal_output. rewrite sublist0_firstn. reflexivity. Qed.

Lemma Zlength_make_pal_output : forall best l,
  0 <= best <= Zlength l ->
  Zlength (make_pal_output best l) = Zlength l + best.
Proof.
  intros best l Hb. unfold make_pal_output.
  rewrite Zlength_app, Zlength_rev_Z, Zlength_firstn_le by lia.
  lia.
Qed.

(* Znth of make_pal_output on the prefix part *)
Lemma Znth_mpo_lo : forall best l x,
  0 <= best <= Zlength l -> 0 <= x < Zlength l ->
  Znth x (make_pal_output best l) 0 = Znth x l 0.
Proof.
  intros best l x Hb Hx. unfold make_pal_output.
  rewrite app_Znth1 by lia. reflexivity.
Qed.

(* Znth of make_pal_output on the reversed-suffix part *)
Lemma Znth_mpo_hi : forall best l x,
  0 <= best <= Zlength l -> Zlength l <= x < Zlength l + best ->
  Znth x (make_pal_output best l) 0 = Znth (best - 1 - (x - Zlength l)) l 0.
Proof.
  intros best l x Hb Hx. unfold make_pal_output.
  assert (Hlen : Zlength (firstn (Z.to_nat best) l) = best) by (apply Zlength_firstn_le; lia).
  rewrite app_Znth2 by lia.
  rewrite Znth_rev_Z by (rewrite Hlen; lia).
  rewrite Hlen.
  rewrite Znth_firstn_Z by lia.
  reflexivity.
Qed.

Lemma make_pal_output_is_rev : forall best l,
  0 <= best <= Zlength l -> pal_suffix best l ->
  make_pal_output best l = rev (make_pal_output best l).
Proof.
  intros best l Hb Hp.
  apply (list_eq_ext _ _ 0).
  rewrite Zlength_rev_Z. split; [reflexivity |].
  intros i Hi.
  rewrite Zlength_make_pal_output in Hi by lia.
  rewrite Znth_rev_Z by (rewrite Zlength_make_pal_output; lia).
  rewrite Zlength_make_pal_output by lia.
  set (N := Zlength l + best).
  destruct (Z_lt_le_dec i (Zlength l)) as [Hi1 | Hi1];
  destruct (Z_lt_le_dec (N - 1 - i) (Zlength l)) as [Hi2 | Hi2].
  - (* both in prefix: i >= best, use pal_suffix_sym *)
    rewrite !Znth_mpo_lo by lia.
    set (k := i - best).
    assert (Hk : 0 <= k < Zlength l - best) by (unfold k, N in *; lia).
    pose proof (pal_suffix_sym _ _ Hp k Hk) as Hs.
    replace (best + k) with i in Hs by (unfold k; lia).
    replace (Zlength l - 1 - k) with (N - 1 - i) in Hs by (unfold k, N; lia).
    exact Hs.
  - (* i in prefix, N-1-i in suffix : i < best *)
    rewrite Znth_mpo_lo by lia.
    rewrite Znth_mpo_hi by (unfold N in *; lia).
    f_equal. unfold N. lia.
  - (* i in suffix, N-1-i in prefix *)
    rewrite Znth_mpo_hi by (unfold N in *; lia).
    rewrite Znth_mpo_lo by (unfold N in *; lia).
    f_equal. unfold N. lia.
  - (* both in suffix: impossible *)
    unfold N in *. lia.
Qed.

Lemma make_pal_output_nonzero : forall best l,
  0 <= best <= Zlength l ->
  (forall k, 0 <= k < Zlength l -> Znth k l 0 <> 0) ->
  forall x, 0 <= x < Zlength (make_pal_output best l) -> Znth x (make_pal_output best l) 0 <> 0.
Proof.
  intros best l Hb Hnz x Hx.
  rewrite Zlength_make_pal_output in Hx by lia.
  destruct (Z_lt_le_dec x (Zlength l)) as [Hx1 | Hx1].
  - rewrite Znth_mpo_lo by lia. apply Hnz. lia.
  - rewrite Znth_mpo_hi by lia. apply Hnz. lia.
Qed.

(* ================================================================= *)
(*  problem_10_spec proof                                            *)
(* ================================================================= *)

Lemma mpo_prefix : forall best l,
  0 <= best <= Zlength l ->
  prefix (string_of_list l) (string_of_list (make_pal_output best l)) = true.
Proof.
  intros best l Hb. unfold make_pal_output.
  rewrite string_of_list_app. apply prefix_append.
Qed.

Lemma mpo_palindrome : forall best l,
  0 <= best <= Zlength l -> pal_suffix best l ->
  palindrome (string_of_list (make_pal_output best l)).
Proof.
  intros best l Hb Hp.
  apply palindrome_iff.
  rewrite las_string_of_list.
  rewrite <- map_rev.
  rewrite <- make_pal_output_is_rev by assumption.
  reflexivity.
Qed.

Lemma mpo_minimal : forall best l,
  0 <= best <= Zlength l -> ascii_range l -> first_pal_suffix best l ->
  forall p : string,
    prefix (string_of_list l) p = true /\ palindrome p ->
    Zlength (make_pal_output best l) <= Zlength (list_ascii_of_string p).
Proof.
  intros best l Hb Har Hfps p [Hpre Hpal].
  destruct Hfps as [_ [_ Hmin]].
  rewrite Zlength_make_pal_output by lia.
  remember (list_ascii_of_string p) as pc eqn:Hpceq.
  destruct (prefix_app_exists _ _ Hpre) as [c Hc].
  assert (Hpc : pc = map ascii_of l ++ list_ascii_of_string c).
  { rewrite Hpceq, Hc, las_app, las_string_of_list. reflexivity. }
  assert (Hmzge : Zlength l <= Zlength pc).
  { rewrite Hpc, Zlength_app, Zlength_map_Z.
    assert (0 <= Zlength (list_ascii_of_string c)) by (rewrite Zlength_correct; lia).
    lia. }
  assert (Hprefix : forall i, 0 <= i < Zlength l ->
            Znth i pc (ascii_of 0) = ascii_of (Znth i l 0)).
  { intros i Hi. rewrite Hpc.
    rewrite app_Znth1 by (rewrite Zlength_map_Z; lia).
    apply (Znth_map_Z ascii_of 0). }
  assert (Hpalc : pc = rev pc) by (rewrite Hpceq; apply palindrome_iff; exact Hpal).
  assert (Hpsym : forall i, 0 <= i < Zlength pc ->
            Znth i pc (ascii_of 0) = Znth (Zlength pc - 1 - i) pc (ascii_of 0)).
  { intros i Hi. rewrite Hpalc at 1. rewrite Znth_rev_Z by lia. reflexivity. }
  destruct (Z_le_gt_dec (Zlength l + best) (Zlength pc)) as [Hok | Hbad]; [exact Hok |].
  exfalso.
  remember (Zlength pc - Zlength l) as t eqn:Hteq.
  assert (Ht : 0 <= t < best) by lia.
  apply (Hmin t Ht).
  unfold pal_suffix. split; [lia |].
  intros k Hk Hmidk.
  assert (Hidx1 : 0 <= t + k < Zlength l) by lia.
  assert (Hidx2 : 0 <= Zlength l - 1 - k < Zlength l) by lia.
  assert (Hchar : Znth (t + k) pc (ascii_of 0) = Znth (Zlength l - 1 - k) pc (ascii_of 0)).
  { pose proof (Hpsym (t + k)) as Hs.
    rewrite Hs by lia.
    f_equal. lia. }
  rewrite (Hprefix (t + k) Hidx1) in Hchar.
  rewrite (Hprefix (Zlength l - 1 - k) Hidx2) in Hchar.
  apply ascii_of_inj in Hchar.
  - exact Hchar.
  - unfold ascii_range in Har. apply Har. lia.
  - unfold ascii_range in Har. apply Har. lia.
Qed.

Lemma problem_10_spec_holds : forall best l,
  0 <= best <= Zlength l -> ascii_range l -> first_pal_suffix best l ->
  problem_10_spec l (make_pal_output best l).
Proof.
  intros best l Hb Har Hfps.
  assert (Hp : pal_suffix best l) by (destruct Hfps as [_ [Hp _]]; exact Hp).
  unfold problem_10_spec. split; [| split].
  - apply mpo_prefix; lia.
  - apply mpo_palindrome; [lia | exact Hp].
  - apply mpo_minimal; [lia | exact Har | exact Hfps].
Qed.

(* ================================================================= *)
(*  Witness proofs                                                   *)
(* ================================================================= *)

Lemma proof_of_is_pal_suffix_entail_wit_2 : is_pal_suffix_entail_wit_2.
Proof.
  pre_process.
  assert (Hi' : Znth i (app l (cons 0 nil)) 0 = Znth i l 0) by (apply app_Znth1; lia).
  assert (Hj' : Znth j (app l (cons 0 nil)) 0 = Znth j l 0) by (apply app_Znth1; lia).
  assert (Hij : Znth i l 0 = Znth j l 0).
  { rewrite <- Hi', <- Hj'. assumption. }
  assert (Hnew : forall p, start_pre <= p /\ p < i + 1 ->
                   Znth p l 0 = Znth (start_pre + n_pre - 1 - p) l 0).
  { intros p [Hp1 Hp2]. destruct (Z.eq_dec p i) as [-> | Hpi].
    - replace (start_pre + n_pre - 1 - i) with j by lia. exact Hij.
    - match goal with
      | Hpr : forall q, _ -> @eq Z (Znth q l 0) _ |- _ => apply Hpr; lia
      end. }
  split_pure_spatial.
  - cancel (CharArray.full s_pre (n_pre + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; (try assumption; try lia).
Qed.

Lemma proof_of_is_pal_suffix_return_wit_1 : is_pal_suffix_return_wit_1.
Proof.
  pre_process.
  assert (Hps : pal_suffix start_pre l).
  { unfold pal_suffix. split; [lia |].
    intros k Hk Hmid.
    match goal with
    | Hpr : forall q, _ -> @eq Z (Znth q l 0) _ |- _ =>
      specialize (Hpr (start_pre + k));
      replace (start_pre + n_pre - 1 - (start_pre + k)) with (Zlength l - 1 - k) in Hpr by lia;
      apply Hpr; lia
    end. }
  Left. split_pure_spatial.
  - cancel (CharArray.full s_pre (n_pre + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; (try assumption; try lia).
Qed.

Lemma proof_of_is_pal_suffix_return_wit_2 : is_pal_suffix_return_wit_2.
Proof.
  pre_process.
  assert (Hnps : ~ pal_suffix start_pre l).
  { intro Hpal.
    assert (Heq : Znth i l 0 = Znth j l 0).
    { unfold pal_suffix in Hpal. destruct Hpal as [_ Hpal].
      specialize (Hpal (i - start_pre)).
      replace (start_pre + (i - start_pre)) with i in Hpal by lia.
      replace (Zlength l - 1 - (i - start_pre)) with j in Hpal by lia.
      apply Hpal; lia. }
    assert (Hi' : Znth i (app l (cons 0 nil)) 0 = Znth i l 0) by (apply app_Znth1; lia).
    assert (Hj' : Znth j (app l (cons 0 nil)) 0 = Znth j l 0) by (apply app_Znth1; lia).
    match goal with
    | Hne : Znth i (app l (cons 0 nil)) 0 <> Znth j (app l (cons 0 nil)) 0 |- _ =>
      apply Hne; rewrite Hi', Hj'; exact Heq
    end. }
  Right. split_pure_spatial.
  - cancel (CharArray.full s_pre (n_pre + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; (try assumption; try lia).
Qed.

Lemma proof_of_is_pal_suffix_return_wit_3 : is_pal_suffix_return_wit_3.
Proof.
  pre_process.
  assert (Hps : pal_suffix start_pre l).
  { unfold pal_suffix. split; [lia |].
    intros k Hk Hmid. exfalso. lia. }
  Left. split_pure_spatial.
  - cancel (CharArray.full s_pre (n_pre + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; (try assumption; try lia).
Qed.

Lemma proof_of_p010_make_palindrome_safety_wit_10 : p010_make_palindrome_safety_wit_10.
Proof.
  pre_process.
  assert (Hd : INT_MAX ÷ 2 = 1073741823) by reflexivity.
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p010_make_palindrome_safety_wit_11 : p010_make_palindrome_safety_wit_11.
Proof.
  pre_process.
  assert (Hd : INT_MAX ÷ 2 = 1073741823) by reflexivity.
  split_pures; dump_pre_spatial; lia.
Qed.

Lemma proof_of_p010_make_palindrome_entail_wit_1 : p010_make_palindrome_entail_wit_1.
Proof.
  pre_process.
  subst retval.
  assert (Himp1 : len = len -> forall t, 0 <= t /\ t < 0 -> ~ pal_suffix t l)
    by (intros _ t [? ?]; lia).
  assert (Himp2 : len < len -> len < 0 /\ first_pal_suffix len l)
    by (intros ?; exfalso; lia).
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
    apply derivable1_refl.
  - split_pures; dump_pre_spatial; (try assumption; try lia).
Qed.

Lemma proof_of_p010_make_palindrome_entail_wit_2_1 : p010_make_palindrome_entail_wit_2_1.
Proof.
  pre_process.
  assert (Hall : forall t, 0 <= t /\ t < i -> ~ pal_suffix t l).
  { match goal with Hbl : best = len -> forall q, _ |- _ => apply Hbl; assumption end. }
  assert (Himp1 : i = len -> forall t, 0 <= t /\ t < i + 1 -> ~ pal_suffix t l)
    by (intros Hie; exfalso; lia).
  assert (Hfps : first_pal_suffix i l).
  { unfold first_pal_suffix. split; [lia | split; [assumption | exact Hall]]. }
  assert (Himp2 : i < len -> i < i + 1 /\ first_pal_suffix i l)
    by (intros _; split; [lia | exact Hfps]).
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; (try assumption; try lia).
Qed.

Lemma proof_of_p010_make_palindrome_entail_wit_3_1 : p010_make_palindrome_entail_wit_3_1.
Proof.
  pre_process.
  assert (HZ : Zlength l = len) by assumption.
  assert (Hz0 : Zlength l = 0).
  { assert (Hie : i = len) by lia.
    destruct (Z.eq_dec len 0) as [He | Hne]; [lia |].
    exfalso.
    assert (Hnp : ~ pal_suffix (len - 1) l).
    { match goal with Hbl : best = len -> forall q, _ |- _ =>
        apply (Hbl ltac:(assumption) (len - 1)); split; lia end. }
    apply Hnp. rewrite <- HZ. apply pal_suffix_last. lia. }
  assert (Hfps0 : first_pal_suffix 0 l).
  { unfold first_pal_suffix, pal_suffix.
    split; [lia | split].
    - split; [lia | intros k Hk Hmid; exfalso; lia].
    - intros t Ht; exfalso; lia. }
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
  - split_pures; dump_pre_spatial; (try assumption; try lia).
Qed.

Lemma proof_of_p010_make_palindrome_entail_wit_4 : p010_make_palindrome_entail_wit_4.
Proof.
  pre_process.
  sep_apply CharArray.undef_full_to_undef_seg.
  assert (Hs00 : sublist 0 0 l = @nil Z) by (rewrite sublist_nn; reflexivity).
  rewrite Hs00.
  rewrite (CharArray.full_empty retval 0).
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.undef_seg retval 0 ((len + best) + 1)).
  - split_pures; dump_pre_spatial; (try assumption; try lia).
Qed.

Lemma proof_of_p010_make_palindrome_entail_wit_5 : p010_make_palindrome_entail_wit_5.
Proof.
  pre_process.
  assert (Hai : Znth i (app l (cons 0 nil)) 0 = Znth i l 0) by (apply app_Znth1; lia).
  rewrite Hai.
  rewrite (sublist_split_last l i) by lia.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (i + 1) (app (sublist 0 i l) (cons (Znth i l 0) nil))).
    cancel (CharArray.undef_seg out (i + 1) (out_len + 1)).
  - split_pures; dump_pre_spatial; (try assumption; try lia).
Qed.

Lemma proof_of_p010_make_palindrome_entail_wit_6 : p010_make_palindrome_entail_wit_6.
Proof.
  pre_process.
  assert (Hie : i = len) by lia. subst i.
  assert (Hsl : sublist 0 len l = l) by (apply sublist_self; lia).
  rewrite Hsl.
  assert (Hc : app l (rev (sublist (best - 0) best l)) = l).
  { replace (best - 0) with best by lia. rewrite sublist_nn.
    change (rev (@nil Z)) with (@nil Z). apply app_nil_r. }
  rewrite Hc.
  replace (len + 0) with len by lia.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out len l).
    cancel (CharArray.undef_seg out len (out_len + 1)).
  - split_pures; dump_pre_spatial; (try assumption; try lia).
Qed.

Lemma proof_of_p010_make_palindrome_entail_wit_7 : p010_make_palindrome_entail_wit_7.
Proof.
  pre_process.
  assert (Hz : Znth ((best - 1) - k) (app l (cons 0 nil)) 0 = Znth (best - 1 - k) l 0)
    by (apply app_Znth1; lia).
  rewrite Hz.
  assert (Hc : app (app l (rev (sublist (best - k) best l))) (cons (Znth (best - 1 - k) l 0) nil)
             = app l (rev (sublist (best - (k + 1)) best l))).
  { rewrite <- app_assoc. f_equal.
    replace (best - (k + 1)) with (best - k - 1) by lia.
    rewrite (sublist_cons_front l (best - k - 1) best) by lia.
    replace (best - k - 1 + 1) with (best - k) by lia.
    cbn [rev].
    replace (best - 1 - k) with (best - k - 1) by lia. reflexivity. }
  rewrite Hc.
  replace (len + k + 1) with (len + (k + 1)) by lia.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (len + (k + 1)) (app l (rev (sublist (best - (k + 1)) best l)))).
    cancel (CharArray.undef_seg out (len + (k + 1)) (out_len + 1)).
  - split_pures; dump_pre_spatial; (try assumption; try lia).
Qed.

Lemma proof_of_p010_make_palindrome_return_wit_1 : p010_make_palindrome_return_wit_1.
Proof.
  pre_process.
  assert (Hkb : k_3 = best) by lia. subst k_3.
  assert (HZ : Zlength l = len) by assumption.
  assert (Hnzl : forall k, 0 <= k < Zlength l -> Znth k l 0 <> 0)
    by (rewrite HZ; assumption).
  assert (Hspec : problem_10_spec l (make_pal_output best l))
    by (apply problem_10_spec_holds; [lia | assumption | assumption]).
  assert (Hnz : forall x, 0 <= x < Zlength (make_pal_output best l) ->
                  Znth x (make_pal_output best l) 0 <> 0)
    by (apply make_pal_output_nonzero; [lia | exact Hnzl]).
  assert (Hzlen : Zlength (make_pal_output best l) = len + best)
    by (rewrite Zlength_make_pal_output; lia).
  Exists (make_pal_output best l).
  replace (best - best) with 0 by lia.
  rewrite <- (make_pal_output_sublist best l).
  rewrite (CharArray.undef_seg_empty out (out_len + 1)).
  replace (len + best + 1) with (Zlength (make_pal_output best l) + 1) by lia.
  split_pure_spatial.
  - cancel (CharArray.full str_pre (len + 1) (app l (cons 0 nil))).
    cancel (CharArray.full out (Zlength (make_pal_output best l) + 1)
              (app (make_pal_output best l) (cons 0 nil))).
  - split_pures; dump_pre_spatial; (try assumption; try lia).
Qed.

Lemma proof_of_p010_make_palindrome_partial_solve_wit_1_pure : p010_make_palindrome_partial_solve_wit_1_pure.
Proof.
  pre_process.
  assert (Hd : INT_MAX ÷ 2 = 1073741823) by reflexivity.
  split_pures; dump_pre_spatial; (try assumption; try lia).
Qed.

Lemma proof_of_p010_make_palindrome_partial_solve_wit_2_pure : p010_make_palindrome_partial_solve_wit_2_pure.
Proof.
  pre_process.
  assert (Hd : INT_MAX ÷ 2 = 1073741823) by reflexivity.
  split_pures; dump_pre_spatial; (try assumption; try lia).
Qed.
