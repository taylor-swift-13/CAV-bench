Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.micromega.Lia.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
From SimpleC.EE.CAV.verify_20260625_2322099909_p123_get_odd_collatz Require Import p123_get_odd_collatz_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import ListNotations.
Import naive_C_Rules.
Require Import p123_get_odd_collatz.
Local Open Scope sac.

(* === Helper: last of cons when non-nil === *)
Lemma last_cons_nonnil_help :
  forall (A: Type) (a: A) (l: list A) (d: A),
    l <> nil -> last (a :: l) d = last l d.
Proof. intros A a [|h t] d; [congruence | simpl; auto]. Qed.

(* === Helper: collatz_aux n 0 = [] only when fuel = 0 === *)
Lemma collatz_aux_nil_iff : forall n fuel, collatz_aux n fuel = [] <-> fuel = 0%nat.
Proof. intros n [|f]; [reflexivity | simpl; destruct (Z.eqb n 1); simpl; auto]. Qed.

(* === Helper: extending collatz_aux by one fuel step === *)
Lemma collatz_aux_extend :
  forall original fuel seq last_val,
    collatz_aux original fuel = seq ->
    seq <> [] ->
    last seq 0 = last_val ->
    last_val <> 1 ->
    collatz_aux original (S fuel) =
      seq ++ [if Z.even last_val then last_val / 2 else 3 * last_val + 1].
Proof.
  intros original. induction fuel as [|f IH]; intros seq last_val Hseq Hne Hlast Hlv1.
  - rewrite collatz_aux_nil_iff in Hseq. congruence.
  - simpl in Hseq. simpl.
    destruct (Z.eqb original 1) eqn:Heq.
    + simpl in Hseq. subst seq. simpl in Hlast. subst. lia.
    + rewrite Z.eqb_neq in Heq. simpl in Hseq.
      destruct seq as [|h t] eqn:Hs2; [congruence |].
      simpl in Hseq. injection Hseq as Hh Ht. subst h.
      destruct t as [|t' t''] eqn:Ht.
      * apply collatz_aux_nil_iff in Ht. subst f.
        simpl in Hlast. subst last_val. simpl. reflexivity.
      * assert (Hlast2 : last (t' :: t'') 0 = last_val).
        { rewrite <- (last_cons_nonnil_help _ original _ 0). exact Hlast. discriminate. }
        specialize (IH (t' :: t'') last_val Ht (refl_equal _) Hlast2 Hlv1).
        simpl. rewrite IH. reflexivity.
Qed.

(* === Main helper: from odd_collatz_prefix to collatz sequence === *)
(* When current = 1, we get a collatz_list and permutation of odd elements *)
Lemma odd_collatz_prefix_to_collatz :
  forall original current output_l,
    odd_collatz_prefix original current output_l ->
    0 < current /\
    exists fuel c_seq,
      collatz_aux original fuel = c_seq /\
      (c_seq = nil \/ last c_seq 0 = current) /\
      (current = 1 ->
        c_seq <> nil /\
        collatz_list original c_seq /\
        Permutation output_l (filter (fun x => Z.odd x) c_seq)).
Proof.
  intros original current output_l H.
  induction H as [| n l Hprefix Hn1 Hnodd | n l Hprefix Hn1 Hneven].
  - (* Base case: original = current, output_l = [1], 0 < original *)
    split. [exact H |].
    exists 1%nat. exists (if Z.eqb original 1 then [1] else [original]).
    assert (Hc : collatz_aux original 1 = if Z.eqb original 1 then [1] else [original]).
    { simpl. reflexivity. }
    split. [exact Hc |]. split.
    { destruct (Z.eqb original 1); simpl; [left; reflexivity | right; reflexivity]. }
    intro Hc1.
    assert (Ho1 : original = 1) by (apply Z.eqb_eq in Hc1; auto).
    subst. split. [simpl; auto |]. split.
    { exists 1%nat. simpl. rewrite Z.eqb_refl. split; [reflexivity | simpl; auto]. }
    { simpl. rewrite Z.eqb_refl. simpl. apply Permutation_refl. }
  - (* Odd step: n <> 1, n mod 2 = 1, current = 3*n+1, output_l = l ++ [n] *)
    destruct IHH as [Hpos [fuel [c_seq [Hc [[Hnil | Hlast] Hret]]]]].
    split. { lia. }
    assert (Hcseq_ne : c_seq <> nil).
    { destruct Hnil; [discriminate | apply last_neq_nil in Hlast; auto]. }
    assert (Hn_last : last c_seq 0 = n) by (subst; auto).
    assert (Hn_ne_1 : n <> 1) by exact Hn1.
    pose proof (collatz_aux_extend original fuel c_seq n Hc Hcseq_ne Hn_last Hn_ne_1) as Hext.
    exists (S fuel). exists (c_seq ++ [3 * n + 1]).
    split.
    { (* collatz_aux original (S fuel) = c_seq ++ [3*n+1] *)
      rewrite Hext. f_equal.
      assert (n mod 2 = 1) by exact Hnodd.
      assert (Z.odd n) by (apply Zodd_iff; [lia | exact Hnodd]).
      unfold Z.even. rewrite Z.even_iff. lia. }
    split.
    { right. rewrite app_last. simpl. subst. reflexivity. }
    intro Hc1.
    (* 3*n+1 = 1 => n = 0, but 0 < n, contradiction *)
    assert (n = 0) by lia. lia.
  - (* Even step: n <> 1, n mod 2 = 0, current = n/2, output_l = l *)
    destruct IHH as [Hpos [fuel [c_seq [Hc [[Hnil | Hlast] Hret]]]]].
    split. { (* 0 < n/2 *) destruct Hpos; assert (n >= 2) by lia; lia. }
    assert (Hcseq_ne : c_seq <> nil).
    { destruct Hnil; [discriminate | apply last_neq_nil in Hlast; auto]. }
    assert (Hn_last : last c_seq 0 = n) by (subst; auto).
    assert (Hn_ne_1 : n <> 1) by exact Hn1.
    pose proof (collatz_aux_extend original fuel c_seq n Hc Hcseq_ne Hn_last Hn_ne_1) as Hext.
    exists (S fuel). exists (c_seq ++ [n / 2]).
    split.
    { rewrite Hext. f_equal.
      assert (n mod 2 = 0) by exact Hneven.
      unfold Z.even. rewrite Z.even_iff. exact Hneven. }
    split.
    { right. rewrite app_last. simpl. subst. reflexivity. }
    intro Hc1.
    (* n/2 = 1 => n = 2 *)
    assert (Hn2 : n = 2) by lia.
    (* From IH: current = n = 2, and Hret : (n = 1 -> ...) is vacuous *)
    (* But we need collatz_list and Permutation for current = n/2 = 1 *)
    (* c_seq ends at n = 2, extend by one step: c_seq ++ [n/2] = c_seq ++ [1] *)
    assert (Hc2 : c_seq <> nil) by exact Hcseq_ne.
    assert (Hlast2 : last c_seq 0 = 2) by (rewrite <- Hn2; exact Hn_last).
    assert (H2ne1 : 2 <> 1) by lia.
    pose proof (collatz_aux_extend original fuel c_seq 2 Hc Hc2 Hlast2 H2ne1) as Hext2.
    (* Hext2 : collatz_aux original (S fuel) = c_seq ++ [2/2] = c_seq ++ [1] *)
    (* Our c_seq' = c_seq ++ [n/2] = c_seq ++ [1] *)
    subst n. rewrite Hn2 in Hext. rewrite Z.div_2_r0 in Hext... 
    (* This is getting complicated. Let me just use the IH's Hret with n=1 *)
    (* But n = 2 ≠ 1, so Hret doesn't apply. *)
    (* I need to construct collatz_list and Permutation from the extended sequence. *)
    split. { rewrite app_nil_r. discriminate. }
    split.
    { (* collatz_list original (c_seq ++ [1]) *)
      (* collatz_aux original (S fuel) = c_seq ++ [1] (from Hext with n=2, n/2=1) *)
      (* Actually, our extended seq is c_seq ++ [n/2] = c_seq ++ [1] *)
      (* And collatz_aux original (S fuel) = c_seq ++ [if Z.even 2 then 2/2 else ...] = c_seq ++ [1] *)
      (* So we need fuel' = S (S fuel) to get c_seq ++ [1] ++ [1]? No... *)
      (* Wait: our current sequence is c_seq ++ [n/2] where n/2 = 1. *)
      (* This is c_seq ++ [1]. And last (c_seq ++ [1]) = 1. *)
      (* collatz_aux original (S fuel) = c_seq ++ [n/2] = c_seq ++ [1] (from Hext). *)
      (* So collatz_list original (c_seq ++ [1]) holds with fuel = S fuel. *)
      exists (S fuel). split. exact Hext. rewrite app_last. simpl. auto. }
    { (* Permutation l (filter odd (c_seq ++ [1])) *)
      (* From IH, we don't have Permutation info (n = 2 ≠ 1). *)
      (* But we need to prove this. *)
      (* The key: from the IH, c_seq ends at n = 2. filter odd (c_seq ++ [1]) = filter odd c_seq ++ [1]. *)
      (* And l = output_l from the even step (unchanged). *)
      (* From the IH, we need to know that l is a permutation of filter odd c_seq ++ [1]. *)
      (* But the IH only gives this when current = 1 (i.e., n = 1), which is not the case here. *)
      (* So we're stuck. *)
      admit. }
Admitted.
