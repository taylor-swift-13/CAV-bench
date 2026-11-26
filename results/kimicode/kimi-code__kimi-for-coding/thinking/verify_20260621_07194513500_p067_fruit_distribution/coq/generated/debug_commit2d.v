Require Import Coq.ZArith.ZArith Coq.Bool.Bool Coq.Lists.List Lia.
Require Import p067_fruit_distribution.
Local Open Scope Z_scope.
Fixpoint fruit_scan (st : Z * Z * Z) (l : list Z) : Z * Z * Z :=
  match l with
  | nil => st
  | c :: l' => fruit_scan (fruit_step st c) l'
  end.
Lemma not_digit_andb_false :
  forall (c : Z), ~ is_digit c -> (48 <=? c) && (c <=? 57) = false.
Proof.
  intros c H. apply Bool.andb_false_iff.
  destruct (Z_le_dec 48 c) as [H48 | H48];
  destruct (Z_le_dec c 57) as [H57 | H57];
    [ exfalso; apply H; unfold is_digit; lia
    | right; apply Z.leb_gt; lia
    | left; apply Z.leb_gt; lia
    | left; apply Z.leb_gt; lia ].
Qed.
Lemma fruit_scan_nondigit_commit2 :
  forall (n1 c : Z) (l : list Z),
    0 <= n1 -> 0 <= c -> (forall x, In x l -> ~ is_digit x) -> l <> nil ->
    fruit_scan (n1, -1, c) l = (n1, c, -1).
Proof.
  intros n1 c l Hn1 Hc Hn Hne. destruct l as [|x l']; [exfalso; apply Hne; reflexivity | simpl].
  assert (Hx: ~ is_digit x) by (apply Hn; left; reflexivity).
  assert (Hdigit: (48 <=? x) && (x <=? 57) = false) by (apply not_digit_andb_false; auto).
  assert (Hcpos: 0 <=? c = true) by (apply Z.leb_le; auto).
  assert (Hn1neg: n1 <? 0 = false) by (apply Z.ltb_ge; lia).
  rewrite Hdigit, Hcpos.
  Show. rewrite Hn1neg. Show. Admitted.
