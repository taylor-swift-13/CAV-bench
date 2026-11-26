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
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import naive_C_Rules.
Require Import p018_how_many_times.
Local Open Scope sac.

Lemma proof_of_p018_how_many_times_safety_wit_29 :
forall (substring_pre: Z) (str_pre: Z) (sub: (@list Z)) (l: (@list Z)) (ok: Z) (out: Z) (j: Z) (m0: Z) (n0: Z) (i: Z) ,
  “ (ok = 1) ” 
  &&  “ (j >= m0) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= (n0 - m0 )) ” 
  &&  “ (0 <= j) ” 
  &&  “ (j <= m0) ” 
  &&  “ (0 <= n0) ” 
  &&  “ (n0 < INT_MAX) ” 
  &&  “ (0 <= m0) ” 
  &&  “ (m0 < INT_MAX) ” 
  &&  “ (n0 = (Zlength (l))) ” 
  &&  “ (m0 = (Zlength (sub))) ” 
  &&  “ forall (k: Z) , (((0 <= k) /\ (k < n0)) -> ((Znth (k) (l) (0)) <> 0)) ” 
  &&  “ forall (k_2: Z) , (((0 <= k_2) /\ (k_2 < m0)) -> ((Znth (k_2) (sub) (0)) <> 0)) ” 
  &&  “ (problem_18_pre l sub ) ” 
  &&  “ (ascii_range l ) ” 
  &&  “ (ascii_range sub ) ” 
  &&  “ (out = (count_matches_upto (i) (l) (sub))) ” 
  &&  “ (ok = 1) ” 
  &&  “ (match_progress i j ok l sub ) ” 
  &&  “ ((i + j ) <= n0) ”
  &&  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "n0" ) )) # Int  |-> n0)
  **  ((( &( "m0" ) )) # Int  |-> m0)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "str" ) )) # Ptr  |-> str_pre)
  **  ((( &( "substring" ) )) # Ptr  |-> substring_pre)
  **  ((( &( "out" ) )) # Int  |-> out)
  **  ((( &( "ok" ) )) # Int  |-> ok)
  **  (CharArray.full str_pre (n0 + 1 ) (app (l) ((cons (0) (nil)))) )
  **  (CharArray.full substring_pre (m0 + 1 ) (app (sub) ((cons (0) (nil)))) )
|--
  “ ((out + 1 ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (out + 1 )) ”
.
Proof.
  pre_process.
  split_pures.
  - dump_pre_spatial.
    assert (Hout : out = count_matches_upto i l sub) by assumption.
    assert (Hcm : 0 <= count_matches_upto i l sub <= i).
    {
      unfold count_matches_upto.
      assert (Hnat : forall n, 0 <= count_matches_upto_nat n l sub <= Z.of_nat n).
      {
        induction n as [|n IH]; simpl.
        - lia.
        - destruct (match_at_zb (Z.of_nat n) l sub) eqn:Hmatch; simpl; lia.
      }
      pose proof (Hnat (Z.to_nat i)) as Htmp.
      rewrite Z2Nat.id in Htmp by lia.
      exact Htmp.
    }
    rewrite Hout.
    lia.
  - dump_pre_spatial.
    assert (Hout : out = count_matches_upto i l sub) by assumption.
    assert (Hcm : 0 <= count_matches_upto i l sub <= i).
    {
      unfold count_matches_upto.
      assert (Hnat : forall n, 0 <= count_matches_upto_nat n l sub <= Z.of_nat n).
      {
        induction n as [|n IH]; simpl.
        - lia.
        - destruct (match_at_zb (Z.of_nat n) l sub) eqn:Hmatch; simpl; lia.
      }
      pose proof (Hnat (Z.to_nat i)) as Htmp.
      rewrite Z2Nat.id in Htmp by lia.
      exact Htmp.
    }
    rewrite Hout.
    lia.
Qed.
