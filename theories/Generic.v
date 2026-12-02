(* Thanks Adam Chlipala *)

Require Import Eqdep.
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype ssrfun zify.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.


Ltac intros_until A :=
  lazymatch goal with
  | [ |- A -> _ ] => idtac
  | [ |- _ ] => intro; intros_until A
  end.

Ltac revert_top :=
  lazymatch goal with
  | [ H : _ |- _ ] => revert H
  end.

Ltac reverts :=
  repeat revert_top.

Ltac reverts_until A :=
  lazymatch goal with
  | [ |- A -> _ ] => idtac
  | [ |- _ ] => revert_top; reverts_until A
  end.

Ltac swap_top :=
  let top := fresh "top" in
  match goal with
  | [ H : _ |- _ ] => move=> top; revert H
  end.

(* Attempt to substitute on every equation hypothesis in the goal. *)
Ltac subst_top :=
  lazymatch goal with
  | [ |- _ = _ -> _ ] => intro; subst
  | [ |- _ <> _ ] => intro; subst
  | [ |- _ ] => idtac
  end.

Ltac subst_top_all := repeat subst_top.

Tactic Notation "given" constr(x)
   := ((assert x by eauto); revert_top).

Tactic Notation "given" constr(x)
   "as" ident(H)
   := (assert x as H by eauto).

Tactic Notation "given" constr(x)
   "by" tactic3(t)
  := ((assert x by t); revert_top).

Tactic Notation "given" constr(x)
   "as" ident(H)
   "by" tactic3(t)
   := (assert x as H by t).

Tactic Notation "given*" constr(x)
   := ((assert x by eauto); revert_top; move=> ?).

Tactic Notation "given*" constr(x)
   "by" tactic3(t)
   := (assert x by t; revert_top; move=> ?).

Tactic Notation "bind" constr(x)
  := (let H := fresh "H" in remember x as H; do 2 revert_top).

Tactic Notation "bind" constr(x)
  "noeqn"
  := (let H := fresh "H" in remember x as H; revert_top=> _; revert_top).

Tactic Notation "bind" constr(x)
  "as" ident(H)
   := (remember x as H).

Tactic Notation "bind" constr(x)
  "noeqn"
  "as" ident(H)
   := (remember x as H; revert_top=> _).

Tactic Notation "bind*" constr(x)
  "noeqn"
   := (remember x; do 2 revert_top; move=> ? _).

Tactic Notation "bind*" constr(x)
   := (remember x; do 2 revert_top; move=> ? ?).

(* Try f on all hypothesis until one succeeds. *)
Ltac try_until f :=
  match goal with
  | [ H : _ |- _ ] => f H
  end.

Ltac try_all f := repeat (try_until f).

Definition try_all_once_block_begin_ := True.
Definition try_all_once_block_end_ := True.

Ltac try_all_once_until_block_ f :=
  lazymatch goal with
  | [ |- try_all_once_block_end_ -> _ ] => intros _
  | [ |- _ ] => intro;
                lazymatch goal with
                | [ H : _ |- _ ] =>
                    generalize (I : try_all_once_block_begin_);
                    intros_until try_all_once_block_end_;
                    try (f H);
                    reverts_until try_all_once_block_begin_;
                    intros _
                end;
                try_all_once_until_block_ f
  end.

Ltac try_all_once f :=
  generalize (I : try_all_once_block_end_);
  reverts;
  try_all_once_until_block_ f.

(* Assert injectivity of constructor equation H. *)
Ltac cnstr_injective H :=
  injection H; clear H; subst_top_all.

Ltac cnstr_injective_ :=
  try_all cnstr_injective.

Ltac use_hypothesis :=
  match reverse goal with
  | [ H : _ |- _ ] => eapply H; clear H
  end.

Tactic Notation "case_eqp"
  := let E := fresh "E" in case E: _ / eqP; subst.

Tactic Notation "case_eqp"
  "on" constr(x) constr(y)
  := let E := fresh "E" in case E: _ / (@eqP _ x y); subst.

Ltac simpl_eq :=
  match goal with
  | [ H  : context [ ?X == ?X ] |- _ ] => rewrite (@eq_refl _ X) in H
  | [ |-   context [ ?X == ?X ]      ] => rewrite (@eq_refl _ X)
  | [ H  : context [ if ?X == ?Y then _ else _ ] |- _ ] => generalize dependent H; case_eqp on X Y; intros; subst
  | [ |-   context [ if ?X == ?Y then _ else _ ]      ] => case_eqp on X Y; intros; subst
  end.

Ltac simpl_cmp :=
  match goal with
  | [ H  : context [ ?X == ?X ] |- _ ] => rewrite (@eq_refl _ X) in H
  | [ |-    context [ ?X == ?X ]     ] => rewrite (@eq_refl _ X)
  | [ H  : context [ if ?X == ?Y then _ else _ ] |- _ ] => generalize dependent H; case_eqp on X Y; intros; subst
  | [ |-    context [ if ?X == ?Y then _ else _ ]     ] => case_eqp on X Y; intros; subst
  | [ H  : context [ if ?F ?X ?Y then _ else _ ] |- _ ] => generalize dependent H; let E := fresh "E" in case E: (F X Y)=> //=
  | [ |-    context [ if ?F ?X ?Y then _ else _ ]     ] => let E := fresh "E" in case E: (F X Y)=> //=
  end.

Ltac remove_trivial_eq := repeat (
  match goal with
  | [ H : ?A = ?A |- _ ] => clear H
  end).

(* Succeed if x is in ls, ls is left-assoc tuple. *)
Ltac in_clist x ls :=
  lazymatch ls with
    | x => idtac
    | (_, x) => idtac
    | (?LS, _) => in_clist x LS
  end.

(* Apply f to elements of ls until one succeeds. *)
Ltac apply_until_clist f ls :=
  lazymatch ls with
    | (?LS, ?X) => f X || apply_until_clist f LS || fail 1
    | _ => f ls
  end.

(* Apply f to elements of ls. *)
Ltac apply_all_clist f ls :=
  lazymatch ls with
    | (?LS, ?X) => f X; apply_all_clist f LS
    | (_, _) => fail 1
    | _ => f ls
  end.

Ltac eapply_group H :=
  match type of H with
  | _ /\ _ => (eapply_group constr:(fst H) || eapply_group constr:(snd H))
  | _ => apply_until_clist ltac:(fun x => eauto x) H
  end.

Ltac simplify_with to_invert :=
  let invert H F :=
    in_clist F to_invert;
    (inversion H; clear H; subst)
  in
  match goal with
  | [ H : ex _ |- _ ] => destruct H
  | [ H : sig _ |- _ ] => destruct H
  | [ H : sigT _ |- _ ] => destruct H
  | [ H : and _ _ |- _ ] => destruct H
  | [ H : existT _ ?T _ = existT _ ?T _ |- _ ] => generalize (inj_pair2 _ _ _ _ _ H); clear H
  | [ H : existT _ _ _ = existT _ _ _ |- _ ] => inversion H; clear H
  | [ H : exist _ ?T _ = exist _ ?T _ |- _ ] => generalize (eq_sig_snd _ _ _ _ _ _ H); clear H
  | [ H : exist _ _ _ = exist _ _ _ |- _ ] => inversion H; clear H
  | [ H : Some _ = Some _ |- _ ] => injection H; clear H
  | [ H : ?F ?X = ?F ?Y |- ?G ] =>
      (assert (X = Y); [ assumption | fail 1 ])
  | [ H : ?F ?X ?U = ?F ?Y ?V |- ?G ] =>
      (assert (X = Y); [ assumption |
                         assert (U = V); [ assumption | fail 1 ] ])
  | [ H : ?F ?X ?U ?R = ?F ?Y ?V ?S |- ?G ] =>
      (assert (X = Y); [ assumption |
                         assert (U = V); [ assumption |
                                           assert (R = S); [ assumption | fail 1 ] ] ])
  | [ H : ?F ?X ?U ?R ?A = ?F ?Y ?V ?S ?B |- ?G ] =>
      (assert (X = Y); [ assumption |
                         assert (U = V); [ assumption |
                                           assert (R = S); [ assumption |
                                                             assert (A = B); [ assumption | fail 1 ] ] ] ])
  | [ H : ?F _   |- _ ] => invert H F
  | [ H : ?F _ _   |- _ ] => invert H F
  | [ H : ?F _ _ _   |- _ ] => invert H F
  | [ H : ?F _ _ _ _   |- _ ] => invert H F
  | [ H : ?F _ _ _ _ _ _ |- _ ] => invert H F
  | [ H : ?F _ _ _ _ _ _ _ |- _ ] => invert H F
  | [ H : ?F _ _ _ _ _ _ _ _ |- _ ] => invert H F
  | [ H : ?F _ _ _ _ _ _ _ _ _ |- _ ] => invert H F
  | [ H : ?F _ _ _ _ _ _ _ _ _ _ |- _ ] => invert H F
  end.

Tactic Notation "simplify"
  := (cnstr_injective_ ||  simplify_with fail).

Tactic Notation "simplify"
   "using" constr(x)
   := (cnstr_injective_ || simplify_with x ).

Ltac rw :=
  match goal with
  | [ H : _ |- _ ] => rewrite H
  end.

Ltac rw_ :=
  match goal with
  | [ H : _ |- _ ] => rewrite -H
  end.

Ltac crw :=
  match goal with
  | [ H : _ |- _ ] => (rewrite H || rewrite -H); clear H
  end.

Ltac crw_ :=
  match goal with
  | [ H : _ |- _ ] => (rewrite -H || rewrite H); clear H
  end.


Ltac rw_by f :=
  match goal with
  | [ H : _ |- _ ] => rewrite H; f
  end.

Ltac rw_by_ f :=
  match goal with
  | [ H : _ |- _ ] => rewrite -H; f
  end.

Ltac crw_by f :=
  match goal with
  | [ H : _ |- _ ] => (rewrite H || rewrite -H); clear H; f
  end.

Ltac crw_by_ f :=
  match goal with
  | [ H : _ |- _ ] => (rewrite -H || rewrite H); clear H; f
  end.

Tactic Notation "rw-"
  := rw_.

Tactic Notation "rw"
  "by" tactic3(t)
  := rw_by t.

Tactic Notation "rw-"
  "by" tactic3(t)
  := rw_by_ t.

Tactic Notation "crw-"
  := crw_.

Tactic Notation "crw"
  "by" tactic3(t)
  := crw_by t.

Tactic Notation "crw-"
  "by" tactic3(t)
  := crw_by_ t.

Tactic Notation "rewriter"
  := repeat (crw_by ltac:(first [ solve [ eauto ] | idtac ])).
Tactic Notation "rewriter"
  "by" tactic3(t)
  := repeat (crw_by t).

Definition inst_marker_predicate_ (T : Type) (x : T) := True.

Ltac inst_ e trace :=
  match type of e with
  | forall x : _, _ =>
      match goal with
      | [ H : _ |- _ ] =>
          inst_ (e H) (trace, H)
      | _ => fail 2
      end
  | _ =>
      match trace with
      | (_, _) =>
          match goal with
          | [ H : inst_marker_predicate_ (trace, _) |- _ ] =>
              fail 1
          | _ =>
              let T := type of e in
              match type of T with
              | Prop =>
                  generalize e; intro;
                  assert (inst_marker_predicate_ (trace, tt)) by constructor
              | _ =>
                  apply_all_clist
                    ltac:(fun X =>
                            match goal with
                            | [ H : inst_marker_predicate_ (_, X) |- _ ] => fail 1
                            | _ => idtac
                            end) trace;
                  let i := fresh "i" in (pose (i := e);
                                         assert (inst_marker_predicate_ (trace, i)) by constructor)
              end
          end
      end
  end.

Ltac inst_clean_ :=
  repeat match goal with
         | [ H : inst_marker_predicate_ _ |- _ ] => clear H
         end.

Ltac inst :=
  try_all_once
    ltac:(fun H =>
            lazymatch type of H with
            | forall _ : _, _ => inst_ H H; inst_clean_
            | ?X => let N := fresh "H" in
                    (given (X) by exact: H)=> N; (try (autounfold in N; inst_ N N; inst_clean_)); clear N
            end).

Global Ltac Tauto.intuition_solver ::= auto with *.

Ltac immediate :=
  simpl in *;
  subst;
  simpl in *;
  try discriminate;
  try contradiction;
  try reflexivity;
  try congruence;
  try lia;
  eauto.

Ltac obvious_max_with max to_invert :=
  simpl in *;
  intuition;
  immediate;
  do max? (simplify using to_invert; intuition; subst);
  immediate.

Ltac obvious_with to_invert :=
  simpl in *;
  intuition;
  immediate;
  repeat (simplify using to_invert; intuition; subst);
  immediate.

Tactic Notation "obvious"
  := obvious_with false.

Tactic Notation "obvious"
  "iter" int_or_var(n)
  := obvious_max_with n false.

Tactic Notation "obvious"
   "using" constr(x)
   := obvious_with x.

Tactic Notation "obvious"
  "iter"  int_or_var(n)
  "using" constr(x)
  := obvious_max_with n x.

Ltac crush_with lemmas to_invert :=
  let inst_ := inst; match lemmas with
                     | false => obvious using to_invert; rewriter
                     | _ => (apply_until_clist ltac:(fun L => inst_ L L; inst_clean_) lemmas);
                            obvious using to_invert;
                            rewriter
                     end
  in
  rewriter; inst_; inst_; obvious using to_invert;
  try (by (exfalso; obvious using to_invert)).

Tactic Notation "crush"
  := crush_with false false.
Tactic Notation "crush"
  "using" constr(x)
  := crush_with false x.
Tactic Notation "crush"
  "on"    constr(y)
  := crush_with y false.
Tactic Notation "crush"
  "using" constr(x)
  "on"    constr(y)
  := crush_with y x.


