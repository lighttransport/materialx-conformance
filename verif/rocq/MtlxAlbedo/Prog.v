(** Straight-line programs over reals and their interval evaluation.

    A program is the node list of a Lean [MtlxSpec.Certified.Expr] DAG in children-first order
    ([scripts/export-albedo-programs.lean] writes it); node [k] refers to earlier nodes by index.
    [rrun] is the real semantics, total like Lean's [Expr.real]: [/ 0 = 0], [sqrt] of a negative
    number is [0]. [run] evaluates the same program with CoqInterval's primitive-float intervals;
    [run_sound] states that every interval contains the corresponding real value. *)

From Stdlib Require Import ZArith Reals Lra List.
From Interval Require Import Interval.Float_full_primfloat.
From Interval Require Import Real.Xreal.
Import ListNotations.

Module I := PrimFloatIntervalFull.

Definition prec := I.F.PtoP 53.

Inductive op :=
  | Ovar (n : nat) | Olit (n d : Z) | Oneg (a : nat) | Oadd (a b : nat) | Osub (a b : nat)
  | Omul (a b : nat) | Osq (a : nat) | Oinv (a : nat) | Odiv (a b : nat) | Osqrt (a : nat)
  | Ononneg (a : nat) | Osel (c a b : nat).

(** Node [n] of a result list stored newest first. *)
Definition rget (r : list R) (n : nat) : R := nth (length r - 1 - n) r 0%R.

Definition rstep (env : nat -> R) (r : list R) (o : op) : list R :=
  (match o with
   | Ovar n => env n
   | Olit n d => (IZR n / IZR d)%R
   | Oneg a => (- rget r a)%R
   | Oadd a b => (rget r a + rget r b)%R
   | Osub a b => (rget r a - rget r b)%R
   | Omul a b => (rget r a * rget r b)%R
   | Osq a => (rget r a * rget r a)%R
   | Oinv a => (/ rget r a)%R
   | Odiv a b => (rget r a / rget r b)%R
   | Osqrt a => sqrt (rget r a)
   | Ononneg a => Rmax 0 (rget r a)
   | Osel c a b => if Rle_dec (rget r c) 0 then rget r a else rget r b
   end) :: r.

Definition rrun (p : list op) (env : nat -> R) : list R := fold_left (rstep env) p [].

(** Interval evaluation. *)
Definition get (r : list I.type) (n : nat) : I.type := nth (length r - 1 - n) r Float.Inan.

Definition qI (n d : Z) : I.type := I.div prec (I.fromZ prec n) (I.fromZ prec d).
Definition posI : I.type := I.bnd I.F.zero I.F.nan.

Definition nonnegI (x : I.type) : I.type :=
  match I.sign_large x with
  | Xgt => x
  | Xlt | Xeq => I.zero
  | Xund => I.join (I.meet x posI) I.zero
  end.

Definition selI (c a b : I.type) : I.type :=
  match I.sign_large c with
  | Xlt | Xeq => a
  | _ => match I.sign_strict c with Xgt => b | _ => I.join a b end
  end.

Definition step (env : nat -> I.type) (r : list I.type) (o : op) : list I.type :=
  (match o with
   | Ovar n => env n
   | Olit n d => qI n d
   | Oneg a => I.neg (get r a)
   | Oadd a b => I.add prec (get r a) (get r b)
   | Osub a b => I.sub prec (get r a) (get r b)
   | Omul a b => I.mul prec (get r a) (get r b)
   | Osq a => I.sqr prec (get r a)
   | Oinv a => I.inv prec (get r a)
   | Odiv a b => I.div prec (get r a) (get r b)
   | Osqrt a => I.sqrt prec (get r a)
   | Ononneg a => nonnegI (get r a)
   | Osel c a b => selI (get r c) (get r a) (get r b)
   end) :: r.

Definition run (p : list op) (env : nat -> I.type) : list I.type := fold_left (step env) p [].

(** * Soundness *)

Definition C (X : I.type) (x : R) : Prop := Interval.contains (I.convert X) (Xreal x).

Lemma contains_Xnan_all (X : I.type) (x : R) :
  Interval.contains (I.convert X) Xnan -> C X x.
Proof. unfold C. destruct (I.convert X); simpl; tauto. Qed.

Lemma C_Inan (x : R) : C Float.Inan x.
Proof. unfold C. simpl. exact I. Qed.

Lemma nth_pair (iv : list I.type) (rv : list R) (k : nat) :
  Forall2 C iv rv -> C (nth k iv Float.Inan) (nth k rv 0%R).
Proof.
  intro h. revert k. induction h as [|X x iv rv hX h ih]; intro k.
  - destruct k; apply C_Inan.
  - destruct k; simpl; auto.
Qed.

Lemma get_sound (iv : list I.type) (rv : list R) (n : nat) :
  Forall2 C iv rv -> C (get iv n) (rget rv n).
Proof.
  intro h. unfold get, rget. rewrite (Forall2_length h). now apply nth_pair.
Qed.

Lemma qI_sound (n d : Z) : C (qI n d) (IZR n / IZR d).
Proof.
  unfold C, qI.
  generalize (I.div_correct prec _ _ _ _ (I.fromZ_correct prec n) (I.fromZ_correct prec d)).
  simpl. unfold Xdiv'. destruct (is_zero (IZR d)); intro h.
  - now apply contains_Xnan_all.
  - exact h.
Qed.

Lemma posI_sound (x : R) : (0 <= x)%R -> C posI x.
Proof.
  intro hx. unfold C, posI.
  rewrite I.bnd_correct.
  - rewrite I.F.zero_correct, I.F'.nan_correct. simpl. split; [exact hx | exact I].
  - apply I.valid_lb_real. now rewrite I.F.zero_correct.
  - apply I.valid_ub_nan.
Qed.

Lemma zero_sound : C I.zero 0.
Proof. unfold C. rewrite I.zero_correct. simpl. split; apply Rle_refl. Qed.

Lemma nonnegI_sound (X : I.type) (x : R) : C X x -> C (nonnegI X) (Rmax 0 x).
Proof.
  intro hx. unfold nonnegI.
  generalize (I.sign_large_correct X). destruct (I.sign_large X); intro hs.
  - specialize (hs _ hx). injection hs as hs. subst x. rewrite Rmax_left by lra. apply zero_sound.
  - destruct (hs _ hx) as [_ hle]. simpl in hle. rewrite Rmax_left by lra. apply zero_sound.
  - destruct (hs _ hx) as [_ hge]. simpl in hge. rewrite Rmax_right by lra. exact hx.
  - destruct (Rle_dec 0 x) as [h0|h0].
    + rewrite Rmax_right by lra. apply I.join_correct. left.
      apply I.meet_correct; [exact hx | now apply posI_sound].
    + rewrite Rmax_left by lra. apply I.join_correct. right. apply zero_sound.
Qed.

Lemma selI_sound (Cc A B : I.type) (c a b : R) :
  C Cc c -> C A a -> C B b -> C (selI Cc A B) (if Rle_dec c 0 then a else b).
Proof.
  intros hc ha hb. unfold selI.
  generalize (I.sign_large_correct Cc). destruct (I.sign_large Cc); intro hs.
  - specialize (hs _ hc). injection hs as hs. destruct (Rle_dec c 0); [exact ha | lra].
  - destruct (hs _ hc) as [_ hle]. simpl in hle. destruct (Rle_dec c 0); [exact ha | lra].
  - generalize (I.sign_strict_correct Cc). destruct (I.sign_strict Cc); intro ht;
      try (destruct (Rle_dec c 0); apply I.join_correct; [left; exact ha | right; exact hb]).
    destruct (ht _ hc) as [_ hgt]. simpl in hgt. destruct (Rle_dec c 0); [lra | exact hb].
  - generalize (I.sign_strict_correct Cc). destruct (I.sign_strict Cc); intro ht;
      try (destruct (Rle_dec c 0); apply I.join_correct; [left; exact ha | right; exact hb]).
    destruct (ht _ hc) as [_ hgt]. simpl in hgt. destruct (Rle_dec c 0); [lra | exact hb].
Qed.

Lemma step_sound (env : nat -> I.type) (renv : nat -> R) (iv : list I.type) (rv : list R) (o : op) :
  (forall n, C (env n) (renv n)) -> Forall2 C iv rv ->
  Forall2 C (step env iv o) (rstep renv rv o).
Proof.
  intros he h. unfold step, rstep. constructor; [|exact h].
  pose proof (get_sound iv rv) as g.
  destruct o; unfold C in *.
  - apply he.
  - apply qI_sound.
  - exact (I.neg_correct _ _ (g a h)).
  - exact (I.add_correct prec _ _ _ _ (g a h) (g b h)).
  - exact (I.sub_correct prec _ _ _ _ (g a h) (g b h)).
  - exact (I.mul_correct prec _ _ _ _ (g a h) (g b h)).
  - generalize (I.sqr_correct prec _ _ (g a h)). simpl. unfold Rsqr. intro hi; exact hi.
  - generalize (I.inv_correct prec _ _ (g a h)). simpl. unfold Xinv'.
    destruct (is_zero (rget rv a)); intro hi; [now apply contains_Xnan_all | exact hi].
  - generalize (I.div_correct prec _ _ _ _ (g a h) (g b h)). simpl. unfold Xdiv'.
    destruct (is_zero (rget rv b)); intro hi; [now apply contains_Xnan_all | exact hi].
  - exact (I.sqrt_correct prec _ _ (g a h)).
  - exact (nonnegI_sound _ _ (g a h)).
  - exact (selI_sound _ _ _ _ _ _ (g c h) (g a h) (g b h)).
Qed.

Theorem run_sound (p : list op) (env : nat -> I.type) (renv : nat -> R) :
  (forall n, C (env n) (renv n)) -> forall k, C (get (run p env) k) (rget (rrun p renv) k).
Proof.
  intros he k. apply get_sound. unfold run, rrun.
  assert (H : forall iv rv, Forall2 C iv rv ->
    Forall2 C (fold_left (step env) p iv) (fold_left (rstep renv) p rv)).
  { induction p as [|o p ih]; intros iv rv h; simpl; [exact h|].
    apply ih. now apply step_sound. }
  apply H. constructor.
Qed.

(** * Relative-index evaluation

    [get r n] walks [length r] and [nth] in unary [nat]. [relProg] rewrites each operand index
    as its distance back from the current node, so [runR] reads it with a short [nth].
    [run_relProg] shows both evaluations agree; the cell checks precompute [relProg] once. *)
Definition getR (r : list I.type) (d : nat) : I.type := nth d r Float.Inan.

Definition toRel (k : nat) (o : op) : op :=
  let f n := (k - 1 - n)%nat in
  match o with
  | Ovar n => Ovar n
  | Olit n d => Olit n d
  | Oneg a => Oneg (f a)
  | Oadd a b => Oadd (f a) (f b)
  | Osub a b => Osub (f a) (f b)
  | Omul a b => Omul (f a) (f b)
  | Osq a => Osq (f a)
  | Oinv a => Oinv (f a)
  | Odiv a b => Odiv (f a) (f b)
  | Osqrt a => Osqrt (f a)
  | Ononneg a => Ononneg (f a)
  | Osel c a b => Osel (f c) (f a) (f b)
  end.

Fixpoint relAux (k : nat) (p : list op) : list op :=
  match p with
  | [] => []
  | o :: p => toRel k o :: relAux (S k) p
  end.

Definition relProg (p : list op) : list op := relAux 0 p.

Definition stepR (env : nat -> I.type) (r : list I.type) (o : op) : list I.type :=
  (match o with
   | Ovar n => env n
   | Olit n d => qI n d
   | Oneg a => I.neg (getR r a)
   | Oadd a b => I.add prec (getR r a) (getR r b)
   | Osub a b => I.sub prec (getR r a) (getR r b)
   | Omul a b => I.mul prec (getR r a) (getR r b)
   | Osq a => I.sqr prec (getR r a)
   | Oinv a => I.inv prec (getR r a)
   | Odiv a b => I.div prec (getR r a) (getR r b)
   | Osqrt a => I.sqrt prec (getR r a)
   | Ononneg a => nonnegI (getR r a)
   | Osel c a b => selI (getR r c) (getR r a) (getR r b)
   end) :: r.

Definition runR (p : list op) (env : nat -> I.type) : list I.type := fold_left (stepR env) p [].

Lemma step_toRel (env : nat -> I.type) (r : list I.type) (o : op) :
  stepR env r (toRel (length r) o) = step env r o.
Proof. destruct o; reflexivity. Qed.

Lemma run_relProg (p : list op) (env : nat -> I.type) : runR (relProg p) env = run p env.
Proof.
  unfold runR, run, relProg.
  assert (H : forall acc, fold_left (stepR env) (relAux (length acc) p) acc = fold_left (step env) p acc).
  { induction p as [|o p ih]; intro acc; simpl; [reflexivity|].
    rewrite step_toRel. exact (ih (step env acc o)). }
  exact (H []).
Qed.
