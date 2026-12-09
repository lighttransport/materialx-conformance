(** Cell checks: every leaf of a cell satisfies [leafClaim], the statement Lean's
    [MtlxSpec.Certified.RocqLeafClaim] takes as its hypothesis (same programs, same numbers). *)

From Stdlib Require Import ZArith Reals Lra List Uint63.
From Interval Require Import Interval.Float_full_primfloat.
From Interval Require Import Real.Xreal.
From MtlxAlbedo Require Import Prog Leaf Programs.
Import ListNotations.

(** A rational [n/d] as a pair. *)
Definition qR (q : Z * Z) : R := (IZR (fst q) / IZR (snd q))%R.

Definition leafClaim (iso : bool) (muLo muHi alLo alHi etaLo etaHi fl a b c d U : Z * Z) : Prop :=
  forall mu al eta u v : R,
    (qR muLo <= mu)%R -> (mu <= qR muHi)%R -> (qR alLo <= al)%R -> (al <= qR alHi)%R ->
    (qR etaLo <= eta)%R -> (eta <= qR etaHi)%R -> (qR a <= u)%R -> (u <= qR b)%R ->
    (qR c <= v)%R -> (v <= qR d)%R ->
    let st := rstage half0Root half1Root half2Root mu al eta (rrun halfProg (renv6 mu al eta u v)) in
    let F := rget (rrun fresnelProg st) fresnelRoot in
    let Rf := if iso then rget (rrun isoRProg st) isoRRoot else rget (rrun anisoRProg st) anisoRRoot in
    let T := if iso then rget (rrun isoTProg st) isoTRoot else rget (rrun anisoTProg st) anisoTRoot in
    (qR fl <= F)%R -> (0 <= F)%R -> (F <= 1)%R -> (0 <= Rf)%R -> (Rf <= 1)%R ->
    (0 <= T)%R -> (T <= 1)%R -> (F * Rf + (1 - F) * T <= qR U)%R.

Record cellNumbers := { muLo : Z * Z; muHi : Z * Z; alLo : Z * Z; alHi : Z * Z;
  etaLo : Z * Z; etaHi : Z * Z; fresnelFloor : Z * Z }.

(** A certified leaf: (iso, a, b, c, d, U). *)
Definition leaf := (bool * (Z * Z) * (Z * Z) * (Z * Z) * (Z * Z) * (Z * Z))%type.

(** A leaf written with machine-integer literals, which Rocq parses much faster than [Z]
    numerals; the generator keeps every number below [2^62]. *)
Definition mkLeaf (iso : bool) (a1 a2 b1 b2 c1 c2 d1 d2 u1 u2 : int) : leaf :=
  (iso, (Uint63.to_Z a1, Uint63.to_Z a2), (Uint63.to_Z b1, Uint63.to_Z b2),
   (Uint63.to_Z c1, Uint63.to_Z c2), (Uint63.to_Z d1, Uint63.to_Z d2),
   (Uint63.to_Z u1, Uint63.to_Z u2)).

Definition leafClaimOf (P : cellNumbers) (l : leaf) : Prop :=
  let '(iso, a, b, c, d, U) := l in
  leafClaim iso P.(muLo) P.(muHi) P.(alLo) P.(alHi) P.(etaLo) P.(etaHi) P.(fresnelFloor) a b c d U.

Definition hullQ (p q : Z * Z) : I.type := hullI (fst p) (snd p) (fst q) (snd q).

(** The programs with relative operand indices, computed once. *)
Definition halfRel := Eval vm_compute in relProg halfProg.
Definition fresnelRel := Eval vm_compute in relProg fresnelProg.
Definition isoRRel := Eval vm_compute in relProg isoRProg.
Definition isoTRel := Eval vm_compute in relProg isoTProg.
Definition anisoRRel := Eval vm_compute in relProg anisoRProg.
Definition anisoTRel := Eval vm_compute in relProg anisoTProg.
Lemma halfRel_eq : halfRel = relProg halfProg. Proof. vm_compute. reflexivity. Qed.
Lemma fresnelRel_eq : fresnelRel = relProg fresnelProg. Proof. vm_compute. reflexivity. Qed.
Lemma isoRRel_eq : isoRRel = relProg isoRProg. Proof. vm_compute. reflexivity. Qed.
Lemma isoTRel_eq : isoTRel = relProg isoTProg. Proof. vm_compute. reflexivity. Qed.
Lemma anisoRRel_eq : anisoRRel = relProg anisoRProg. Proof. vm_compute. reflexivity. Qed.
Lemma anisoTRel_eq : anisoTRel = relProg anisoTProg. Proof. vm_compute. reflexivity. Qed.

(** The cell's parameter intervals: Fresnel floor, μ, α, η. *)
Definition cellI (P : cellNumbers) : I.type * I.type * I.type * I.type :=
  (atLeastI (fst P.(fresnelFloor)) (snd P.(fresnelFloor)), hullQ P.(muLo) P.(muHi),
   hullQ P.(alLo) P.(alHi), hullQ P.(etaLo) P.(etaHi)).

Definition leafCheckI (ci : I.type * I.type * I.type * I.type) (l : leaf) : bool :=
  let '(fl, mu, al, eta) := ci in
  let '(iso, a, b, c, d, U) := l in
  leafOk half0Root half1Root half2Root fresnelRoot
    (if iso then isoRRoot else anisoRRoot) (if iso then isoTRoot else anisoTRoot)
    halfRel fresnelRel (if iso then isoRRel else anisoRRel) (if iso then isoTRel else anisoTRel)
    fl mu al eta (hullQ a b) (hullQ c d) (fst U) (snd U).

Definition leafCheck (P : cellNumbers) (l : leaf) : bool := leafCheckI (cellI P) l.

(** The check of a cell: the parameter intervals are computed once (call-by-value VM). *)
Definition cellCheck (P : cellNumbers) (ls : list leaf) : bool :=
  let ci := cellI P in forallb (leafCheckI ci) ls.

(** The interval upper bound of a leaf's value, for the generator. *)
Definition leafUpper (P : cellNumbers) (l : leaf) : I.F.type :=
  let '(iso, a, b, c, d, _) := l in
  let '(fl, mu, al, eta) := cellI P in
  I.upper (leafValue half0Root half1Root half2Root fresnelRoot
    (if iso then isoRRoot else anisoRRoot) (if iso then isoTRoot else anisoTRoot)
    halfRel fresnelRel (if iso then isoRRel else anisoRRel) (if iso then isoTRel else anisoTRel)
    fl mu al eta (hullQ a b) (hullQ c d)).

Theorem leafCheck_sound (P : cellNumbers) (l : leaf) : leafCheck P l = true -> leafClaimOf P l.
Proof.
  destruct l as [[[[[iso a] b] c] d] U]. unfold leafCheck, leafCheckI, cellI, leafClaimOf, leafClaim, hullQ, qR. cbv beta iota.
  intros hok mu al eta u v h1 h2 h3 h4 h5 h6 h7 h8 h9 h10. intros hfl hF0 hF1 hR0 hR1 hT0 hT1.
  pose proof (atLeastI_sound _ _ _ hfl) as cfl.
  destruct iso.
  - exact (leafOk_sound halfProg fresnelProg isoRProg isoTProg _ _ _ _ _ _ halfRel fresnelRel isoRRel isoTRel
      _ _ _ _ _ _ _ _ mu al eta u v halfRel_eq fresnelRel_eq isoRRel_eq isoTRel_eq hok
      (hullI_sound _ _ _ _ _ h1 h2) (hullI_sound _ _ _ _ _ h3 h4) (hullI_sound _ _ _ _ _ h5 h6)
      (hullI_sound _ _ _ _ _ h7 h8) (hullI_sound _ _ _ _ _ h9 h10) cfl (conj hF0 hF1) (conj hR0 hR1)
      (conj hT0 hT1)).
  - exact (leafOk_sound halfProg fresnelProg anisoRProg anisoTProg _ _ _ _ _ _ halfRel fresnelRel anisoRRel anisoTRel
      _ _ _ _ _ _ _ _ mu al eta u v halfRel_eq fresnelRel_eq anisoRRel_eq anisoTRel_eq hok
      (hullI_sound _ _ _ _ _ h1 h2) (hullI_sound _ _ _ _ _ h3 h4) (hullI_sound _ _ _ _ _ h5 h6)
      (hullI_sound _ _ _ _ _ h7 h8) (hullI_sound _ _ _ _ _ h9 h10) cfl (conj hF0 hF1) (conj hR0 hR1)
      (conj hT0 hT1)).
Qed.

Theorem cellCheck_sound (P : cellNumbers) (ls : list leaf) :
  cellCheck P ls = true -> Forall (leafClaimOf P) ls.
Proof.
  intro h. change (forallb (leafCheck P) ls = true) in h. apply Forall_forall. intros l hl.
  apply leafCheck_sound. exact (proj1 (forallb_forall _ _) h l hl).
Qed.

(** * Half-map leaves ([LeafH.v]) *)

From MtlxAlbedo Require Import LeafH.

(** The Rocq statement of Lean's [RocqHalfLeafClaim]: on the (x,y) box, for all parameters in the
    box, [W (F R + (1 - F) T) <= U] with the half-map program's weight [W] and half vector. *)
Definition leafClaimH (muLo muHi alLo alHi etaLo etaHi fl a b c d U : Z * Z) : Prop :=
  forall mu al eta x y : R,
    (qR muLo <= mu)%R -> (mu <= qR muHi)%R -> (qR alLo <= al)%R -> (al <= qR alHi)%R ->
    (qR etaLo <= eta)%R -> (eta <= qR etaHi)%R -> (qR a <= x)%R -> (x <= qR b)%R ->
    (qR c <= y)%R -> (y <= qR d)%R ->
    let g := rrun hmapProg (renv8 mu al eta x y) in
    let W := rget g hmapWRoot in
    let st := rstage hmap0Root hmap1Root hmap2Root mu al eta g in
    let F := rget (rrun fresnelProg st) fresnelRoot in
    let Rf := rget (rrun isoRProg st) isoRRoot in
    let T := rget (rrun isoTProg st) isoTRoot in
    (qR fl <= F)%R -> (0 <= F)%R -> (F <= 1)%R -> (0 <= Rf)%R -> (Rf <= 1)%R ->
    (0 <= T)%R -> (T <= 1)%R -> (0 <= W)%R -> (W * (F * Rf + (1 - F) * T) <= qR U)%R.

Definition leafClaimHOf (P : cellNumbers) (l : leaf) : Prop :=
  let '(_, a, b, c, d, U) := l in
  leafClaimH P.(muLo) P.(muHi) P.(alLo) P.(alHi) P.(etaLo) P.(etaHi) P.(fresnelFloor) a b c d U.

Definition hmapRel := Eval vm_compute in relProg hmapProg.
Lemma hmapRel_eq : hmapRel = relProg hmapProg. Proof. vm_compute. reflexivity. Qed.

Definition leafCheckHI (ci : I.type * I.type * I.type * I.type) (l : leaf) : bool :=
  let '(fl, mu, al, eta) := ci in
  let '(_, a, b, c, d, U) := l in
  leafOkH hmap0Root hmap1Root hmap2Root hmapWRoot fresnelRoot isoRRoot isoTRoot
    hmapRel fresnelRel isoRRel isoTRel fl mu al eta (hullQ a b) (hullQ c d) (fst U) (snd U).

Definition cellCheckH (P : cellNumbers) (ls : list leaf) : bool :=
  let ci := cellI P in forallb (leafCheckHI ci) ls.

Definition leafUpperH (P : cellNumbers) (l : leaf) : I.F.type :=
  let '(_, a, b, c, d, _) := l in
  let '(fl, mu, al, eta) := cellI P in
  I.upper (leafValueH hmap0Root hmap1Root hmap2Root hmapWRoot fresnelRoot isoRRoot isoTRoot
    hmapRel fresnelRel isoRRel isoTRel fl mu al eta (hullQ a b) (hullQ c d)).

Theorem leafCheckH_sound (P : cellNumbers) (l : leaf) :
  leafCheckHI (cellI P) l = true -> leafClaimHOf P l.
Proof.
  destruct l as [[[[[iso a] b] c] d] U]. unfold leafCheckHI, cellI, leafClaimHOf, leafClaimH, hullQ, qR. cbv beta iota.
  intros hok mu al eta x y h1 h2 h3 h4 h5 h6 h7 h8 h9 h10. intros hfl hF0 hF1 hR0 hR1 hT0 hT1 hW.
  pose proof (atLeastI_sound _ _ _ hfl) as cfl.
  exact (leafOkH_sound hmapProg fresnelProg isoRProg isoTProg _ _ _ _ _ _ _ hmapRel fresnelRel isoRRel isoTRel
      _ _ _ _ _ _ _ _ mu al eta x y hmapRel_eq fresnelRel_eq isoRRel_eq isoTRel_eq hok
      (hullI_sound _ _ _ _ _ h1 h2) (hullI_sound _ _ _ _ _ h3 h4) (hullI_sound _ _ _ _ _ h5 h6)
      (hullI_sound _ _ _ _ _ h7 h8) (hullI_sound _ _ _ _ _ h9 h10) cfl (conj hF0 hF1) (conj hR0 hR1)
      (conj hT0 hT1) hW).
Qed.

Theorem cellCheckH_sound (P : cellNumbers) (ls : list leaf) :
  cellCheckH P ls = true -> Forall (leafClaimHOf P) ls.
Proof.
  intro h. apply Forall_forall. intros l hl.
  apply leafCheckH_sound. exact (proj1 (forallb_forall _ _) h l hl).
Qed.
