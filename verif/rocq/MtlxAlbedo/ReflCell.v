(** LightBSDF reflection leaves: the same checks as [Cell.v] and [Code.v] with the Schlick
    program [schlickProg] in place of the dielectric Fresnel program and the zero program in place
    of the transmission mask, so a leaf bounds [F R] with [F = f0 + (1 - f0)(1 - v.h)^5]; the
    eta slot of the parameter box holds [f0]. Mirrors Lean
    [MtlxSpec/Extension/LightBsdfRocq.lean]. *)

From Stdlib Require Import ZArith Reals Lra List Uint63.
From Interval Require Import Interval.Float_full_primfloat.
From Interval Require Import Real.Xreal.
From MtlxAlbedo Require Import Prog Leaf Programs ReflPrograms Cell Code.
Import ListNotations.

Definition schlickRel := Eval vm_compute in relProg schlickProg.
Definition zeroRel := Eval vm_compute in relProg zeroProg.
Lemma schlickRel_eq : schlickRel = relProg schlickProg. Proof. vm_compute. reflexivity. Qed.
Lemma zeroRel_eq : zeroRel = relProg zeroProg. Proof. vm_compute. reflexivity. Qed.

Definition leafClaimS (iso : bool) (muLo muHi alLo alHi etaLo etaHi fl a b c d U : Z * Z) : Prop :=
  forall mu al eta u v : R,
    (qR muLo <= mu)%R -> (mu <= qR muHi)%R -> (qR alLo <= al)%R -> (al <= qR alHi)%R ->
    (qR etaLo <= eta)%R -> (eta <= qR etaHi)%R -> (qR a <= u)%R -> (u <= qR b)%R ->
    (qR c <= v)%R -> (v <= qR d)%R ->
    let st := rstage half0Root half1Root half2Root mu al eta (rrun halfProg (renv6 mu al eta u v)) in
    let F := rget (rrun schlickProg st) schlickRoot in
    let Rf := if iso then rget (rrun isoRProg st) isoRRoot else rget (rrun anisoRProg st) anisoRRoot in
    let T := if iso then rget (rrun zeroProg st) zeroRoot else rget (rrun zeroProg st) zeroRoot in
    (qR fl <= F)%R -> (0 <= F)%R -> (F <= 1)%R -> (0 <= Rf)%R -> (Rf <= 1)%R ->
    (0 <= T)%R -> (T <= 1)%R -> (F * Rf + (1 - F) * T <= qR U)%R.


Definition leafClaimSOf (P : cellNumbers) (l : leaf) : Prop :=
  let '(iso, a, b, c, d, U) := l in
  leafClaimS iso P.(muLo) P.(muHi) P.(alLo) P.(alHi) P.(etaLo) P.(etaHi) P.(fresnelFloor) a b c d U.


Definition leafCheckSI (ci : I.type * I.type * I.type * I.type) (l : leaf) : bool :=
  let '(fl, mu, al, eta) := ci in
  let '(iso, a, b, c, d, U) := l in
  leafOk half0Root half1Root half2Root schlickRoot
    (if iso then isoRRoot else anisoRRoot) (if iso then zeroRoot else zeroRoot)
    halfRel schlickRel (if iso then isoRRel else anisoRRel) (if iso then zeroRel else zeroRel)
    fl mu al eta (hullQ a b) (hullQ c d) (fst U) (snd U).

Definition leafCheckS (P : cellNumbers) (l : leaf) : bool := leafCheckSI (cellI P) l.

(** The check of a cell: the parameter intervals are computed once (call-by-value VM). *)
Definition cellCheckS (P : cellNumbers) (ls : list leaf) : bool :=
  let ci := cellI P in forallb (leafCheckSI ci) ls.


Theorem leafCheckS_sound (P : cellNumbers) (l : leaf) : leafCheckS P l = true -> leafClaimSOf P l.
Proof.
  destruct l as [[[[[iso a] b] c] d] U]. unfold leafCheckS, leafCheckSI, cellI, leafClaimSOf, leafClaimS, hullQ, qR. cbv beta iota.
  intros hok mu al eta u v h1 h2 h3 h4 h5 h6 h7 h8 h9 h10. intros hfl hF0 hF1 hR0 hR1 hT0 hT1.
  pose proof (atLeastI_sound _ _ _ hfl) as cfl.
  destruct iso.
  - exact (leafOk_sound halfProg schlickProg isoRProg zeroProg _ _ _ _ _ _ halfRel schlickRel isoRRel zeroRel
      _ _ _ _ _ _ _ _ mu al eta u v halfRel_eq schlickRel_eq isoRRel_eq zeroRel_eq hok
      (hullI_sound _ _ _ _ _ h1 h2) (hullI_sound _ _ _ _ _ h3 h4) (hullI_sound _ _ _ _ _ h5 h6)
      (hullI_sound _ _ _ _ _ h7 h8) (hullI_sound _ _ _ _ _ h9 h10) cfl (conj hF0 hF1) (conj hR0 hR1)
      (conj hT0 hT1)).
  - exact (leafOk_sound halfProg schlickProg anisoRProg zeroProg _ _ _ _ _ _ halfRel schlickRel anisoRRel zeroRel
      _ _ _ _ _ _ _ _ mu al eta u v halfRel_eq schlickRel_eq anisoRRel_eq zeroRel_eq hok
      (hullI_sound _ _ _ _ _ h1 h2) (hullI_sound _ _ _ _ _ h3 h4) (hullI_sound _ _ _ _ _ h5 h6)
      (hullI_sound _ _ _ _ _ h7 h8) (hullI_sound _ _ _ _ _ h9 h10) cfl (conj hF0 hF1) (conj hR0 hR1)
      (conj hT0 hT1)).
Qed.

Theorem cellCheckS_sound (P : cellNumbers) (ls : list leaf) :
  cellCheckS P ls = true -> Forall (leafClaimSOf P) ls.
Proof.
  intro h. change (forallb (leafCheckS P) ls = true) in h. apply Forall_forall. intros l hl.
  apply leafCheckS_sound. exact (proj1 (forallb_forall _ _) h l hl).
Qed.


(** * Cell and parameter-tree certificates (the (u,v) map only) *)

Definition codeCertS (P : cellNumbers) (U : Z * Z) (fuel : nat) (code : Z) : Prop :=
  Forall (leafClaimSOf P) (certifiedLeaves (fst (decodeTree fuel code))) /\
  fastCheck P U fuel code = true.

Definition codeCheckS (P : cellNumbers) (U : Z * Z) (fuel : nat) (code : Z) : bool :=
  fastCheck P U fuel code && cellCheckS P (certifiedLeaves (fst (decodeTree fuel code))).

Theorem codeCheckS_sound (P : cellNumbers) (U : Z * Z) (fuel : nat) (code : Z) :
  codeCheckS P U fuel code = true -> codeCertS P U fuel code.
Proof.
  unfold codeCheckS, codeCertS. intro h. apply andb_prop in h as [h1 h2].
  split; [exact (cellCheckS_sound _ _ h2) | exact h1].
Qed.

Definition paramLeafCertS (U : Z * Z) (x : cellNumbers * bool * nat * Z) : Prop :=
  let '(P, half, fuel, code) := x in half = false /\ codeCertS P U fuel code.

(** The Rocq statement of Lean's [RocqReflParamCertificate]. *)
Definition paramCertS (P : cellNumbers) (U : Z * Z) (t : ptree) : Prop :=
  Forall (paramLeafCertS U) (paramLeaves t P).

Definition paramLeafCheckS (U : Z * Z) (x : cellNumbers * bool * nat * Z) : bool :=
  let '(P, half, fuel, code) := x in negb half && codeCheckS P U fuel code.

Definition paramCheckS (P : cellNumbers) (U : Z * Z) (t : ptree) : bool :=
  forallb (paramLeafCheckS U) (paramLeaves t P).

Theorem paramCheckS_sound (P : cellNumbers) (U : Z * Z) (t : ptree) :
  paramCheckS P U t = true -> paramCertS P U t.
Proof.
  unfold paramCheckS, paramCertS. intro h. apply Forall_forall. intros x hx.
  pose proof (proj1 (forallb_forall _ _) h x hx) as hl.
  destruct x as [[[P' half] fuel] code]. unfold paramLeafCheckS in hl. unfold paramLeafCertS.
  apply andb_prop in hl as [h1 h2]. split.
  - destruct half; [discriminate | reflexivity].
  - exact (codeCheckS_sound _ _ _ _ h2).
Qed.
