(** Whole-cell certificates over an encoded tree.

    This file transcribes three Lean definitions of [verif/lean/MtlxSpec/AlbedoRocqCell.lean]
    for one natural number [code] (the bit-stream tree):
    - [decodeTree] is [decodeRocqTree] (dyadic [m / 2^e] kept as the pair [(m, 2^e)]),
    - [certifiedLeaves] is [certifiedLeaves] over [WitnessUvPartition.leafBoxes 0 1 0 1],
    - [fastCheck] is [rocqFastCheckN] (Nat arithmetic as nonnegative [Z]).
    [codeCert P U fuel code] is the Rocq statement of Lean's [RocqCodeCertificate]: every
    certified leaf satisfies [leafClaim], and the partition sum is at most [U].
    The tree reaches Rocq as a hexadecimal primitive string ([hexZ]), read in linear time. *)

From Stdlib Require Import ZArith List Bool.
From Corelib Require Import PrimString PrimInt63.
From MtlxAlbedo Require Import Cell.
Import ListNotations.
Local Open Scope Z_scope.

(** * The code literal *)

Definition bitZ (v m : PrimInt63.int) (z : Z) : Z :=
  if PrimInt63.eqb (PrimInt63.land v m) 0%uint63 then 0 else z.

Definition hexDigit (c : PrimString.char63) : Z :=
  let v := if PrimInt63.leb c 57%uint63 then PrimInt63.sub c 48%uint63
           else if PrimInt63.leb c 70%uint63 then PrimInt63.sub c 55%uint63
           else PrimInt63.sub c 87%uint63 in
  bitZ v 1%uint63 1 + bitZ v 2%uint63 2 + bitZ v 4%uint63 4 + bitZ v 8%uint63 8.

Fixpoint hexAux (s : PrimString.string) (k : nat) (i : PrimInt63.int) (acc : Z) : Z :=
  match k with
  | O => acc
  | S k => hexAux s k (PrimInt63.add i 1%uint63) (Z.shiftl acc 4 + hexDigit (PrimString.get s i))
  end.

(** The value of a hexadecimal string (digits [0-9a-fA-F], most significant first). *)
Definition hexZ (s : PrimString.string) : Z :=
  hexAux s (Z.to_nat (Uint63.to_Z (PrimString.length s))) 0%uint63 0.

(** * Lean [decodeRocqTree] *)

Inductive wtree :=
  | Wleaf (w : option (bool * (Z * Z)))
  | WsplitU (q : Z * Z) (l r : wtree)
  | WsplitV (q : Z * Z) (l r : wtree).

(** Lean [bitsTake]: the low [w] bits and the rest. *)
Definition bitsTake (n w : Z) : Z * Z := (Z.land n (2 ^ w - 1), Z.shiftr n w).

(** Lean [decodeDyadic]: [mkRat m (2^e)], as the pair [(m, 2^e)]. *)
Definition decodeDyadic (n : Z) : (Z * Z) * Z :=
  let '(e, n) := bitsTake n 7 in
  let '(l, n) := bitsTake n 7 in
  let '(m, n) := bitsTake n l in
  ((m, 2 ^ e), n).

Fixpoint decodeTree (fuel : nat) (n : Z) : wtree * Z :=
  match fuel with
  | O => (Wleaf None, n)
  | S fuel =>
    let '(t, n) := bitsTake n 3 in
    if t =? 0 then (Wleaf None, n)
    else
      let '(q, n) := decodeDyadic n in
      if t =? 1 then (Wleaf (Some (true, q)), n)
      else if t =? 2 then (Wleaf (Some (false, q)), n)
      else
        let '(l, n) := decodeTree fuel n in
        let '(r, n) := decodeTree fuel n in
        ((if t =? 3 then WsplitU q l r else WsplitV q l r), n)
  end.

(** * Lean [WitnessUvPartition.leafBoxes] and [certifiedLeaves] *)

Fixpoint leafBoxes (t : wtree) (a b c d : Z * Z) :
    list (option (bool * (Z * Z)) * (Z * Z) * (Z * Z) * (Z * Z) * (Z * Z)) :=
  match t with
  | Wleaf w => [(w, a, b, c, d)]
  | WsplitU q l r => leafBoxes l a q c d ++ leafBoxes r q b c d
  | WsplitV q l r => leafBoxes l a b c q ++ leafBoxes r a b q d
  end.

Definition certifiedLeaves (t : wtree) : list leaf :=
  flat_map (fun x =>
    match x with
    | (Some (iso, U), a, b, c, d) => [(iso, a, b, c, d, U)]
    | (None, _, _, _, _) => []
    end) (leafBoxes t (0, 1) (1, 1) (0, 1) (1, 1)).

(** * Lean [rocqFastDyadic], [rocqFastSum] and [rocqFastCheckN] *)

Definition fastDyadic (K n : Z) : option (Z * Z) :=
  let '(e, n) := bitsTake n 7 in
  let '(l, n) := bitsTake n 7 in
  let '(m, n) := bitsTake n l in
  if e <=? K then Some (Z.shiftl m (K - e), n) else None.

Definition two32 : Z := 2 ^ 32.

Fixpoint fastSum (isoOk : bool) (fuel : nat) (n a b c d : Z) : option (Z * Z) :=
  match fuel with
  | O => None
  | S fuel =>
    let '(t, n) := bitsTake n 3 in
    if t =? 0 then
      if (a <=? b) && (c <=? d) && (d <=? two32) then Some (Z.shiftl ((b - a) * (d - c)) 64, n)
      else None
    else if (t =? 1) || (t =? 2) then
      match fastDyadic 64 n with
      | None => None
      | Some (u, n) =>
        if (a <=? b) && (c <=? d) && (d <=? two32) && (negb (t =? 1) || (isoOk && (d <? two32)))
        then Some ((b - a) * (d - c) * u, n) else None
      end
    else
      match fastDyadic 32 n with
      | None => None
      | Some (q, n) =>
        if t =? 3 then
          if (a <=? q) && (q <=? b) then
            match fastSum isoOk fuel n a q c d with
            | None => None
            | Some (s, n) =>
              match fastSum isoOk fuel n q b c d with
              | None => None
              | Some (s', n) => Some (s + s', n)
              end
            end
          else None
        else
          if (c <=? q) && (q <=? d) then
            match fastSum isoOk fuel n a b c q with
            | None => None
            | Some (s, n) =>
              match fastSum isoOk fuel n a b q d with
              | None => None
              | Some (s', n) => Some (s + s', n)
              end
            end
          else None
      end
  end.

(** Rational comparisons on pairs with positive denominators. *)
Definition qle (x y : Z * Z) : bool := fst x * snd y <=? fst y * snd x.
Definition qlt (x y : Z * Z) : bool := fst x * snd y <? fst y * snd x.

Definition fastCheck (P : cellNumbers) (U : Z * Z) (fuel : nat) (code : Z) : bool :=
  qlt (0, 1) P.(muLo) && qlt (0, 1) P.(alLo) && qle (0, 1) P.(etaLo) &&
  qle (0, 1) U && qle U (1, 1) &&
  match fastSum (qle P.(muHi) (1, 1)) fuel code 0 two32 0 two32 with
  | None => false
  | Some (s, _) => qle (s, 2 ^ 128) U
  end.

(** * The cell certificate *)

(** The Rocq statement of Lean's [RocqCodeCertificate]. *)
Definition codeCert (P : cellNumbers) (U : Z * Z) (fuel : nat) (code : Z) : Prop :=
  Forall (leafClaimOf P) (certifiedLeaves (fst (decodeTree fuel code))) /\
  fastCheck P U fuel code = true.

Definition codeCheck (P : cellNumbers) (U : Z * Z) (fuel : nat) (code : Z) : bool :=
  fastCheck P U fuel code && cellCheck P (certifiedLeaves (fst (decodeTree fuel code))).

Theorem codeCheck_sound (P : cellNumbers) (U : Z * Z) (fuel : nat) (code : Z) :
  codeCheck P U fuel code = true -> codeCert P U fuel code.
Proof.
  unfold codeCheck, codeCert. intro h. apply andb_prop in h as [h1 h2].
  split; [exact (cellCheck_sound _ _ h2) | exact h1].
Qed.

(** A batch of cell checks run as one [forallb], so one compiled native evaluation serves
    many cells; [batch_member] gives each cell its check back. *)
Lemma batch_member (l : list bool) (b : bool) : forallb (fun x => x) l = true -> In b l -> b = true.
Proof. intros h hb. exact (proj1 (forallb_forall _ l) h b hb). Qed.

(** * Half-map partitions

    The same bit stream as [decodeTree]; a half-map tree has only bounded leaves (tag 1) and
    splits (tags 3, 4). [fastSumH] mirrors Lean's [rocqFastSumH]. *)

Fixpoint fastSumH (fuel : nat) (n a b c d : Z) : option (Z * Z) :=
  match fuel with
  | O => None
  | S fuel =>
    let '(t, n) := bitsTake n 3 in
    if t =? 1 then
      match fastDyadic 64 n with
      | None => None
      | Some (u, n) =>
        if (a <=? b) && (b <=? two32) && (c <=? d) && (d <=? two32) then Some ((b - a) * (d - c) * u, n)
        else None
      end
    else if (t =? 3) || (t =? 4) then
      match fastDyadic 32 n with
      | None => None
      | Some (q, n) =>
        if t =? 3 then
          if (a <=? q) && (q <=? b) then
            match fastSumH fuel n a q c d with
            | None => None
            | Some (s, n) =>
              match fastSumH fuel n q b c d with
              | None => None
              | Some (s', n) => Some (s + s', n)
              end
            end
          else None
        else
          if (c <=? q) && (q <=? d) then
            match fastSumH fuel n a b c q with
            | None => None
            | Some (s, n) =>
              match fastSumH fuel n a b q d with
              | None => None
              | Some (s', n) => Some (s + s', n)
              end
            end
          else None
      end
    else None
  end.

Definition fastCheckH (P : cellNumbers) (U : Z * Z) (fuel : nat) (code : Z) : bool :=
  qlt (0, 1) P.(muLo) && qle P.(muHi) (1, 1) && qlt (0, 1) P.(alLo) && qle (0, 1) P.(etaLo) &&
  qle (0, 1) U && qle U (1, 1) &&
  match fastSumH fuel code 0 two32 0 two32 with
  | None => false
  | Some (s, _) => qle (s, 2 ^ 128) U
  end.

(** * Parameter trees

    A cell's parameter box is split at midpoints in μ (0), α (1) or η (2); each piece carries a
    (u,v) tree ([half = false], [codeCert]) or an (x,y) half-map tree ([half = true]), each with
    its own partition sum at most the installed entry [U]. The Fresnel floor of the cell is kept:
    it bounds the Fresnel factor on every piece. *)

Inductive ptree :=
  | Pleaf (half : bool) (fuel : nat) (code : Z)
  | Psplit (dim : nat) (l r : ptree).

Definition qmid (p q : Z * Z) : Z * Z := (fst p * snd q + fst q * snd p, 2 * (snd p * snd q)).

Definition splitBox (dim : nat) (P : cellNumbers) : cellNumbers * cellNumbers :=
  match dim with
  | O => let m := qmid P.(muLo) P.(muHi) in
    ({| muLo := P.(muLo); muHi := m; alLo := P.(alLo); alHi := P.(alHi); etaLo := P.(etaLo);
        etaHi := P.(etaHi); fresnelFloor := P.(fresnelFloor) |},
     {| muLo := m; muHi := P.(muHi); alLo := P.(alLo); alHi := P.(alHi); etaLo := P.(etaLo);
        etaHi := P.(etaHi); fresnelFloor := P.(fresnelFloor) |})
  | S O => let m := qmid P.(alLo) P.(alHi) in
    ({| muLo := P.(muLo); muHi := P.(muHi); alLo := P.(alLo); alHi := m; etaLo := P.(etaLo);
        etaHi := P.(etaHi); fresnelFloor := P.(fresnelFloor) |},
     {| muLo := P.(muLo); muHi := P.(muHi); alLo := m; alHi := P.(alHi); etaLo := P.(etaLo);
        etaHi := P.(etaHi); fresnelFloor := P.(fresnelFloor) |})
  | _ => let m := qmid P.(etaLo) P.(etaHi) in
    ({| muLo := P.(muLo); muHi := P.(muHi); alLo := P.(alLo); alHi := P.(alHi); etaLo := P.(etaLo);
        etaHi := m; fresnelFloor := P.(fresnelFloor) |},
     {| muLo := P.(muLo); muHi := P.(muHi); alLo := P.(alLo); alHi := P.(alHi); etaLo := m;
        etaHi := P.(etaHi); fresnelFloor := P.(fresnelFloor) |})
  end.

Fixpoint paramLeaves (t : ptree) (P : cellNumbers) : list (cellNumbers * bool * nat * Z) :=
  match t with
  | Pleaf half fuel code => [(P, half, fuel, code)]
  | Psplit dim l r => let '(P1, P2) := splitBox dim P in paramLeaves l P1 ++ paramLeaves r P2
  end.

Definition paramLeafCert (U : Z * Z) (x : cellNumbers * bool * nat * Z) : Prop :=
  let '(P, half, fuel, code) := x in
  if half then
    Forall (leafClaimHOf P) (certifiedLeaves (fst (decodeTree fuel code))) /\
    fastCheckH P U fuel code = true
  else codeCert P U fuel code.

(** The Rocq statement of Lean's [RocqParamCertificate]. *)
Definition paramCert (P : cellNumbers) (U : Z * Z) (t : ptree) : Prop :=
  Forall (paramLeafCert U) (paramLeaves t P).

Definition paramLeafCheck (U : Z * Z) (x : cellNumbers * bool * nat * Z) : bool :=
  let '(P, half, fuel, code) := x in
  if half then fastCheckH P U fuel code && cellCheckH P (certifiedLeaves (fst (decodeTree fuel code)))
  else codeCheck P U fuel code.

Definition paramCheck (P : cellNumbers) (U : Z * Z) (t : ptree) : bool :=
  forallb (paramLeafCheck U) (paramLeaves t P).

Theorem paramCheck_sound (P : cellNumbers) (U : Z * Z) (t : ptree) :
  paramCheck P U t = true -> paramCert P U t.
Proof.
  unfold paramCheck, paramCert. intro h. apply Forall_forall. intros x hx.
  pose proof (proj1 (forallb_forall _ _) h x hx) as hl.
  destruct x as [[[P' half] fuel] code]. unfold paramLeafCheck in hl. unfold paramLeafCert.
  destruct half.
  - apply andb_prop in hl as [h1 h2]. split; [exact (cellCheckH_sound _ _ h2) | exact h1].
  - exact (codeCheck_sound _ _ _ _ hl).
Qed.
