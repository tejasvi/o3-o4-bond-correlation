/-
G2S4a.CertS2a (post-freeze; cert stage S2 for cert_of_verdict, part a;. lam5Frob restated: its
column loop through the generic limb-sum column G2S4a.LimbCol.zaCol, the rest as named pieces of the core's text (the column
intervals l5z, the Taylor columns l5Ts, the rank-4 model column l5F, the symmetric-half sum l5sacc, the accumulated sums l5acc,
the rank-one sums l5Fh, the Collatz remainder l5Rn, the powers of h l5hp). lam5Frob_fst: lam5Frob's first component is l5bound
(both sides normalized by the loop-to-fold simp set; no evaluation).
-/
import G2S4a.L53a
import G2S4a.LimbCol
import G2Num.CertStmts5c

set_option autoImplicit false

namespace G2S4a.Cert

open G2Num.PilotF5c

theorem ite_pure_id {β : Type} (c : Prop) [Decidable c] (x y : β) :
    (if c then (pure x : Id β) else pure y) = pure (if c then x else y) := by
  split <;> rfl

theorem ite_yield {β : Type} (c : Prop) [Decidable c] (x y : β) :
    (if c then ForInStep.yield x else ForInStep.yield y) = ForInStep.yield (if c then x else y) := by
  split <;> rfl

theorem acc7g_eq : G2S4a.LimbCol.acc7g = acc7 := by
  funext A b q2 q1 q0 neg R
  rfl

/-- the limb data of an array of limb factors (order o = index in the array) -/
def lfOf (A : Array FacM) : G2S4a.LimbCol.LFam :=
  ⟨fun o e => (A[o]!).c1[e]!, fun o e => (A[o]!).c0[e]!, fun o e => (A[o]!).neg[e]!, fun o e => (A[o]!).ca[e]!,
    fun o e => (A[o]!).r[e]!⟩

/-- the transposed limb factors of PT (orders 0-2) -/
def l5A1 (cf : Cfg) (PT : OpFam) : Array FacM := (Array.range 3).map (fun k => toFacM (transposeF (PT.A1[0]!)[k]! cf.nS))
def l5A2 (cf : Cfg) (PT : OpFam) : Array FacM := (Array.range 3).map (fun j => toFacM (transposeF (PT.A2[0]!)[j]! cf.nH))
def l5JK : Array (Nat × Nat) := #[(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]

/-- the za array of column s -/
def l5za (cf : Cfg) (PT : OpFam) (s : ℕ) : Array ℕ :=
  G2S4a.LimbCol.zaCol (lfOf (l5A1 cf PT)) (lfOf (l5A2 cf PT)) (l5A1 cf PT)[0]!.indptr (l5A1 cf PT)[0]!.indices
    (l5A2 cf PT)[0]!.indptr (l5A2 cf PT)[0]!.indices l5JK 6 cf.nS s

/-- the column intervals z q of a za array (the core's text) -/
def l5z (za : Array Nat) (len q : Nat) : IVec := Id.run do
  let mut lo : Array Int := Array.mkEmpty len
  let mut hi : Array Int := Array.mkEmpty len
  for i0 in [0:len] do
    let b := (q * len + i0) * 7
    let C : Int := ((za[b]! * B52 + za[b + 1]! * B26 + za[b + 2]! : Nat) : Int) -
      ((za[b + 3]! * B52 + za[b + 4]! * B26 + za[b + 5]! : Nat) : Int)
    let R : Int := (za[b + 6]! : Int)
    lo := lo.push (fdP (C - R))
    hi := hi.push (cdP (C + R))
  return ⟨lo, hi⟩

/-- the three Taylor columns of column s (the core's text) -/
def l5Ts (cf : Cfg) (PT : OpFam) (s : Nat) : Array IVec :=
  let m := cf.nS
  let len := m - s
  let za := l5za cf PT s
  let Y0 := l5z za len 0
  let Y1 := (l5z za len 1).add (l5z za len 2)
  let Y2 := ((IVec.divN 2 (l5z za len 3)).add (l5z za len 4)).add (IVec.divN 2 (l5z za len 5))
  let ds (l : Nat) : Int × Int := (PT.Dr[l]!.lo[s]!, PT.Dr[l]!.hi[s]!)
  let d2 := ds 2
  let d2h : Int × Int := (fdiv d2.1 2, cdiv d2.2 2)
  let W0 := svP Y0 (ds 0)
  let W1 := (svP Y1 (ds 0)).add (svP Y0 (ds 1))
  let W2 := ((svP Y2 (ds 0)).add (svP Y1 (ds 1))).add (svP Y0 d2h)
  let Dl0 := sliceV PT.Dl[0]! s m
  let Dl1 := sliceV PT.Dl[1]! s m
  let Dl2h := IVec.divN 2 (sliceV PT.Dl[2]! s m)
  #[dmul Dl0 W0, (dmul Dl1 W0).add (dmul Dl0 W1), ((dmul Dl2h W0).add (dmul Dl1 W1)).add (dmul Dl0 W2)]

/-- the rank-4 model column of column s, order nn, scale 3P (the core's text) -/
def l5F (V : Array (Array (Array Int))) (Cf : Array (Array Int)) (len s nn : Nat) : Array Int := Id.run do
  let mut F : Array Int := Array.replicate len 0
  for kk in [0:4] do
    for b in [0:nn + 1] do
      if b ≤ 2 then
        let mut beta : Int := 0
        for a in [0:3] do
          if a + b ≤ nn && nn - a - b ≤ 2 then
            beta := beta + (Cf[kk]!)[a]! * ((V[kk]!)[nn - a - b]!)[s]!
        if beta != 0 then
          let vb := (V[kk]!)[b]!
          for i0 in [0:len] do
            F := F.set! i0 (F[i0]! + beta * vb[s + i0]!)
  return F

/-- the symmetric-half square sum of a column (the core's text) -/
def l5sacc (T : IVec) (F : Array Int) (len : Nat) : Nat := Id.run do
  let mut sacc : Nat := 0
  for i0 in [0:len] do
    let lo := T.lo[i0]! * (SP * SP) - F[i0]!
    let hi := T.hi[i0]! * (SP * SP) - F[i0]!
    let mg := max lo.natAbs hi.natAbs
    sacc := sacc + (if i0 == 0 then mg * mg else 2 * (mg * mg))
  return sacc

/-- the accumulated square sums of the orders 0-2 -/
def l5acc (cf : Cfg) (PT : OpFam) (V : Array (Array (Array Int))) (Cf : Array (Array Int)) : Array Nat :=
  (List.range' 0 cf.nS).foldl (fun acc s => (List.range' 0 3).foldl (fun acc nn =>
    acc.set! nn (acc[nn]! + l5sacc (l5Ts cf PT s)[nn]! (l5F V Cf (cf.nS - s) s nn) (cf.nS - s))) acc) #[0, 0, 0]

/-- the positive vector of the Collatz bound -/
def l5u (V : Array (Array (Array Int))) : Array Int :=
  ((V[0]!)[0]!).map (fun x => (x.natAbs : Int) + ((V[0]!)[0]!).foldl (fun a x => max a (x.natAbs : Int)) 0 / 1000 + 1)

/-- the Collatz remainder bound (the core's text) -/
def l5Rn (cf : Cfg) (BL : OpFam) (V : Array (Array (Array Int))) : Int := Id.run do
  let ra := (((applyK BL ⟨(l5u V).map (fun x => -x), l5u V⟩ #[.S] #[3]).1[0]!)[0]!).absMax
  let mut Rn : Int := 0
  for i in [0:cf.nS] do
    Rn := max Rn (cdiv (ra[i]! * SQ) (6 * (l5u V)[i]!))
  return Rn

/-- the rank-one remainder sums (the core's text) -/
def l5Fh (V : Array (Array (Array Int))) (Cf : Array (Array Int)) : Array Int :=
  (Array.range 7).map (fun nn => Id.run do
    let mut s : Int := 0
    for kk in [0:4] do
      for a in [0:3] do
        for b in [0:3] do
          if a + b ≤ nn && nn - a - b ≤ 2 then
            s := s + umul (umul ((((Cf[kk]!)[a]!).natAbs : Int) * SQP)
              ((V.map (fun vk => vk.map (fun x => normUpQ (IVec.ofPoint x))))[kk]!)[b]!)
              ((V.map (fun vk => vk.map (fun x => normUpQ (IVec.ofPoint x))))[kk]!)[nn - a - b]!
    return s)

/-- the powers of h (the core's text) -/
def l5hp (c : Ctx) : Array Int := (Array.range 7).foldl (fun (acc : Array Int) _ => acc.push (umul acc[acc.size - 1]! c.h)) #[SQ]

/-- lam5Frob's bound from its pieces -/
def l5bound (cf : Cfg) (c : Ctx) (PT BL : OpFam) (V : Array (Array (Array Int))) (Cf : Array (Array Int)) : Int :=
  (Array.range 3).foldl (fun a nn => a + umul (l5hp c)[nn]!
      ((l5acc cf PT V Cf).map (fun a => (ceilSqrt (a * 2 ^ (2 * (Q - 3 * P))) : Int)))[nn]!) 0 +
    (Array.range 4).foldl (fun a i => a + umul (l5hp c)[i + 3]! (l5Fh V Cf)[i + 3]!) 0 + umul (l5hp c)[3]! (l5Rn cf BL V)

set_option maxHeartbeats 4000000 in
/-- ★ lam5Frob's first component is l5bound -/
theorem lam5Frob_fst (cf : Cfg) (c : Ctx) (PT BL : OpFam) (V : Array (Array (Array Int))) (Cf : Array (Array Int)) :
    (lam5Frob cf c PT BL V Cf).1 = l5bound cf c PT BL V Cf := by
  simp only [lam5Frob, l5bound, l5acc, l5sacc, l5F, l5Ts, l5z, l5za, l5A1, l5A2, l5JK, lfOf, l5u, l5Rn, l5Fh, l5hp,
    G2S4a.LimbCol.zaCol, G2S4a.LimbCol.e1Body, G2S4a.LimbCol.e2Body, G2S4a.LimbCol.qStep, G2S4a.LimbCol.ents, acc7g_eq,
    Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, tsub_zero, add_tsub_cancel_right, Nat.div_one,
    G2S4a.L53.ite_pure_yield, ite_pure_id, ite_yield, List.forIn_pure_yield_eq_foldl, pure_bind, bind_pure, Id.run,
    Prod.mk.eta, bind_pure_comp, map_pure, Array.mkEmpty_eq]
  rfl

end G2S4a.Cert
