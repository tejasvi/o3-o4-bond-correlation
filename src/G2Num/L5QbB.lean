/-
G2Num.L5QbB (kernel-only; L5.4 for core 5c, model 4, Qb and RQb, part B): the core's Qb, RQb and the tail flags of ok by evaluation
(rfl) at model 4. Every auxiliary copies the core's text with the model as a parameter (both branches kept), so that the kernel
compares the terms structurally: a version with the model-4 branch only made the kernel unfold umul inside the loop body (deep
recursion). The model-4 simplifications of the auxiliaries are separate small lemmas.
-/
import G2Num.L5TruncR

namespace G2Num.L5

open G2Num.PilotF5c

/-- the finite admissible sums s0, s1 of truncConsts (the core's loop, verbatim) -/
def s01Of (model : Nat) (cf : Cfg) (ks : Array SI) (Jl : SI) : Int × Int := Id.run do
  let L := cf.LL
  let ku := (Array.range (cf.ME + 1)).map (fun l => ks[l]!.hi)
  let Wu := (Array.range (cf.ME + 1)).map (fun (l : Nat) => (SI.smulN ((l + 1 : Nat) : Int) ks[l]!).hi)
  let rbu := (Array.range (cf.ME + 1)).map (fun (l : Nat) => (SI.ofInt (l : Int) / Jl + SI.one).hi)
  let Fg := G2Num.SixJ.factTable (3 * cf.ME + 2)
  let mut s0 : Int := 0
  let mut s1 : Int := 0
  for t in [0:cf.ME + 1] do
    for h in [0:cf.ME + 1] do
      for b in [0:cf.ME + 1] do
        if admB t h b && max (max t h) b > L then
          let b2 := if model == 3 then
              let g2 := G2Num.SixJ.three0SqQ Fg t h b
              let gq : Int := (((2 * t + 1) * (2 * h + 1) * (2 * b + 1) * g2.1 * 2 ^ Q + g2.2 - 1) / g2.2 : Nat)
              umul (umul (umul (umul (umul (umul ku[t]! ku[t]!) ku[t]!) ku[h]!) (umul (umul ku[b]! ku[b]!) ku[b]!)) gq) SQ
            else umul (umul (umul (umul Wu[t]! Wu[h]!) Wu[b]!) (umul ku[t]! ku[t]!)) (umul ku[b]! ku[b]!)
          let rw := umul rbu[t]! rbu[t]! + umul rbu[h]! rbu[h]! + umul rbu[b]! rbu[b]!
          s0 := s0 + b2
          s1 := s1 + umul rw b2
  return (s0, s1)

/-- the sums with a geometric tail (the core's sumsx) -/
def sumsxC (cf : Cfg) (wf : Nat → SI) (q : SI) : (SI × SI) × Bool :=
  let lo := (Array.range (cf.ME + 1)).foldl (fun acc l => acc + wf l) SI.zero
  let (tl, okq) := gtail ((Array.range (cf.AEX - cf.ME)).map (fun i => wf (cf.ME + 1 + i))) q
  ((lo, tl), okq)

def krxM (model : Nat) (cf : Cfg) (Ja : SI) : SI :=
  if model == 3 then Ja / SI.ofInt (2 * cf.AEX + 2) else Ja / SI.ofInt (2 * cf.AEX + 3)
def m2xM (model : Nat) (cf : Cfg) : SI :=
  if model == 3 then SI.ofInt (2 * cf.AEX + 3) / SI.ofInt (2 * cf.AEX + 1) else SI.ofInt (cf.AEX + 2) / SI.ofInt (cf.AEX + 1)
def rqxC (cf : Cfg) : SI := SI.ofInt (cf.AEX + 1) / SI.ofInt cf.AEX * (SI.ofInt (cf.AEX + 1) / SI.ofInt cf.AEX)
def rrxC (Jl : SI) (l : Nat) : SI := let v := SI.ofInt l / Jl + 1; v * v
def multM (model : Nat) (l : Nat) : Int := if model == 3 then (2 * l + 1 : Nat) else (l + 1 : Nat)
def k3M (model : Nat) (ks : Array SI) (l : Nat) : SI := SI.smulN (multM model l) (ks[l]! * ks[l]! * ks[l]!)
def k1M (model : Nat) (ks : Array SI) (l : Nat) : SI := SI.smulN (multM model l) ks[l]!

def FxM (model : Nat) (cf : Cfg) (ks : Array SI) (Ja : SI) : (SI × SI) × Bool :=
  sumsxC cf (k3M model ks) (m2xM model cf * krxM model cf Ja * krxM model cf Ja * krxM model cf Ja)
def FrxM (model : Nat) (cf : Cfg) (ks : Array SI) (Ja Jl : SI) : (SI × SI) × Bool :=
  sumsxC cf (fun l => rrxC Jl l * k3M model ks l)
    (rqxC cf * m2xM model cf * krxM model cf Ja * krxM model cf Ja * krxM model cf Ja)
def GxM (model : Nat) (cf : Cfg) (ks : Array SI) (Ja : SI) : (SI × SI) × Bool :=
  sumsxC cf (k1M model ks) (m2xM model cf * krxM model cf Ja)
def GrxM (model : Nat) (cf : Cfg) (ks : Array SI) (Ja Jl : SI) : (SI × SI) × Bool :=
  sumsxC cf (fun l => rrxC Jl l * k1M model ks l) (rqxC cf * m2xM model cf * krxM model cf Ja)

theorem tc_Qb4 (cf : Cfg) (ks : Array SI) (BI : BTab) (Ja Jl : SI) :
    (truncConsts 4 cf ks BI Ja Jl).Qb =
      (SI.sqrt (SI.pt (s01Of 4 cf ks Jl).1 + region (FxM 4 cf ks Ja).1 (GxM 4 cf ks Ja).1 (FxM 4 cf ks Ja).1)).hi := rfl

theorem tc_RQb4 (cf : Cfg) (ks : Array SI) (BI : BTab) (Ja Jl : SI) :
    (truncConsts 4 cf ks BI Ja Jl).RQb =
      (SI.sqrt (SI.pt (s01Of 4 cf ks Jl).2 + SI.smulN 2 (region (FrxM 4 cf ks Ja Jl).1 (GxM 4 cf ks Ja).1 (FxM 4 cf ks Ja).1) +
        region (FxM 4 cf ks Ja).1 (GrxM 4 cf ks Ja Jl).1 (FxM 4 cf ks Ja).1)).hi := rfl

/-- the four tail ratios -/
def qFM (cf : Cfg) (Ja : SI) : SI := m2xM 4 cf * krxM 4 cf Ja * krxM 4 cf Ja * krxM 4 cf Ja
def qFrM (cf : Cfg) (Ja : SI) : SI := rqxC cf * m2xM 4 cf * krxM 4 cf Ja * krxM 4 cf Ja * krxM 4 cf Ja
def qGM (cf : Cfg) (Ja : SI) : SI := m2xM 4 cf * krxM 4 cf Ja
def qGrM (cf : Cfg) (Ja : SI) : SI := rqxC cf * m2xM 4 cf * krxM 4 cf Ja

set_option exponentiation.threshold 1024 in
/-- the flags of the k3 sums (Fx, Frx) at model 4 -/
theorem tc_ok4_flagsF (cf : Cfg) (ks : Array SI) (BI : BTab) (Ja Jl : SI) (h : (truncConsts 4 cf ks BI Ja Jl).ok = true) :
    decide ((qFM cf Ja).hi < SQ) = true ∧ decide ((qFrM cf Ja).hi < SQ) = true := by
  have h1 := (Bool.and_eq_true _ _).mp h
  have h2 := (Bool.and_eq_true _ _).mp h1.1
  have h3 := (Bool.and_eq_true _ _).mp h2.1
  have h4 := (Bool.and_eq_true _ _).mp h3.1
  exact ⟨h4.1, h4.2⟩

set_option maxRecDepth 20000 in
set_option exponentiation.threshold 1024 in
/-- the flags of the k1 sums (Gx, Grx) at model 4 -/
theorem tc_ok4_flagsG (cf : Cfg) (ks : Array SI) (BI : BTab) (Ja Jl : SI) (h : (truncConsts 4 cf ks BI Ja Jl).ok = true) :
    decide ((qGM cf Ja).hi < SQ) = true ∧ decide ((qGrM cf Ja).hi < SQ) = true := by
  have h1 := (Bool.and_eq_true _ _).mp h
  have h2 := (Bool.and_eq_true _ _).mp h1.1
  have h3 := (Bool.and_eq_true _ _).mp h2.1
  have h5 := (Bool.and_eq_true _ _).mp h3.2
  exact ⟨h5.1, h5.2⟩

end G2Num.L5
