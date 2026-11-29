/-
G2Num.M0d_Def5 (generated from PilotFullCore5dB and PilotFullCore5d): X_fun5 : X = fun args => body
(rfl, function level) and X_def args : X args = body (from X_fun5 by rw, not an rfl lemma) for the non-recursive, match-free
definitions of core 5d parts B and C. Used by rw in M0, so the kernel never unfolds X against a projection-headed body.
-/
import G2Num.PilotFullCore5d

set_option autoImplicit false

namespace G2Num.M0d

open G2Num.PilotF5c G2Num.PilotF5d

theorem mkDT5_fun5 : mkDT5 = fun (e0 : R0) (lab : Array Nat) =>
    let B0 := e0.B0
    let BI := e0.BI
    let c := e0.c
    let hq := hQ5 e0.iv
    let d0 := ivecOfSI (lab.map (fun l => B0.r[l]!))
    let d1 := ivecOfSI (lab.map (fun l => B0.r1[l]!))
    let d2 := ivecOfSI (lab.map (fun l => B0.r2[l]!.divN 2))
    let d3 := ivecOfSI (lab.map (fun l => BI.r3[l]!.divN 6))
    let rad := zipI (fun x y => cdQ (x * hq + y * c.H2)) d1.absMax d2.absMax
    ⟨d0, d1, d2, d3, ⟨zipI (· - ·) d0.lo rad, zipI (· + ·) d0.hi rad⟩⟩
  := rfl

theorem mkDT5_def (e0 : R0) (lab : Array Nat) : mkDT5 e0 lab = (
    let B0 := e0.B0
    let BI := e0.BI
    let c := e0.c
    let hq := hQ5 e0.iv
    let d0 := ivecOfSI (lab.map (fun l => B0.r[l]!))
    let d1 := ivecOfSI (lab.map (fun l => B0.r1[l]!))
    let d2 := ivecOfSI (lab.map (fun l => B0.r2[l]!.divN 2))
    let d3 := ivecOfSI (lab.map (fun l => BI.r3[l]!.divN 6))
    let rad := zipI (fun x y => cdQ (x * hq + y * c.H2)) d1.absMax d2.absMax
    ⟨d0, d1, d2, d3, ⟨zipI (· - ·) d0.lo rad, zipI (· + ·) d0.hi rad⟩⟩
  ) := by rw [mkDT5_fun5]

theorem gS5_fun5 : gS5 = fun (e0 : R0) (x y z : Nat) =>
    if e0.iv.model == 3 then (let g := G2Num.SixJ.gFacP (G2Num.SixJ.factTable (3 * e0.cf.LL + 2)) Q x y z; ⟨g.1, g.2⟩) else SI.one
  := rfl

theorem gS5_def (e0 : R0) (x y z : Nat) : gS5 e0 x y z = (
    if e0.iv.model == 3 then (let g := G2Num.SixJ.gFacP (G2Num.SixJ.factTable (3 * e0.cf.LL + 2)) Q x y z; ⟨g.1, g.2⟩) else SI.one
  ) := by rw [gS5_fun5]

theorem rbm5_fun5 : rbm5 = fun (e0 : R0) (x : Array SI) (s : Nat) =>
    (SI.smulN 3 x[e0.st.t[s]!]! + x[e0.st.h[s]!]! + SI.smulN 3 x[e0.st.b[s]!]!).divN 2
  := rfl

theorem rbm5_def (e0 : R0) (x : Array SI) (s : Nat) : rbm5 e0 x s = (
    (SI.smulN 3 x[e0.st.t[s]!]! + x[e0.st.h[s]!]! + SI.smulN 3 x[e0.st.b[s]!]!).divN 2
  ) := by rw [rbm5_fun5]

theorem bvals5_fun5 : bvals5 = fun (e0 : R0) (swl : Array SI) =>
  (Array.range e0.cf.nS).map (fun s =>
    let st := e0.st
    let B0 := e0.B0
    let BI := e0.BI
    let hq := hQ5 e0.iv
    let kb := e0.kb
    let t := st.t[s]!
    let b := st.b[s]!
    let b0 := swl[t]! * swl[st.h[s]!]! * swl[b]! * B0.k[t]! * B0.k[b]! * gS5 e0 t st.h[s]! b
    let rr0 := rbm5 e0 B0.r s - kb
    let rb1 := rbm5 e0 B0.r1 s
    let rrI := rbm5 e0 BI.r s - kb
    let rb1I := rbm5 e0 BI.r1 s
    let rb2I := rbm5 e0 BI.r2 s
    let eh := cdQ (hq * SI.mag rrI)
    let bIt : SI := ⟨(SI.pt b0.lo * expPt (-eh)).lo, (SI.pt b0.hi * expPt eh).hi⟩
    let b3 := bIt * (rrI * rrI * rrI + SI.smulN 3 (rrI * rb1I) + rb2I)
    #[b0, b0 * rr0, (b0 * (rr0 * rr0 + rb1)).divN 2, b3.divN 6])
  := rfl

theorem bvals5_def (e0 : R0) (swl : Array SI) : bvals5 e0 swl = (
  (Array.range e0.cf.nS).map (fun s =>
    let st := e0.st
    let B0 := e0.B0
    let BI := e0.BI
    let hq := hQ5 e0.iv
    let kb := e0.kb
    let t := st.t[s]!
    let b := st.b[s]!
    let b0 := swl[t]! * swl[st.h[s]!]! * swl[b]! * B0.k[t]! * B0.k[b]! * gS5 e0 t st.h[s]! b
    let rr0 := rbm5 e0 B0.r s - kb
    let rb1 := rbm5 e0 B0.r1 s
    let rrI := rbm5 e0 BI.r s - kb
    let rb1I := rbm5 e0 BI.r1 s
    let rb2I := rbm5 e0 BI.r2 s
    let eh := cdQ (hq * SI.mag rrI)
    let bIt : SI := ⟨(SI.pt b0.lo * expPt (-eh)).lo, (SI.pt b0.hi * expPt eh).hi⟩
    let b3 := bIt * (rrI * rrI * rrI + SI.smulN 3 (rrI * rb1I) + rb2I)
    #[b0, b0 * rr0, (b0 * (rr0 * rr0 + rb1)).divN 2, b3.divN 6])
  ) := by rw [bvals5_fun5]

theorem rhoPow5_fun5 : rhoPow5 = fun (rho : Int) (k : Nat) => (Array.range k).foldl (fun a _ => umul a rho) SQ := rfl

theorem rhoPow5_def (rho : Int) (k : Nat) : rhoPow5 rho k = ((Array.range k).foldl (fun a _ => umul a rho) SQ) := by rw [rhoPow5_fun5]

theorem qpoly5_fun5 : qpoly5 = fun (c : Ctx) (nn : TM) =>
    if !(TM.rangeNZ c nn) then none else
    let iv' := TM.inv c nn
    let q : TM := ⟨SI.pt (TM.mid iv'.a0), SI.pt (TM.mid iv'.a1), SI.pt (TM.mid iv'.a2), SI.zero⟩
    if TM.lower c q > 0 then some q else none
  := rfl

theorem qpoly5_def (c : Ctx) (nn : TM) : qpoly5 c nn = (
    if !(TM.rangeNZ c nn) then none else
    let iv' := TM.inv c nn
    let q : TM := ⟨SI.pt (TM.mid iv'.a0), SI.pt (TM.mid iv'.a1), SI.pt (TM.mid iv'.a2), SI.zero⟩
    if TM.lower c q > 0 then some q else none
  ) := by rw [qpoly5_fun5]

theorem cls5_fun5 : cls5 = fun (e : R5) (s : ItSt5) =>
    ((List.range' 0 3).flatMap (fun tau => (List.range' 0 (II + 2)).map (fun i =>
        (tau, i, s.1[i]!, vdm e.c e.rt[tau]! s.1[i]!))) ++
      [((3 : Nat), (1 : Nat)), (4, 2)].flatMap (fun vk => (List.range' 1 (II + 1)).map (fun j =>
        (vk.1, j, s.1[j]!, vsmul e.c s.2.1[j]! ((s.2.2.2[j - 1]!)[vk.2]!))))).toArray
  := rfl

theorem cls5_def (e : R5) (s : ItSt5) : cls5 e s = (
    ((List.range' 0 3).flatMap (fun tau => (List.range' 0 (II + 2)).map (fun i =>
        (tau, i, s.1[i]!, vdm e.c e.rt[tau]! s.1[i]!))) ++
      [((3 : Nat), (1 : Nat)), (4, 2)].flatMap (fun vk => (List.range' 1 (II + 1)).map (fun j =>
        (vk.1, j, s.1[j]!, vsmul e.c s.2.1[j]! ((s.2.2.2[j - 1]!)[vk.2]!))))).toArray
  ) := by rw [cls5_fun5]

theorem data05_fun5 : data05 = fun (e : R5) (s : ItSt5) => (cls5 e s).mapM (classData5 e s) := rfl

theorem data05_def (e : R5) (s : ItSt5) : data05 e s = ((cls5 e s).mapM (classData5 e s)) := by rw [data05_fun5]

theorem eps05_fun5 : eps05 = fun (data : Array CData) => data.foldl (fun a d => if d.pos == 0 then max a d.neps else a) 0 := rfl

theorem eps05_def (data : Array CData) : eps05 data = (data.foldl (fun a d => if d.pos == 0 then max a d.neps else a) 0) := by rw [eps05_fun5]

theorem bx5_fun5 : bx5 = fun (e : R5) (s : ItSt5) (j : Nat) =>
    let c := e.c
    let cxl := TM.lower c (vdot c e.phi0 s.1[j]!) - umul (umul sq2C5 (thetaF e.p 0)) (vnorm c s.1[j]!)
    if cxl > 0 then (SI.pt (umul (beta e.ct (vrange c s.1[j]!).absMax) e.sc) / SI.pt cxl).hi else SI.BIG
  := rfl

theorem bx5_def (e : R5) (s : ItSt5) (j : Nat) : bx5 e s j = (
    let c := e.c
    let cxl := TM.lower c (vdot c e.phi0 s.1[j]!) - umul (umul sq2C5 (thetaF e.p 0)) (vnorm c s.1[j]!)
    if cxl > 0 then (SI.pt (umul (beta e.ct (vrange c s.1[j]!).absMax) e.sc) / SI.pt cxl).hi else SI.BIG
  ) := by rw [bx5_fun5]

theorem r21P5_fun5 : r21P5 = fun (r21 : Int) (k : Nat) => (Array.range k).foldl (fun a _ => umul a r21) SQ := rfl

theorem r21P5_def (r21 : Int) (k : Nat) : r21P5 r21 k = ((Array.range k).foldl (fun a _ => umul a r21) SQ) := by rw [r21P5_fun5]

theorem geo5_fun5 : geo5 = fun (f : R6) (i : Nat) =>
    (SI.smulN 2 (SI.one + SI.pt f.eps0f) * SI.pt (r21P5 (r215 f.p.p) i) * SI.pt f.eps0f / SI.pt f.dene + SI.pt f.p.thtr0).hi
  := rfl

theorem geo5_def (f : R6) (i : Nat) : geo5 f i = (
    (SI.smulN 2 (SI.one + SI.pt f.eps0f) * SI.pt (r21P5 (r215 f.p.p) i) * SI.pt f.eps0f / SI.pt f.dene + SI.pt f.p.thtr0).hi
  ) := by rw [geo5_fun5]

theorem ve5_fun5 : ve5 = fun (f : R6) => SI.one - SI.pt (thetaF f.p.p 0) - SI.pt f.eps0f := rfl

theorem ve5_def (f : R6) : ve5 f = (SI.one - SI.pt (thetaF f.p.p 0) - SI.pt f.eps0f) := by rw [ve5_fun5]

theorem yvf5_fun5 : yvf5 = fun (f : R6) => SQ + geo5 f 0 + umul sq2C5 (thetaF f.p.p 0) := rfl

theorem yvf5_def (f : R6) : yvf5 f = (SQ + geo5 f 0 + umul sq2C5 (thetaF f.p.p 0)) := by rw [yvf5_fun5]

theorem dAl5_fun5 : dAl5 = fun (f : R6) => SI.one + SI.pt (umul (umul sq2C5 (thetaF f.p.p 0)) (yvf5 f)) := rfl

theorem dAl5_def (f : R6) : dAl5 f = (SI.one + SI.pt (umul (umul sq2C5 (thetaF f.p.p 0)) (yvf5 f))) := by rw [dAl5_fun5]

theorem truncClassOk5_fun5 : truncClassOk5 = fun (f : R6) =>
    decide (f.p.u0b > 0) && decide (2 * (f.kap0 - f.trel) > SQ) && decide (f.kap0 > 0) &&
      decide ((ve5 f).lo > 0) && decide (2 * f.dene > SQ) && decide ((SI.one - SI.pt (thTrF f.p.p 0)).lo > 0)
  := rfl

theorem truncClassOk5_def (f : R6) : truncClassOk5 f = (
    decide (f.p.u0b > 0) && decide (2 * (f.kap0 - f.trel) > SQ) && decide (f.kap0 > 0) &&
      decide ((ve5 f).lo > 0) && decide (2 * f.dene > SQ) && decide ((SI.one - SI.pt (thTrF f.p.p 0)).lo > 0)
  ) := by rw [truncClassOk5_fun5]

theorem data15_fun5 : data15 = fun (f : R6) => f.data.map (fun d => { d with neps := min d.neps (geo5 f d.pos) }) := rfl

theorem data15_def (f : R6) : data15 f = (f.data.map (fun d => { d with neps := min d.neps (geo5 f d.pos) })) := by rw [data15_fun5]

theorem nfzh5_fun5 : nfzh5 = fun (f : R6) => umul f.RdY (SQ + f.yv0 + f.dy) + umul (umul f.p.Rq f.yv0) f.dy := rfl

theorem nfzh5_def (f : R6) : nfzh5 f = (umul f.RdY (SQ + f.yv0 + f.dy) + umul (umul f.p.Rq f.yv0) f.dy) := by rw [nfzh5_fun5]

theorem tfzh5_fun5 : tfzh5 = fun (f : R6) => min (nfzh5 f) (umul (umul f.dy f.p.Rq) (SQ + geo5 f 0 + f.dy + f.yv0)) := rfl

theorem tfzh5_def (f : R6) : tfzh5 f = (min (nfzh5 f) (umul (umul f.dy f.p.Rq) (SQ + geo5 f 0 + f.dy + f.yv0))) := by rw [tfzh5_fun5]

theorem vertNormOk5_fun5 : vertNormOk5 = fun (f : R6) => decide ((dAl5 f).lo > 0) && decide (f.am > 0) && decide (f.alo > 0) := rfl

theorem vertNormOk5_def (f : R6) : vertNormOk5 f = (decide ((dAl5 f).lo > 0) && decide (f.am > 0) && decide (f.alo > 0)) := by rw [vertNormOk5_fun5]

theorem nfzv5_fun5 : nfzv5 = fun (f : R6) =>
    let L1n := umul f.p.lhi0 f.yv0
    let LEn := umul f.p.lhi0 f.yv0
    let eabs := umul f.p.Tqa f.yv0
    let Ai := SI.pt f.alo
    let Mi := SI.pt f.am
    let D1 := SI.pt f.d1
    let DE := SI.pt f.dE
    (DE / Mi + SI.pt LEn * D1 / Ai / Mi + DE * (SI.pt L1n + D1) / Mi / Mi + SI.pt eabs * D1 / Mi / Mi
      + SI.pt eabs * SI.pt L1n * D1 * (SI.smulN 2 Ai + D1) / Ai / Ai / Mi / Mi).hi
  := rfl

theorem nfzv5_def (f : R6) : nfzv5 f = (
    let L1n := umul f.p.lhi0 f.yv0
    let LEn := umul f.p.lhi0 f.yv0
    let eabs := umul f.p.Tqa f.yv0
    let Ai := SI.pt f.alo
    let Mi := SI.pt f.am
    let D1 := SI.pt f.d1
    let DE := SI.pt f.dE
    (DE / Mi + SI.pt LEn * D1 / Ai / Mi + DE * (SI.pt L1n + D1) / Mi / Mi + SI.pt eabs * D1 / Mi / Mi
      + SI.pt eabs * SI.pt L1n * D1 * (SI.smulN 2 Ai + D1) / Ai / Ai / Mi / Mi).hi
  ) := by rw [nfzv5_fun5]

theorem dvv5_fun5 : dvv5 = fun (f : R6) =>
    let L1n := umul f.p.lhi0 f.yv0
    let LEn := umul f.p.lhi0 f.yv0
    let Ai := SI.pt f.alo
    let Mi := SI.pt f.am
    let D1 := SI.pt f.d1
    let DE := SI.pt f.dE
    (((D1 + SI.pt L1n * D1 / Ai) / Mi).hi, ((DE + SI.pt LEn * D1 / Ai) / Mi).hi)
  := rfl

theorem dvv5_def (f : R6) : dvv5 f = (
    let L1n := umul f.p.lhi0 f.yv0
    let LEn := umul f.p.lhi0 f.yv0
    let Ai := SI.pt f.alo
    let Mi := SI.pt f.am
    let D1 := SI.pt f.d1
    let DE := SI.pt f.dE
    (((D1 + SI.pt L1n * D1 / Ai) / Mi).hi, ((DE + SI.pt LEn * D1 / Ai) / Mi).hi)
  ) := by rw [dvv5_fun5]

theorem yh5_fun5 : yh5 = fun (f : R6) => SQ + geo5 f (II + 1) + umul sq2C5 (thetaF f.p.p 0) := rfl

theorem yh5_def (f : R6) : yh5 f = (SQ + geo5 f (II + 1) + umul sq2C5 (thetaF f.p.p 0)) := by rw [yh5_fun5]

theorem yv5_fun5 : yv5 = fun (f : R6) => SQ + geo5 f II + umul sq2C5 (thetaF f.p.p 0) := rfl

theorem yv5_def (f : R6) : yv5 f = (SQ + geo5 f II + umul sq2C5 (thetaF f.p.p 0)) := by rw [yv5_fun5]

theorem deep5_fun5 : deep5 = fun (f : R6) (arep : Int) =>
    let Sn := f.p.lhi0
    let yv := yv5 f
    let edv := f.edv
    let dAa := SI.one + SI.pt (umul (umul sq2C5 (thetaF f.p.p 0)) yv)
    if !(dAa.lo > 0) then none else
    let a := ((SI.pt arep - SI.pt (umul (umul (umul sq2C5 (thetaF f.p.p 0)) Sn) yv)) / dAa).lo - umul Sn f.dy
    let am' := a - umul Sn edv
    if am' ≤ 0 || a ≤ 0 then none else
    let Aa := SI.pt a
    let Ma := SI.pt am'
    let SnI := SI.pt Sn
    let yvI := SI.pt yv
    let edvI := SI.pt edv
    let br := (SI.one + yvI * SnI / Ma + SnI * (yvI + edvI) / Ma + yvI * SnI / Ma +
      yvI * yvI * SnI * SnI * (SI.smulN 2 Aa + SnI * edvI) / Aa / Aa / Ma).hi
    some (a, am', (SI.pt f.p.lhi0 * edvI / Ma * SI.pt br).hi)
  := rfl

theorem deep5_def (f : R6) (arep : Int) : deep5 f arep = (
    let Sn := f.p.lhi0
    let yv := yv5 f
    let edv := f.edv
    let dAa := SI.one + SI.pt (umul (umul sq2C5 (thetaF f.p.p 0)) yv)
    if !(dAa.lo > 0) then none else
    let a := ((SI.pt arep - SI.pt (umul (umul (umul sq2C5 (thetaF f.p.p 0)) Sn) yv)) / dAa).lo - umul Sn f.dy
    let am' := a - umul Sn edv
    if am' ≤ 0 || a ≤ 0 then none else
    let Aa := SI.pt a
    let Ma := SI.pt am'
    let SnI := SI.pt Sn
    let yvI := SI.pt yv
    let edvI := SI.pt edv
    let br := (SI.one + yvI * SnI / Ma + SnI * (yvI + edvI) / Ma + yvI * SnI / Ma +
      yvI * yvI * SnI * SnI * (SI.smulN 2 Aa + SnI * edvI) / Aa / Aa / Ma).hi
    some (a, am', (SI.pt f.p.lhi0 * edvI / Ma * SI.pt br).hi)
  ) := by rw [deep5_fun5]

theorem dRy5_fun5 : dRy5 = fun (f : R6) (av amv : Int) =>
    (SI.pt f.p.rTf * SI.pt f.p.lhi0 / SI.pt amv * (SI.one + SI.pt f.p.lhi0 * SI.pt (yv5 f) / SI.pt av) * SI.pt f.edv).hi
  := rfl

theorem dRy5_def (f : R6) (av amv : Int) : dRy5 f av amv = (
    (SI.pt f.p.rTf * SI.pt f.p.lhi0 / SI.pt amv * (SI.one + SI.pt f.p.lhi0 * SI.pt (yv5 f) / SI.pt av) * SI.pt f.edv).hi
  ) := by rw [dRy5_fun5]

theorem etah5_fun5 : etah5 = fun (f : R6) (av amv : Int) =>
    umul (dRy5 f av amv) (SQ + yh5 f + f.ed) + (SI.pt f.p.rTf * SI.pt f.p.lhi0 * SI.pt (yv5 f) / SI.pt av * SI.pt f.ed).hi
  := rfl

theorem etah5_def (f : R6) (av amv : Int) : etah5 f av amv = (
    umul (dRy5 f av amv) (SQ + yh5 f + f.ed) + (SI.pt f.p.rTf * SI.pt f.p.lhi0 * SI.pt (yv5 f) / SI.pt av * SI.pt f.ed).hi
  ) := by rw [etah5_fun5]

theorem dataF5_fun5 : dataF5 = fun (f : R6) (etav av amv : Int) =>
    let d1 := data15 f
    d1.map (fun d =>
      let vert := d.typ ≥ 3
      let etad := if d.pos == II + 1 then (if vert then etav else etah5 f av amv) else 0
      let tfz := if vert then nfzv5 f else tfzh5 f
      let nfz := if vert then nfzv5 f else nfzh5 f
      { d with al := d.al.map (fun a => TM.addball a (tfz + etad)), nut := d.nut + nfz + etad, q5 := d.q5 + nfz + etad,
               dB := d.du + nfz + etad, neps := (if d.pos == II + 1 then geo5 f (II + 1) else d.neps) + f.dy })
  := rfl

theorem dataF5_def (f : R6) (etav av amv : Int) : dataF5 f etav av amv = (
    let d1 := data15 f
    d1.map (fun d =>
      let vert := d.typ ≥ 3
      let etad := if d.pos == II + 1 then (if vert then etav else etah5 f av amv) else 0
      let tfz := if vert then nfzv5 f else tfzh5 f
      let nfz := if vert then nfzv5 f else nfzh5 f
      { d with al := d.al.map (fun a => TM.addball a (tfz + etad)), nut := d.nut + nfz + etad, q5 := d.q5 + nfz + etad,
               dB := d.du + nfz + etad, neps := (if d.pos == II + 1 then geo5 f (II + 1) else d.neps) + f.dy })
  ) := by rw [dataF5_fun5]

theorem sgnC5_fun5 : sgnC5 = fun (x : Int) => if x ≥ 0 then 1 else -1 := rfl

theorem sgnC5_def (x : Int) : sgnC5 x = (if x ≥ 0 then 1 else -1) := by rw [sgnC5_fun5]

theorem findC5_fun5 : findC5 = fun (data : Array CData) (typ pos : Nat) => (data.find? (fun d => d.typ == typ && d.pos == pos)).getD default := rfl

theorem findC5_def (data : Array CData) (typ pos : Nat) : findC5 data typ pos = ((data.find? (fun d => d.typ == typ && d.pos == pos)).getD default) := by rw [findC5_fun5]

theorem s2_5_fun5 : s2_5 = fun (data : Array CData) => sgnC5 (TM.mid (findC5 data 0 0).al[0]!.a0) := rfl

theorem s2_5_def (data : Array CData) : s2_5 data = (sgnC5 (TM.mid (findC5 data 0 0).al[0]!.a0)) := by rw [s2_5_fun5]

theorem s4_5_fun5 : s4_5 = fun (data : Array CData) => sgnC5 (TM.mid (findC5 data 0 0).al[2]!.a0) := rfl

theorem s4_5_def (data : Array CData) : s4_5 data = (sgnC5 (TM.mid (findC5 data 0 0).al[2]!.a0)) := by rw [s4_5_fun5]

theorem s3_5_fun5 : s3_5 = fun (data : Array CData) => sgnC5 (TM.mid (findC5 data 0 (II + 1)).al[1]!.a0) := rfl

theorem s3_5_def (data : Array CData) : s3_5 data = (sgnC5 (TM.mid (findC5 data 0 (II + 1)).al[1]!.a0)) := by rw [s3_5_fun5]

theorem ok2_5_fun5 : ok2_5 = fun (c : Ctx) (data : Array CData) => data.all (fun d => decide (TM.lower c (TM.smulN (s2_5 data) d.al[0]!) > 0)) := rfl

theorem ok2_5_def (c : Ctx) (data : Array CData) : ok2_5 c data = (data.all (fun d => decide (TM.lower c (TM.smulN (s2_5 data) d.al[0]!) > 0))) := by rw [ok2_5_fun5]

theorem ok4_5_fun5 : ok4_5 = fun (c : Ctx) (data : Array CData) => data.all (fun d => decide (TM.lower c (TM.smulN (s4_5 data) d.al[2]!) > 0)) := rfl

theorem ok4_5_def (c : Ctx) (data : Array CData) : ok4_5 c data = (data.all (fun d => decide (TM.lower c (TM.smulN (s4_5 data) d.al[2]!) > 0))) := by rw [ok4_5_fun5]

theorem ok3_5_fun5 : ok3_5 = fun (c : Ctx) (data : Array CData) =>
    data.all (fun d => sideOf d.typ == 0 || decide (TM.lower c (TM.smulN (s3_5 data * sideOf d.typ) d.al[1]!) > 0))
  := rfl

theorem ok3_5_def (c : Ctx) (data : Array CData) : ok3_5 c data = (
    data.all (fun d => sideOf d.typ == 0 || decide (TM.lower c (TM.smulN (s3_5 data * sideOf d.typ) d.al[1]!) > 0))
  ) := by rw [ok3_5_fun5]

theorem pair5_fun5 : pair5 = fun (e : R5) (dX dY : CData) =>
    let c := e.c
    let p2 := TM.mul c dX.al[0]! dY.al[0]!
    let p4 := TM.mul c dX.al[2]! dY.al[2]!
    let p3 := if dX.typ == 1 || dY.typ == 1 then TM.ofSI 0 else TM.mul c dX.al[1]! dY.al[1]!
    let opp := sideOf dX.typ * sideOf dY.typ < 0
    let q55 := umul dX.q5 dY.q5
    let AA := umul (umul (umul dX.nut dX.neps) dY.nut) dY.neps
    if opp then
      let F0a := TM.lower c (p2 + p4 + p3)
      let pp := TM.lower c (p2 - p4)
      let FBs := TM.mul c dX.alf[0]! dY.alf[0]! + TM.mul c dX.alf[1]! dY.alf[1]! + TM.mul c dX.alf[2]! dY.alf[2]!
      let nX := dX.nutf
      let nY := dY.nutf
      let FB := TM.lower c FBs - (umul (umul (e.efB + e.thB) nX) nY + umul dX.dB (nY + dY.dB) + umul dY.dB nX)
      let F0 := max F0a FB
      ⟨true, F0, F0, pp, q55, AA, r51_35 e.p, x22_35 e.p, mLoop5 F0 q55 AA (r51_35 e.p) (x22_35 e.p) 61 SQ SQ 0⟩
    else
      let base := TM.lower c (p2 + p4)
      ⟨false, base, 0, 0, q55, AA, r51_45 e.p, x22_45 e.p, mLoop5 base q55 AA (r51_45 e.p) (x22_45 e.p) 61 SQ SQ 0⟩
  := rfl

theorem pair5_def (e : R5) (dX dY : CData) : pair5 e dX dY = (
    let c := e.c
    let p2 := TM.mul c dX.al[0]! dY.al[0]!
    let p4 := TM.mul c dX.al[2]! dY.al[2]!
    let p3 := if dX.typ == 1 || dY.typ == 1 then TM.ofSI 0 else TM.mul c dX.al[1]! dY.al[1]!
    let opp := sideOf dX.typ * sideOf dY.typ < 0
    let q55 := umul dX.q5 dY.q5
    let AA := umul (umul (umul dX.nut dX.neps) dY.nut) dY.neps
    if opp then
      let F0a := TM.lower c (p2 + p4 + p3)
      let pp := TM.lower c (p2 - p4)
      let FBs := TM.mul c dX.alf[0]! dY.alf[0]! + TM.mul c dX.alf[1]! dY.alf[1]! + TM.mul c dX.alf[2]! dY.alf[2]!
      let nX := dX.nutf
      let nY := dY.nutf
      let FB := TM.lower c FBs - (umul (umul (e.efB + e.thB) nX) nY + umul dX.dB (nY + dY.dB) + umul dY.dB nX)
      let F0 := max F0a FB
      ⟨true, F0, F0, pp, q55, AA, r51_35 e.p, x22_35 e.p, mLoop5 F0 q55 AA (r51_35 e.p) (x22_35 e.p) 61 SQ SQ 0⟩
    else
      let base := TM.lower c (p2 + p4)
      ⟨false, base, 0, 0, q55, AA, r51_45 e.p, x22_45 e.p, mLoop5 base q55 AA (r51_45 e.p) (x22_45 e.p) 61 SQ SQ 0⟩
  ) := by rw [pair5_fun5]

theorem dev5_fun5 : dev5 = fun (f : R6) (data : Array CData) (etav av amv : Int) (i : Nat) =>
    let d := data[i]!
    let vert := d.typ ≥ 3
    let Sn := f.p.lhi0
    let base := if vert then dvv5 f else (f.dy, f.RdY)
    let fac := ((SI.one + SI.pt Sn * SI.pt (yv5 f) / SI.pt av) / SI.pt amv * SI.pt f.edv).hi
    let ab := if d.pos == II + 1 then
        (if vert then (base.1 + umul Sn fac, base.2 + umul f.p.lhi0 fac)
         else (base.1 + f.ed, base.2 + dRy5 f av amv))
      else base
    (umul ab.1 (vnorm f.p.c d.L1), umul ab.2 (vnorm f.p.c d.L1))
  := rfl

theorem dev5_def (f : R6) (data : Array CData) (etav av amv : Int) (i : Nat) : dev5 f data etav av amv i = (
    let d := data[i]!
    let vert := d.typ ≥ 3
    let Sn := f.p.lhi0
    let base := if vert then dvv5 f else (f.dy, f.RdY)
    let fac := ((SI.one + SI.pt Sn * SI.pt (yv5 f) / SI.pt av) / SI.pt amv * SI.pt f.edv).hi
    let ab := if d.pos == II + 1 then
        (if vert then (base.1 + umul Sn fac, base.2 + umul f.p.lhi0 fac)
         else (base.1 + f.ed, base.2 + dRy5 f av amv))
      else base
    (umul ab.1 (vnorm f.p.c d.L1), umul ab.2 (vnorm f.p.c d.L1))
  ) := by rw [dev5_fun5]

theorem negc5_fun5 : negc5 = fun (f : R6) =>
    let c := f.p.c
    let s := f.s
    let nl := (Array.range (II + 2)).map (fun i => vnorm c s.1[i]!)
    (List.range' 0 (II + 2)).foldl (fun acc iL => (List.range' 0 (II + 2)).foldl (fun acc iR =>
      let dy := f.dy
      let ed := f.ed
      let dL := umul (dy + (if iL == II + 1 then ed else 0)) nl[iL]!
      let dR := umul (dy + (if iR == II + 1 then ed else 0)) nl[iR]!
      let e := umul f.p.lhi0 (umul dL (nl[iR]! + dR) + umul nl[iL]! dR)
      let v (k : Nat) : TM := TM.addball (vdot c s.1[iL]! ((s.2.2.2[iR]!)[k]!)) e
      let vS := v 0
      let cv := TM.mul c (v 3) vS - TM.mul c (v 1) (v 2)
      if !(TM.lower c cv > 0) then acc + 1 else acc) acc) 0
  := rfl

theorem negc5_def (f : R6) : negc5 f = (
    let c := f.p.c
    let s := f.s
    let nl := (Array.range (II + 2)).map (fun i => vnorm c s.1[i]!)
    (List.range' 0 (II + 2)).foldl (fun acc iL => (List.range' 0 (II + 2)).foldl (fun acc iR =>
      let dy := f.dy
      let ed := f.ed
      let dL := umul (dy + (if iL == II + 1 then ed else 0)) nl[iL]!
      let dR := umul (dy + (if iR == II + 1 then ed else 0)) nl[iR]!
      let e := umul f.p.lhi0 (umul dL (nl[iR]! + dR) + umul nl[iL]! dR)
      let v (k : Nat) : TM := TM.addball (vdot c s.1[iL]! ((s.2.2.2[iR]!)[k]!)) e
      let vS := v 0
      let cv := TM.mul c (v 3) vS - TM.mul c (v 1) (v 2)
      if !(TM.lower c cv > 0) then acc + 1 else acc) acc) 0
  ) := by rw [negc5_fun5]

theorem par5_fun5 : par5 = fun (e : R5) => TM.upper e.c (vdot e.c (vlnF e.p 2) ((vlnF e.p 2).perm e.p.p.p.p.p.st.flip)) := rfl

theorem par5_def (e : R5) : par5 e = (TM.upper e.c (vdot e.c (vlnF e.p 2) ((vlnF e.p 2).perm e.p.p.p.p.p.st.flip))) := by rw [par5_fun5]

theorem parityOk5_fun5 : parityOk5 = fun (e : R5) => decide (par5 e < SQ - 2 * umul sq2C5 (thetaF e.p 2)) := rfl

theorem parityOk5_def (e : R5) : parityOk5 e = (decide (par5 e < SQ - 2 * umul sq2C5 (thetaF e.p 2))) := by rw [parityOk5_fun5]


end G2Num.M0d
