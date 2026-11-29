/-
G2Num.M0d_Fun (generated from CertMirror5c, 5cb, 5cc): X_fun : X = fun args => body, by rfl, for every
non-recursive definition of the staged mirror (pattern-matching definitions such as mLoopC are skipped; deepFoldOf and parityOkOf are
skipped too: their re-elaborated bodies differ from the stored ones in a matcher and an instance, and their bodies are not
projection-headed, so their own equation lemmas are kernel-safe).
-/
import G2Num.CertMirror5cc

set_option autoImplicit false

namespace G2Num.M0d

open G2Num.PilotF5c G2Num.Cert5c

theorem cfOf_fun : cfOf = fun (iv : IvData) =>
    if iv.model == 3 then
      (let SL := G2Num.StripS3.buildStruct3 iv.L P; (⟨iv.L, SL.nS, SL.nH⟩ : Cfg))
    else
      (let SL := G2Num.StripS.buildStruct iv.L P; (⟨iv.L, SL.nS, SL.nH⟩ : Cfg))
  := rfl

theorem stOf_fun : stOf = fun (iv : IvData) =>
    if iv.model == 3 then statesOf3 (G2Num.StripS3.buildStruct3 iv.L P) else statesOf (G2Num.StripS.buildStruct iv.L P)
  := rfl

theorem SOf_fun : SOf = fun (iv : IvData) =>
    if iv.model == 3 then structOf3 (G2Num.StripS3.buildStruct3 iv.L P) else structOf (G2Num.StripS.buildStruct iv.L P)
  := rfl

theorem swpOf_fun : swpOf = fun (iv : IvData) => iv.model == 3 := rfl

theorem ctxOf_fun : ctxOf = fun (iv : IvData) => mkCtx (G2Num.L5.hQ iv) := rfl

theorem kapOf_fun : kapOf = fun (iv : IvData) => SI.pt iv.kapQ := rfl

theorem cwOf_fun : cwOf = fun (iv : IvData) => SI.pt iv.cwQ := rfl

theorem kbOf_fun : kbOf = fun (iv : IvData) => SI.pt iv.kbQ := rfl

theorem IloOf_fun : IloOf = fun (iv : IvData) => G2Num.L5.pairsSI iv.iLo := rfl

theorem IhiOf_fun : IhiOf = fun (iv : IvData) => G2Num.L5.pairsSI iv.iHi := rfl

theorem ImidOf_fun : ImidOf = fun (iv : IvData) => G2Num.L5.pairsSI iv.iMid := rfl

theorem setupOk_fun : setupOk = fun (iv : IvData) =>
    (iv.model == 3 || iv.model == 4) &&
      ((IloOf iv).all (fun x => decide (x.lo > 0)) && (IhiOf iv).all (fun x => decide (x.lo > 0)) &&
        (ImidOf iv).all (fun x => decide (x.lo > 0)) && decide (G2Num.L5.J0Q iv - G2Num.L5.hQ iv > 0))
  := rfl

theorem B0Of_fun : B0Of = fun (iv : IvData) => G2Num.L5.B0of iv (cfOf iv) := rfl

theorem B0sOf_fun : B0sOf = fun (iv : IvData) => { B0Of iv with W := (B0Of iv).W.map (fun x => x * cwOf iv) } := rfl

theorem BIOf_fun : BIOf = fun (iv : IvData) => G2Num.L5.BIof iv (cfOf iv) := rfl

theorem JaOf_fun : JaOf = fun (iv : IvData) => SI.pt (G2Num.L5.J0Q iv + G2Num.L5.hQ iv) := rfl

theorem JlOf_fun : JlOf = fun (iv : IvData) => SI.pt (G2Num.L5.J0Q iv - G2Num.L5.hQ iv) := rfl

theorem ksOfC_fun : ksOfC = fun (iv : IvData) => G2Num.L5.ksOf iv (cfOf iv) := rfl

theorem PTOf_fun : PTOf = fun (iv : IvData) => buildPT (cfOf iv) (SOf iv) (stOf iv) (B0sOf iv) (kapOf iv) SI.one (swpOf iv) := rfl

theorem BLOf_fun : BLOf = fun (iv : IvData) =>
    buildBL (cfOf iv) (SOf iv) (stOf iv) (ctxOf iv) (B0sOf iv) (BIOf iv) (kapOf iv) SI.one (swpOf iv)
  := rfl

theorem VOf_fun : VOf = fun (iv : IvData) =>
    let fr := unpackI iv.frames
    (Array.range 4).map (fun k =>
      (Array.range 3).map (fun b => fr.extract ((3 * k + b) * (cfOf iv).nS) ((3 * k + b + 1) * (cfOf iv).nS)))
  := rfl

theorem VFOf_fun : VFOf = fun (iv : IvData) =>
    (VOf iv).map (fun vk => ⟨IVec.ofPoint vk[0]!, IVec.ofPoint vk[1]!, IVec.ofPoint vk[2]!, IVec.zero (cfOf iv).nS⟩)
  := rfl

theorem frSv_fun : frSv = fun (iv : IvData) (k : ℕ) => (vtmv (ctxOf iv) (PTOf iv) (BLOf iv) #[Kind.S] (VFOf iv)[k]!).1[0]! := rfl

theorem frNum_fun : frNum = fun (iv : IvData) (k : ℕ) => vdot (ctxOf iv) (VFOf iv)[k]! (frSv iv k) := rfl

theorem frDen_fun : frDen = fun (iv : IvData) (k : ℕ) => vdot (ctxOf iv) (VFOf iv)[k]! (VFOf iv)[k]! := rfl

theorem frRho_fun : frRho = fun (iv : IvData) (k : ℕ) => TM.mul (ctxOf iv) (frNum iv k) (TM.inv (ctxOf iv) (frDen iv k)) := rfl

theorem frRk_fun : frRk = fun (iv : IvData) (k : ℕ) =>
    let c := ctxOf iv
    let r := (frSv iv k).sub (vsmul c (TM.midTM (frRho iv k)) (VFOf iv)[k]!)
    normUpQ r.c0 + umul c.h (normUpQ r.c1) + umul c.H2 (normUpQ r.c2) + umul c.H3 (normUpQ r.R)
  := rfl

theorem frameOk_fun : frameOk = fun (iv : IvData) => (List.range' 0 4).all (fun k => TM.rangePos (ctxOf iv) (frDen iv k)) := rfl

theorem CfOf_fun : CfOf = fun (iv : IvData) =>
  (Array.range 4).map (fun k =>
    let ck := TM.mul (ctxOf iv) (frRho iv k) (TM.inv (ctxOf iv) (frDen iv k))
    #[fdiv (TM.mid ck.a0) SQP, fdiv (TM.mid ck.a1) SQP, fdiv (TM.mid ck.a2) SQP])
  := rfl

theorem lam5Of_fun : lam5Of = fun (iv : IvData) => (lam5Frob (cfOf iv) (ctxOf iv) (PTOf iv) (BLOf iv) (VOf iv) (CfOf iv)).1 := rfl

theorem denloOf_fun : denloOf = fun (iv : IvData) (k : ℕ) => TM.lower (ctxOf iv) (frDen iv k) := rfl

theorem sqdOf_fun : sqdOf = fun (iv : IvData) (k : ℕ) => SI.sqrt (SI.pt (denloOf iv k)) := rfl

theorem rrOf_fun : rrOf = fun (iv : IvData) (k : ℕ) => (SI.pt (frRk iv k) / sqdOf iv k).hi := rfl

theorem sepfC_fun : sepfC = fun (c : Ctx) (a b : TM) =>
    let d := a - b
    let lo := TM.lower c d
    let hi := TM.upper c d
    if (lo > 0 && hi > 0) || (lo < 0 && hi < 0) then ((min lo.natAbs hi.natAbs : Nat) : Int) else 0
  := rfl

theorem gapOf_fun : gapOf = fun (iv : IvData) (k : ℕ) =>
    min ((List.range' 0 4).foldl (fun g j => if j != k then min g (sepfC (ctxOf iv) (frRho iv k) (frRho iv j) - rrOf iv j) else g)
      SI.BIG) (TM.lower (ctxOf iv) (frRho iv k) - frRk iv k - lam5Of iv)
  := rfl

theorem disjointOf_fun : disjointOf = fun (iv : IvData) =>
    (List.range' 0 4).all (fun k => (List.range' (k + 1) (3 - k)).all (fun j =>
      decide (sepfC (ctxOf iv) (frRho iv k) (frRho iv j) > rrOf iv k + rrOf iv j)))
  := rfl

theorem gapsOk_fun : gapsOk = fun (iv : IvData) =>
    (List.range' 0 4).all (fun k => decide (denloOf iv k > 0)) && (List.range' 0 4).all (fun k => decide (gapOf iv k > 0)) &&
      disjointOf iv
  := rfl

theorem tcC_fun : tcC = fun (iv : IvData) => G2Num.L5.tcOf iv (cfOf iv) := rfl

theorem ctOf_fun : ctOf = fun (iv : IvData) => mkCT iv.model (cfOf iv) (ksOfC iv) (tcC iv).kapt (JaOf iv) (unpackI iv.grid) (stOf iv) := rfl

theorem truncOk_fun : truncOk = fun (iv : IvData) => (tcC iv).ok && (ctOf iv).ok := rfl

theorem eEupOf_fun : eEupOf = fun (iv : IvData) => (expPt (cdQ (SI.mag (kapOf iv) * G2Num.L5.hQ iv))).hi := rfl

theorem scOf_fun : scOf = fun (iv : IvData) => (cwOf iv * cwOf iv * cwOf iv * cwOf iv * cwOf iv * SI.pt (eEupOf iv)).hi := rfl

theorem tausOf_fun : tausOf = fun (iv : IvData) => umul (tcC iv).tauInf (scOf iv) := rfl

theorem rloOf_fun : rloOf = fun (iv : IvData) (k : ℕ) => TM.lower (ctxOf iv) (frRho iv k) := rfl

theorem schurOk1_fun : schurOk1 = fun (iv : IvData) =>
    (List.range' 0 4).all (fun k => decide (rloOf iv k > tausOf iv)) && decide (lam5Of iv > tausOf iv) && decide (tausOf iv ≥ 0)
  := rfl

theorem lam1SupOf_fun : lam1SupOf = fun (iv : IvData) =>
    (SI.pt (TM.upper (ctxOf iv) (frRho iv 0)) + SI.pt (frRk iv 0) * SI.pt (frRk iv 0) / SI.pt (gapOf iv 0) / SI.pt (denloOf iv 0)).hi
  := rfl

theorem cQsOf_fun : cQsOf = fun (iv : IvData) => min (umul (tcC iv).cQ (scOf iv)) (SI.sqrt (SI.pt (lam1SupOf iv) * SI.pt (tausOf iv))).hi := rfl

theorem cQ2Of_fun : cQ2Of = fun (iv : IvData) => SI.pt (cQsOf iv) * SI.pt (cQsOf iv) := rfl

theorem lamTOf_fun : lamTOf = fun (iv : IvData) (k : ℕ) =>
    let kt := SI.pt (frRk iv k) * SI.pt (frRk iv k) / SI.pt (gapOf iv k) / SI.pt (denloOf iv k)
    let tr := cQ2Of iv / (SI.pt (rloOf iv k) - SI.pt (tausOf iv))
    TM.addball (frRho iv k) (kt + tr).hi
  := rfl

theorem lam5fullOf_fun : lam5fullOf = fun (iv : IvData) => max (SI.pt (lam5Of iv) + cQ2Of iv / (SI.pt (lam5Of iv) - SI.pt (tausOf iv))).hi (tausOf iv) := rfl

theorem convLoOf_fun : convLoOf = fun (iv : IvData) => TM.lower (ctxOf iv) (lamTOf iv 1 + lamTOf iv 3 - TM.smulN 2 (lamTOf iv 2)) := rfl

theorem lloOf_fun : lloOf = fun (iv : IvData) (k : ℕ) => TM.lower (ctxOf iv) (lamTOf iv k) := rfl

theorem lhiOf_fun : lhiOf = fun (iv : IvData) (k : ℕ) => TM.upper (ctxOf iv) (lamTOf iv k) := rfl

theorem schurOk2_fun : schurOk2 = fun (iv : IvData) => (List.range' 0 4).all (fun k => decide (lloOf iv k > tausOf iv)) := rfl

theorem orderOkOf_fun : orderOkOf = fun (iv : IvData) =>
    decide (TM.lower (ctxOf iv) (lamTOf iv 0 - lamTOf iv 1) > 0) && decide (TM.lower (ctxOf iv) (lamTOf iv 1 - lamTOf iv 2) > 0) &&
      decide (TM.lower (ctxOf iv) (lamTOf iv 2 - lamTOf iv 3) > 0) && decide (lloOf iv 3 > lam5fullOf iv)
  := rfl

theorem nrm2Of_fun : nrm2Of = fun (iv : IvData) (k : ℕ) => TM.invsqrt (ctxOf iv) (frDen iv k) := rfl

theorem ef2Of_fun : ef2Of = fun (iv : IvData) =>
    (List.range' 0 4).foldl (fun a k => (List.range' 0 4).foldl (fun a l =>
      let c := ctxOf iv
      let g0 := TM.mul c (TM.mul c (vdot c (VFOf iv)[k]! (VFOf iv)[l]!) (nrm2Of iv k)) (nrm2Of iv l)
      let g := if k == l then g0 - TM.ofSI 1 else g0
      let mg : Int := ((max (TM.lower c g).natAbs (TM.upper c g).natAbs : Nat) : Int)
      a + umul mg mg) a) 0
  := rfl

theorem efOf_fun : efOf = fun (iv : IvData) => (SI.sqrt (SI.pt (ef2Of iv))).hi := rfl

theorem vlnOf_fun : vlnOf = fun (iv : IvData) (l : ℕ) => vsmul (ctxOf iv) (nrm2Of iv l) (VFOf iv)[l]! := rfl

theorem bvOf_fun : bvOf = fun (iv : IvData) (l : ℕ) => umul (beta (ctOf iv) (vrange (ctxOf iv) (vlnOf iv l)).absMax) (scOf iv) := rfl

theorem thDKOf_fun : thDKOf = fun (iv : IvData) (k : ℕ) => (SI.pt (frRk iv k) / SI.pt (gapOf iv k) / sqdOf iv k).hi := rfl

theorem schurOf_fun : schurOf = fun (iv : IvData) (k : ℕ) => (cQ2Of iv / (SI.pt (lloOf iv k) - SI.pt (tausOf iv)) / SI.pt (gapOf iv k)).hi := rfl

theorem thTrOf_fun : thTrOf = fun (iv : IvData) (k : ℕ) =>
    ((SI.pt (bvOf iv k) + SI.pt (cQsOf iv) * (SI.pt (thDKOf iv k) + SI.pt (schurOf iv k))) / (SI.pt (lloOf iv k) - SI.pt (tausOf iv)) +
      SI.pt (schurOf iv k)).hi
  := rfl

theorem thetaOf_fun : thetaOf = fun (iv : IvData) (k : ℕ) => thDKOf iv k + thTrOf iv k := rfl

theorem resBOf_fun : resBOf = fun (iv : IvData) =>
    (SI.sqrt (SI.pt ((List.range' 0 3).foldl (fun a i => a + umul (rrOf iv (i + 1)) (rrOf iv (i + 1))) 0))).hi
  := rfl

theorem deltaBOf_fun : deltaBOf = fun (iv : IvData) =>
    min (TM.lower (ctxOf iv) (lamTOf iv 0 - lamTOf iv 1)) (lloOf iv 3 - lam5fullOf iv) - 2 * resBOf iv
  := rfl

theorem angleOk_fun : angleOk = fun (iv : IvData) => decide (deltaBOf iv > 0) && decide (2 * efOf iv < SQ) := rfl

theorem s1efOf_fun : s1efOf = fun (iv : IvData) => SI.sqrt (SI.one - SI.pt (efOf iv)) := rfl

theorem thBDKOf_fun : thBDKOf = fun (iv : IvData) => (SI.pt (resBOf iv) / s1efOf iv / SI.pt (deltaBOf iv)).hi := rfl

theorem schurBOf_fun : schurBOf = fun (iv : IvData) => (cQ2Of iv / (SI.pt (lloOf iv 3) - SI.pt (tausOf iv)) / SI.pt (deltaBOf iv)).hi := rfl

theorem bBOf_fun : bBOf = fun (iv : IvData) =>
    (SI.sqrt (SI.pt ((List.range' 0 3).foldl (fun a i => a + umul (bvOf iv (i + 1)) (bvOf iv (i + 1))) 0)) / s1efOf iv).hi
  := rfl

theorem thBtrOf_fun : thBtrOf = fun (iv : IvData) =>
    ((SI.pt (bBOf iv) + SI.pt (cQsOf iv) * (SI.pt (thBDKOf iv) + SI.pt (schurBOf iv))) / (SI.pt (lloOf iv 3) - SI.pt (tausOf iv)) +
      SI.pt (schurBOf iv)).hi
  := rfl

theorem r21Of_fun : r21Of = fun (iv : IvData) => (SI.pt (lhiOf iv 1) / SI.pt (lloOf iv 0)).hi := rfl

theorem r51_4Of_fun : r51_4Of = fun (iv : IvData) => (SI.pt (lam5fullOf iv) / SI.pt (lloOf iv 3)).hi := rfl

theorem r51_3Of_fun : r51_3Of = fun (iv : IvData) => (SI.pt (lam5fullOf iv) / SI.pt (lloOf iv 2)).hi := rfl

theorem x22_4Of_fun : x22_4Of = fun (iv : IvData) => (SI.pt (lhiOf iv 1) * SI.pt (lhiOf iv 1) / SI.pt (lloOf iv 0) / SI.pt (lloOf iv 3)).hi := rfl

theorem x22_3Of_fun : x22_3Of = fun (iv : IvData) => (SI.pt (lhiOf iv 1) * SI.pt (lhiOf iv 1) / SI.pt (lloOf iv 0) / SI.pt (lloOf iv 2)).hi := rfl

theorem mkDTOf_fun : mkDTOf = fun (iv : IvData) (lab : Array Nat) =>
    let B0 := B0Of iv
    let BI := BIOf iv
    let c := ctxOf iv
    let hq := G2Num.L5.hQ iv
    let d0 := ivecOfSI (lab.map (fun l => B0.r[l]!))
    let d1 := ivecOfSI (lab.map (fun l => B0.r1[l]!))
    let d2 := ivecOfSI (lab.map (fun l => B0.r2[l]!.divN 2))
    let d3 := ivecOfSI (lab.map (fun l => BI.r3[l]!.divN 6))
    let rad := zipI (fun x y => cdQ (x * hq + y * c.H2)) d1.absMax d2.absMax
    ⟨d0, d1, d2, d3, ⟨zipI (· - ·) d0.lo rad, zipI (· + ·) d0.hi rad⟩⟩
  := rfl

theorem rtOf_fun : rtOf = fun (iv : IvData) => #[mkDTOf iv (stOf iv).t, mkDTOf iv (stOf iv).h, mkDTOf iv (stOf iv).b] := rfl

theorem rmaxOf_fun : rmaxOf = fun (iv : IvData) =>
    let H : SI := SI.pt (G2Num.L5.hQ iv)
    (Array.range ((cfOf iv).LL + 1)).foldl (fun a l =>
      max a (SI.magI (B0Of iv).r[l]! + H * (SI.magI (B0Of iv).r1[l]! + H * (SI.magI (B0Of iv).r2[l]! + H * SI.magI (BIOf iv).r3[l]!))).hi) 0
  := rfl

theorem swlOf_fun : swlOf = fun (iv : IvData) => (Array.range ((cfOf iv).LL + 1)).map (fun l => SI.sqrt (B0Of iv).W[l]!) := rfl

theorem gSOf_fun : gSOf = fun (iv : IvData) (x y z : Nat) =>
    if iv.model == 3 then (let g := G2Num.SixJ.gFacP (G2Num.SixJ.factTable (3 * (cfOf iv).LL + 2)) Q x y z; ⟨g.1, g.2⟩) else SI.one
  := rfl

theorem rbmOf_fun : rbmOf = fun (iv : IvData) (x : Array SI) (s : Nat) =>
    (SI.smulN 3 x[(stOf iv).t[s]!]! + x[(stOf iv).h[s]!]! + SI.smulN 3 x[(stOf iv).b[s]!]!).divN 2
  := rfl

theorem bvalsOf_fun : bvalsOf = fun (iv : IvData) =>
  (Array.range (cfOf iv).nS).map (fun s =>
    let st := stOf iv
    let B0 := B0Of iv
    let BI := BIOf iv
    let hq := G2Num.L5.hQ iv
    let kb := kbOf iv
    let t := st.t[s]!
    let b := st.b[s]!
    let b0 := (swlOf iv)[t]! * (swlOf iv)[st.h[s]!]! * (swlOf iv)[b]! * B0.k[t]! * B0.k[b]! * gSOf iv t st.h[s]! b
    let rr0 := rbmOf iv B0.r s - kb
    let rb1 := rbmOf iv B0.r1 s
    let rrI := rbmOf iv BI.r s - kb
    let rb1I := rbmOf iv BI.r1 s
    let rb2I := rbmOf iv BI.r2 s
    let eh := cdQ (hq * SI.mag rrI)
    let bIt : SI := ⟨(SI.pt b0.lo * expPt (-eh)).lo, (SI.pt b0.hi * expPt eh).hi⟩
    let b3 := bIt * (rrI * rrI * rrI + SI.smulN 3 (rrI * rb1I) + rb2I)
    #[b0, b0 * rr0, (b0 * (rr0 * rr0 + rb1)).divN 2, b3.divN 6])
  := rfl

theorem bvtOf_fun : bvtOf = fun (iv : IvData) =>
    ⟨ivecOfSI ((bvalsOf iv).map (·[0]!)), ivecOfSI ((bvalsOf iv).map (·[1]!)), ivecOfSI ((bvalsOf iv).map (·[2]!)),
      ivecOfSI ((bvalsOf iv).map (·[3]!))⟩
  := rfl

theorem sq0Of_fun : sq0Of = fun (iv : IvData) => TM.sqrt (ctxOf iv) (frDen iv 0) := rfl

theorem phi0Of_fun : phi0Of = fun (iv : IvData) => vsmul (ctxOf iv) (nrm2Of iv 0) (VFOf iv)[0]! := rfl

theorem qpolyC_fun : qpolyC = fun (c : Ctx) (nn : TM) =>
    if !(TM.rangeNZ c nn) then none else
    let iv' := TM.inv c nn
    let q : TM := ⟨SI.pt (TM.mid iv'.a0), SI.pt (TM.mid iv'.a1), SI.pt (TM.mid iv'.a2), SI.zero⟩
    if TM.lower c q > 0 then some q else none
  := rfl

theorem iterStep_fun : iterStep = fun (iv : IvData) (s : ItSt) (i : ℕ) =>
    let c := ctxOf iv
    let res := (vtmv c (PTOf iv) (BLOf iv) kinds4 s.1[i]!).1
    let y := res[0]!
    let pd := vdot c (phi0Of iv) y
    match qpolyC c pd with
    | none => none
    | some qj =>
      if !(TM.rangeNZ c (vdot c (phi0Of iv) s.1[i]!)) then none else
      some (s.1.push (vsmul c qj y), s.2.1.push qj, s.2.2.1.push (TM.mul c pd (TM.inv c (vdot c (phi0Of iv) s.1[i]!))),
        s.2.2.2.push res)
  := rfl

theorem itOf_fun : itOf = fun (iv : IvData) =>
    match qpolyC (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) (bvtOf iv)) with
    | none => none
    | some q0 =>
      match (List.range' 0 (II + 1)).foldlM (iterStep iv)
          ((#[vsmul (ctxOf iv) q0 (bvtOf iv)], #[TM.ofSI 0], #[TM.ofSI 0], #[]) : ItSt) with
      | none => none
      | some s => some (s.1, s.2.1, s.2.2.1, s.2.2.2.push (vtmv (ctxOf iv) (PTOf iv) (BLOf iv) kinds4 s.1[II + 1]!).1)
  := rfl

theorem clsOf_fun : clsOf = fun (iv : IvData) (s : ItSt) =>
    ((List.range' 0 3).flatMap (fun tau => (List.range' 0 (II + 2)).map (fun i =>
        (tau, i, s.1[i]!, vdm (ctxOf iv) (rtOf iv)[tau]! s.1[i]!))) ++
      [((3 : Nat), (1 : Nat)), (4, 2)].flatMap (fun vk => (List.range' 1 (II + 1)).map (fun j =>
        (vk.1, j, s.1[j]!, vsmul (ctxOf iv) s.2.1[j]! ((s.2.2.2[j - 1]!)[vk.2]!))))).toArray
  := rfl

theorem thqOf_fun : thqOf = fun (iv : IvData) =>
    (SI.sqrt (SI.pt ((List.range' 0 4).foldl (fun a k => a + umul (thetaOf iv k) (thetaOf iv k)) 0)) / s1efOf iv).hi
  := rfl

theorem thBOf_fun : thBOf = fun (iv : IvData) => thBDKOf iv + thBtrOf iv := rfl

theorem efBOf_fun : efBOf = fun (iv : IvData) => (SI.pt (efOf iv) * (SI.one + SI.pt (efOf iv)) / (SI.one - SI.pt (efOf iv))).hi := rfl

theorem classDataOf_fun : classDataOf = fun (iv : IvData) (s : ItSt) (cl : Nat × Nat × VT × VT) =>
    let c := ctxOf iv
    let VF := VFOf iv
    let (typ, pos, L1, LE) := cl
    let U := vdot c VF[0]! L1
    if !(TM.rangeNZ c U) then none else
    let Ui := TM.inv c U
    let E1 := vdot c VF[0]! LE
    let ce := TM.mul c E1 Ui
    let iu0 := TM.mul c (sq0Of iv) Ui
    let ut := vsmul c iu0 (LE.sub (vsmul c ce L1))
    let cl := (Array.range 4).map (fun l => TM.mul c (vdot c VF[l]! ut) (nrm2Of iv l))
    let alf := #[cl[1]!, cl[2]!, cl[3]!]
    let eps := (vsmul c iu0 L1).sub (vsmul c (nrm2Of iv 0) VF[0]!)
    let proj := (Array.range 4).foldl (fun p l => p.sub (vsmul c (TM.mul c cl[l]! (nrm2Of iv l)) VF[l]!)) ut
    let nutf := vnorm c ut
    let nepsf := vnorm c eps
    let q5f := vnorm c proj
    let nL1 := vnorm c L1
    let nLE := vnorm c LE
    let uUn := TM.lower c (TM.mul c U (nrm2Of iv 0))
    let EN := TM.mul c E1 (nrm2Of iv 0)
    let eU : Int := ((max (TM.lower c EN).natAbs (TM.upper c EN).natAbs : Nat) : Int)
    let dU := umul (umul sq2C (thetaOf iv 0)) nL1
    let dE := umul (umul sq2C (thetaOf iv 0)) nLE
    if !(uUn > dU && dU ≥ 0) then none else
    let u := SI.pt uUn
    let dUi := SI.pt dU
    let w := u - dUi
    let dinv := (dUi / u / w).hi
    let dq := (SI.pt dE / w / w + SI.pt eU * dUi * (SI.smulN 2 u + dUi) / u / u / w / w).hi
    let du := umul nLE dinv + umul nL1 dq
    let rot := (Array.range 3).map (fun l => umul (umul sq2C (thetaOf iv (l + 1))) (nutf + du) + du)
    let al := (Array.range 3).map (fun l => TM.addball alf[l]! rot[l]!)
    let neps := nepsf + umul nL1 dinv + umul sq2C (thetaOf iv 0)
    let arep := if typ ≥ 3 && pos == II + 1 then some (TM.lower c s.2.2.1[pos]!) else none
    some ⟨typ, pos, al, alf, nutf + du, neps, q5f + umul (thqOf iv) nutf + du, nutf, du, 0, arep, L1, LE⟩
  := rfl

theorem data0Of_fun : data0Of = fun (iv : IvData) (s : ItSt) => (clsOf iv s).mapM (classDataOf iv s) := rfl

theorem eps0Of_fun : eps0Of = fun (data : Array CData) => data.foldl (fun a d => if d.pos == 0 then max a d.neps else a) 0 := rfl

theorem u0bOf_fun : u0bOf = fun (iv : IvData) =>
    TM.lower (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) (bvtOf iv)) - umul (umul sq2C (thetaOf iv 0)) (vnorm (ctxOf iv) (bvtOf iv))
  := rfl

theorem rhoOf_fun : rhoOf = fun (iv : IvData) => (SI.one + cQ2Of iv / (SI.pt (lloOf iv 0) - SI.pt (tausOf iv)) / SI.pt (lloOf iv 0)).hi := rfl

theorem bxOf_fun : bxOf = fun (iv : IvData) (s : ItSt) (j : ℕ) =>
    let c := ctxOf iv
    let cxl := TM.lower c (vdot c (phi0Of iv) s.1[j]!) - umul (umul sq2C (thetaOf iv 0)) (vnorm c s.1[j]!)
    if cxl > 0 then (SI.pt (umul (beta (ctOf iv) (vrange c s.1[j]!).absMax) (scOf iv)) / SI.pt cxl).hi else SI.BIG
  := rfl

theorem rhoPowOf_fun : rhoPowOf = fun (iv : IvData) (k : ℕ) => (Array.range k).foldl (fun a _ => umul a (rhoOf iv)) SQ := rfl

theorem trelAOf_fun : trelAOf = fun (iv : IvData) (s : ItSt) =>
    (SI.pt ((Array.range (II + 2)).foldl (fun a j => a + umul (rhoPowOf iv (II + 2 - 1 - j)) (bxOf iv s j)) 0) / SI.pt (lloOf iv 0)).hi
  := rfl

theorem ebsOf_fun : ebsOf = fun (iv : IvData) => (expPt (cdQ (SI.mag (kbOf iv) * G2Num.L5.hQ iv))).hi := rfl

theorem trelBOf_fun : trelBOf = fun (iv : IvData) => (SI.pt (umul (umul (rhoPowOf iv (II + 2)) (tcC iv).Qb) (ebsOf iv)) / SI.pt (u0bOf iv)).hi := rfl

theorem trelOf_fun : trelOf = fun (iv : IvData) (s : ItSt) => trelAOf iv s + trelBOf iv := rfl

theorem kap0Of_fun : kap0Of = fun (iv : IvData) (data : Array CData) => (SI.one - SI.pt (thTrOf iv 0) * (SI.one + SI.pt (eps0Of data))).lo := rfl

theorem yv0Of_fun : yv0Of = fun (iv : IvData) (data : Array CData) => ((SI.one + SI.pt (eps0Of data)) / SI.pt (kap0Of iv data)).hi := rfl

theorem dyOf_fun : dyOf = fun (iv : IvData) (s : ItSt) (data : Array CData) =>
    (SI.pt (trelOf iv s) * (SI.one + SI.pt (yv0Of iv data)) / (SI.pt (kap0Of iv data) - SI.pt (trelOf iv s))).hi
  := rfl

theorem rQmOf_fun : rQmOf = fun (iv : IvData) => max (rmaxOf iv) (tcC iv).rQ := rfl

theorem rTfOf_fun : rTfOf = fun (iv : IvData) => (SI.pt (rQmOf iv) * (SI.one + (SI.pt (cQsOf iv) + SI.pt (tausOf iv)) / SI.pt (lloOf iv 0))).hi := rfl

theorem RdLrawOf_fun : RdLrawOf = fun (iv : IvData) (s : ItSt) =>
    (SI.pt (rTfOf iv) * SI.pt (rhoOf iv) * SI.pt (trelAOf iv s) +
      SI.pt (max (tcC iv).RQb (umul (umul (rTfOf iv) (rhoPowOf iv (II + 2))) (tcC iv).Qb)) * SI.pt (ebsOf iv) / SI.pt (u0bOf iv)).hi
  := rfl

theorem RdYOf_fun : RdYOf = fun (iv : IvData) (s : ItSt) (data : Array CData) =>
    ((SI.pt (RdLrawOf iv s) + SI.pt (rmaxOf iv) * SI.pt (yv0Of iv data) * SI.pt (trelOf iv s)) /
      (SI.pt (kap0Of iv data) - SI.pt (trelOf iv s))).hi
  := rfl

theorem eps0fOf_fun : eps0fOf = fun (iv : IvData) (s : ItSt) (data : Array CData) => eps0Of data + dyOf iv s data := rfl

theorem veOf_fun : veOf = fun (iv : IvData) (s : ItSt) (data : Array CData) => SI.one - SI.pt (thetaOf iv 0) - SI.pt (eps0fOf iv s data) := rfl

theorem deneOf_fun : deneOf = fun (iv : IvData) (s : ItSt) (data : Array CData) => (veOf iv s data * veOf iv s data).lo := rfl

theorem r21POf_fun : r21POf = fun (iv : IvData) (k : ℕ) => (Array.range k).foldl (fun a _ => umul a (r21Of iv)) SQ := rfl

theorem thtr0Of_fun : thtr0Of = fun (iv : IvData) => (SI.pt (thTrOf iv 0) / (SI.one - SI.pt (thTrOf iv 0))).hi := rfl

theorem geoOf_fun : geoOf = fun (iv : IvData) (s : ItSt) (data : Array CData) (i : ℕ) =>
    (SI.smulN 2 (SI.one + SI.pt (eps0fOf iv s data)) * SI.pt (r21POf iv i) * SI.pt (eps0fOf iv s data) / SI.pt (deneOf iv s data) +
      SI.pt (thtr0Of iv)).hi
  := rfl

theorem truncClassOk_fun : truncClassOk = fun (iv : IvData) (s : ItSt) (data : Array CData) =>
    decide (u0bOf iv > 0) && decide (2 * (kap0Of iv data - trelOf iv s) > SQ) && decide (kap0Of iv data > 0) &&
      decide ((veOf iv s data).lo > 0) && decide (2 * deneOf iv s data > SQ) && decide ((SI.one - SI.pt (thTrOf iv 0)).lo > 0)
  := rfl

theorem data1Of_fun : data1Of = fun (iv : IvData) (s : ItSt) (data : Array CData) =>
    data.map (fun d => { d with neps := min d.neps (geoOf iv s data d.pos) })
  := rfl

theorem RqOf_fun : RqOf = fun (iv : IvData) =>
    (List.range' 0 4).foldl (fun a l => (List.range' 0 3).foldl (fun a tau =>
      max a (vnorm (ctxOf iv) (vdm (ctxOf iv) (rtOf iv)[tau]! (vlnOf iv l)) + umul (umul (rmaxOf iv) sq2C) (thetaOf iv l) +
        (SI.pt (rQmOf iv) * (SI.pt (cQsOf iv) + SI.pt (tausOf iv)) / SI.pt (lloOf iv l)).hi)) a) 0
  := rfl

theorem TqaOf_fun : TqaOf = fun (iv : IvData) =>
    (List.range' 0 4).foldl (fun a l =>
      let res := (vtmv (ctxOf iv) (PTOf iv) (BLOf iv) #[Kind.TX, Kind.TY] (vlnOf iv l)).1
      (List.range' 0 2).foldl (fun a q =>
        max a (vnorm (ctxOf iv) res[q]! + umul (umul (lhiOf iv 0) sq2C) (thetaOf iv l) + 2 * cQsOf iv)) a) 0
  := rfl

theorem nfzhOf_fun : nfzhOf = fun (iv : IvData) (s : ItSt) (data : Array CData) =>
    umul (RdYOf iv s data) (SQ + yv0Of iv data + dyOf iv s data) + umul (umul (RqOf iv) (yv0Of iv data)) (dyOf iv s data)
  := rfl

theorem tfzhOf_fun : tfzhOf = fun (iv : IvData) (s : ItSt) (data : Array CData) =>
    min (nfzhOf iv s data) (umul (umul (dyOf iv s data) (RqOf iv)) (SQ + geoOf iv s data 0 + dyOf iv s data + yv0Of iv data))
  := rfl

theorem yvfOf_fun : yvfOf = fun (iv : IvData) (s : ItSt) (data : Array CData) => SQ + geoOf iv s data 0 + umul sq2C (thetaOf iv 0) := rfl

theorem afrOf_fun : afrOf = fun (iv : IvData) (s : ItSt) =>
    (Array.range (II + 1)).foldl (fun a j => min a (TM.lower (ctxOf iv) s.2.2.1[j + 1]!)) SI.BIG
  := rfl

theorem dAlOf_fun : dAlOf = fun (iv : IvData) (s : ItSt) (data : Array CData) => SI.one + SI.pt (umul (umul sq2C (thetaOf iv 0)) (yvfOf iv s data)) := rfl

theorem aloOf_fun : aloOf = fun (iv : IvData) (s : ItSt) (data : Array CData) =>
    ((SI.pt (afrOf iv s) - SI.pt (umul (umul (umul sq2C (thetaOf iv 0)) (lhiOf iv 0)) (yvfOf iv s data))) / dAlOf iv s data).lo
  := rfl

theorem bxmaxOf_fun : bxmaxOf = fun (iv : IvData) (s : ItSt) => (Array.range (II + 1)).foldl (fun a j => max a (bxOf iv s j)) 0 := rfl

theorem d1Of_fun : d1Of = fun (iv : IvData) (s : ItSt) (data : Array CData) =>
    umul (lhiOf iv 0) (dyOf iv s data) + (SI.pt (bxmaxOf iv s) / SI.pt (kap0Of iv data)).hi
  := rfl

theorem dEOf_fun : dEOf = fun (iv : IvData) (s : ItSt) (data : Array CData) => umul (lhiOf iv 0) (dyOf iv s data) + umul (2 * cQsOf iv) (yv0Of iv data) := rfl

theorem amOf_fun : amOf = fun (iv : IvData) (s : ItSt) (data : Array CData) => aloOf iv s data - d1Of iv s data := rfl

theorem vertNormOk_fun : vertNormOk = fun (iv : IvData) (s : ItSt) (data : Array CData) =>
    decide ((dAlOf iv s data).lo > 0) && decide (amOf iv s data > 0) && decide (aloOf iv s data > 0)
  := rfl

theorem nfzvOf_fun : nfzvOf = fun (iv : IvData) (s : ItSt) (data : Array CData) =>
    let L1n := umul (lhiOf iv 0) (yv0Of iv data)
    let LEn := umul (lhiOf iv 0) (yv0Of iv data)
    let eabs := umul (TqaOf iv) (yv0Of iv data)
    let Ai := SI.pt (aloOf iv s data)
    let Mi := SI.pt (amOf iv s data)
    let D1 := SI.pt (d1Of iv s data)
    let DE := SI.pt (dEOf iv s data)
    (DE / Mi + SI.pt LEn * D1 / Ai / Mi + DE * (SI.pt L1n + D1) / Mi / Mi + SI.pt eabs * D1 / Mi / Mi
      + SI.pt eabs * SI.pt L1n * D1 * (SI.smulN 2 Ai + D1) / Ai / Ai / Mi / Mi).hi
  := rfl

theorem dvvOf_fun : dvvOf = fun (iv : IvData) (s : ItSt) (data : Array CData) =>
    let L1n := umul (lhiOf iv 0) (yv0Of iv data)
    let LEn := umul (lhiOf iv 0) (yv0Of iv data)
    let Ai := SI.pt (aloOf iv s data)
    let Mi := SI.pt (amOf iv s data)
    let D1 := SI.pt (d1Of iv s data)
    let DE := SI.pt (dEOf iv s data)
    (((D1 + SI.pt L1n * D1 / Ai) / Mi).hi, ((DE + SI.pt LEn * D1 / Ai) / Mi).hi)
  := rfl

theorem edOf_fun : edOf = fun (iv : IvData) (s : ItSt) (data : Array CData) =>
    (SI.smulN 2 (SI.one + SI.pt (eps0fOf iv s data)) * SI.pt (r21POf iv (II + 1) + r21POf iv (II + 2)) * SI.pt (eps0fOf iv s data) /
      SI.pt (deneOf iv s data)).hi
  := rfl

theorem edvOf_fun : edvOf = fun (iv : IvData) (s : ItSt) (data : Array CData) =>
    (SI.smulN 2 (SI.one + SI.pt (eps0fOf iv s data)) * SI.pt (r21POf iv II + r21POf iv (II + 1)) * SI.pt (eps0fOf iv s data) /
      SI.pt (deneOf iv s data)).hi
  := rfl

theorem yhOf_fun : yhOf = fun (iv : IvData) (s : ItSt) (data : Array CData) => SQ + geoOf iv s data (II + 1) + umul sq2C (thetaOf iv 0) := rfl

theorem yvOf_fun : yvOf = fun (iv : IvData) (s : ItSt) (data : Array CData) => SQ + geoOf iv s data II + umul sq2C (thetaOf iv 0) := rfl

theorem deepOf_fun : deepOf = fun (iv : IvData) (s : ItSt) (data : Array CData) (arep : Int) =>
    let Sn := lhiOf iv 0
    let yv := yvOf iv s data
    let edv := edvOf iv s data
    let dAa := SI.one + SI.pt (umul (umul sq2C (thetaOf iv 0)) yv)
    if !(dAa.lo > 0) then none else
    let a := ((SI.pt arep - SI.pt (umul (umul (umul sq2C (thetaOf iv 0)) Sn) yv)) / dAa).lo - umul Sn (dyOf iv s data)
    let am' := a - umul Sn edv
    if am' ≤ 0 || a ≤ 0 then none else
    let Aa := SI.pt a
    let Ma := SI.pt am'
    let SnI := SI.pt Sn
    let yvI := SI.pt yv
    let edvI := SI.pt edv
    let br := (SI.one + yvI * SnI / Ma + SnI * (yvI + edvI) / Ma + yvI * SnI / Ma +
      yvI * yvI * SnI * SnI * (SI.smulN 2 Aa + SnI * edvI) / Aa / Aa / Ma).hi
    some (a, am', (SI.pt (lhiOf iv 0) * edvI / Ma * SI.pt br).hi)
  := rfl

theorem dRyOf_fun : dRyOf = fun (iv : IvData) (s : ItSt) (data : Array CData) (av amv : Int) =>
    (SI.pt (rTfOf iv) * SI.pt (lhiOf iv 0) / SI.pt amv * (SI.one + SI.pt (lhiOf iv 0) * SI.pt (yvOf iv s data) / SI.pt av) *
      SI.pt (edvOf iv s data)).hi
  := rfl

theorem etahOf_fun : etahOf = fun (iv : IvData) (s : ItSt) (data : Array CData) (av amv : Int) =>
    umul (dRyOf iv s data av amv) (SQ + yhOf iv s data + edOf iv s data) +
      (SI.pt (rTfOf iv) * SI.pt (lhiOf iv 0) * SI.pt (yvOf iv s data) / SI.pt av * SI.pt (edOf iv s data)).hi
  := rfl

theorem dataFOf_fun : dataFOf = fun (iv : IvData) (s : ItSt) (data : Array CData) (etav av amv : Int) =>
    let d1 := data1Of iv s data
    d1.map (fun d =>
      let vert := d.typ ≥ 3
      let etad := if d.pos == II + 1 then (if vert then etav else etahOf iv s data av amv) else 0
      let tfz := if vert then nfzvOf iv s data else tfzhOf iv s data
      let nfz := if vert then nfzvOf iv s data else nfzhOf iv s data
      { d with al := d.al.map (fun a => TM.addball a (tfz + etad)), nut := d.nut + nfz + etad, q5 := d.q5 + nfz + etad,
               dB := d.du + nfz + etad, neps := (if d.pos == II + 1 then geoOf iv s data (II + 1) else d.neps) + dyOf iv s data })
  := rfl

theorem sgnC_fun : sgnC = fun (x : Int) => if x ≥ 0 then 1 else -1 := rfl

theorem findCOf_fun : findCOf = fun (data : Array CData) (typ pos : Nat) => (data.find? (fun d => d.typ == typ && d.pos == pos)).getD default := rfl

theorem s2Of_fun : s2Of = fun (data : Array CData) => sgnC (TM.mid (findCOf data 0 0).al[0]!.a0) := rfl

theorem s4Of_fun : s4Of = fun (data : Array CData) => sgnC (TM.mid (findCOf data 0 0).al[2]!.a0) := rfl

theorem s3Of_fun : s3Of = fun (data : Array CData) => sgnC (TM.mid (findCOf data 0 (II + 1)).al[1]!.a0) := rfl

theorem ok2Of_fun : ok2Of = fun (c : Ctx) (data : Array CData) => data.all (fun d => decide (TM.lower c (TM.smulN (s2Of data) d.al[0]!) > 0)) := rfl

theorem ok4Of_fun : ok4Of = fun (c : Ctx) (data : Array CData) => data.all (fun d => decide (TM.lower c (TM.smulN (s4Of data) d.al[2]!) > 0)) := rfl

theorem ok3Of_fun : ok3Of = fun (c : Ctx) (data : Array CData) =>
    data.all (fun d => sideOf d.typ == 0 || decide (TM.lower c (TM.smulN (s3Of data * sideOf d.typ) d.al[1]!) > 0))
  := rfl

theorem pairOf_fun : pairOf = fun (iv : IvData) (s : ItSt) (data : Array CData) (dX dY : CData) =>
    let c := ctxOf iv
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
      let FB := TM.lower c FBs - (umul (umul (efBOf iv + thBOf iv) nX) nY + umul dX.dB (nY + dY.dB) + umul dY.dB nX)
      let F0 := max F0a FB
      ⟨true, F0, F0, pp, q55, AA, r51_3Of iv, x22_3Of iv, mLoopC F0 q55 AA (r51_3Of iv) (x22_3Of iv) 61 SQ SQ 0⟩
    else
      let base := TM.lower c (p2 + p4)
      ⟨false, base, 0, 0, q55, AA, r51_4Of iv, x22_4Of iv, mLoopC base q55 AA (r51_4Of iv) (x22_4Of iv) 61 SQ SQ 0⟩
  := rfl

theorem pairLoopOf_fun : pairLoopOf = fun (iv : IvData) (s : ItSt) (data : Array CData) =>
    (List.range' 0 data.size).foldl (fun acc iX => (List.range' 0 data.size).foldl (fun acc iY =>
      let pr := pairOf iv s data data[iX]! data[iY]!
      let (wF0, wpp, wsame, m0, need) := acc
      let wF0 := if pr.opp then min wF0 pr.F0 else wF0
      let wpp := if pr.opp then min wpp pr.pp else wpp
      let wsame := if pr.opp then wsame else min wsame pr.base
      (wF0, wpp, wsame, max m0 pr.m, if pr.m > 0 then need.push (iX, iY, if pr.base > 0 then pr.m else 99) else need)) acc)
      (SI.BIG, SI.BIG, SI.BIG, 0, #[])
  := rfl

theorem devOf_fun : devOf = fun (iv : IvData) (s : ItSt) (data0 data : Array CData) (etav av amv : Int) (i : ℕ) =>
    let d := data[i]!
    let vert := d.typ ≥ 3
    let Sn := lhiOf iv 0
    let base := if vert then dvvOf iv s data0 else (dyOf iv s data0, RdYOf iv s data0)
    let fac := ((SI.one + SI.pt Sn * SI.pt (yvOf iv s data0) / SI.pt av) / SI.pt amv * SI.pt (edvOf iv s data0)).hi
    let ab := if d.pos == II + 1 then
        (if vert then (base.1 + umul Sn fac, base.2 + umul (lhiOf iv 0) fac)
         else (base.1 + edOf iv s data0, base.2 + dRyOf iv s data0 av amv))
      else base
    (umul ab.1 (vnorm (ctxOf iv) d.L1), umul ab.2 (vnorm (ctxOf iv) d.L1))
  := rfl

theorem c6StepOf_fun : c6StepOf = fun (iv : IvData) (data : Array CData) (iX iY : ℕ) (dX1 dXE : Int) (stt : C6St) (mm : ℕ) =>
    let c := ctxOf iv
    let (r1, rE, n1, nE, d1c, dEc, neg) := stt
    let upd : Option (VT × VT × Int × Int × Int × Int) :=
      if mm > 0 then
        let y1s := (vtmv c (PTOf iv) (BLOf iv) #[Kind.S] r1).1
        let yEs := (vtmv c (PTOf iv) (BLOf iv) #[Kind.S] rE).1
        match qpolyC c (vdot c (phi0Of iv) y1s[0]!) with
        | none => none
        | some ni =>
          let qup := TM.upper c ni
          let g := umul (lhiOf iv 0) qup
          let b1 := umul (beta (ctOf iv) (vrange c r1).absMax) (scOf iv)
          let bE := umul (beta (ctOf iv) (vrange c rE).absMax) (scOf iv)
          let r1' := vsmul c ni y1s[0]!
          let rE' := vsmul c ni yEs[0]!
          some (r1', rE', vnorm c r1', vnorm c rE', umul g d1c + umul qup b1, umul g dEc + umul qup bE)
      else some (r1, rE, n1, nE, d1c, dEc)
    match upd with
    | none => none
    | some (r1, rE, n1, nE, d1c, dEc) =>
      if !(mm == 0 && data[iX]!.typ == data[iY]!.typ && data[iX]!.typ ≤ 2) then
        let lX1 := data[iX]!.L1
        let lXE := data[iX]!.LE
        let nl1X := vnorm c lX1
        let nlEX := vnorm c lXE
        let A := TM.addball (vdot c lXE rE) (umul dXE nE + umul nlEX dEc + umul dXE dEc)
        let B := TM.addball (vdot c lXE r1) (umul dXE n1 + umul nlEX d1c + umul dXE d1c)
        let Cc := TM.addball (vdot c lX1 rE) (umul dX1 nE + umul nl1X dEc + umul dX1 dEc)
        let Dd := TM.addball (vdot c lX1 r1) (umul dX1 n1 + umul nl1X d1c + umul dX1 d1c)
        let mn := TM.lower c (TM.mul c A Dd - TM.mul c B Cc)
        some (r1, rE, n1, nE, d1c, dEc, if !(mn > 0) then neg + 1 else neg)
      else some (r1, rE, n1, nE, d1c, dEc, neg)
  := rfl

theorem negcOf_fun : negcOf = fun (iv : IvData) (s : ItSt) (data0 : Array CData) =>
    let c := ctxOf iv
    let nl := (Array.range (II + 2)).map (fun i => vnorm c s.1[i]!)
    (List.range' 0 (II + 2)).foldl (fun acc iL => (List.range' 0 (II + 2)).foldl (fun acc iR =>
      let dy := dyOf iv s data0
      let ed := edOf iv s data0
      let dL := umul (dy + (if iL == II + 1 then ed else 0)) nl[iL]!
      let dR := umul (dy + (if iR == II + 1 then ed else 0)) nl[iR]!
      let e := umul (lhiOf iv 0) (umul dL (nl[iR]! + dR) + umul nl[iL]! dR)
      let v (k : Nat) : TM := TM.addball (vdot c s.1[iL]! ((s.2.2.2[iR]!)[k]!)) e
      let vS := v 0
      let cv := TM.mul c (v 3) vS - TM.mul c (v 1) (v 2)
      if !(TM.lower c cv > 0) then acc + 1 else acc) acc) 0
  := rfl

theorem parOf_fun : parOf = fun (iv : IvData) => TM.upper (ctxOf iv) (vdot (ctxOf iv) (vlnOf iv 2) ((vlnOf iv 2).perm (stOf iv).flip)) := rfl

theorem verdictOf_fun : verdictOf = fun (iv : IvData) =>
    setupOk iv && frameOk iv && gapsOk iv && truncOk iv && schurOk1 iv && schurOk2 iv && angleOk iv &&
      match itOf iv with
      | none => false
      | some s =>
        match data0Of iv s with
        | none => false
        | some data0 =>
          truncClassOk iv s data0 && vertNormOk iv s data0 &&
            match deepFoldOf iv s data0 with
            | none => false
            | some (etav, av, amv) =>
              decide (av > 0 && amv > 0) &&
                let dataF := dataFOf iv s data0 etav av amv
                let c := ctxOf iv
                let (wF0, wpp, wsame, m0, need) := pairLoopOf iv s dataF
                match c6Of iv s data0 dataF etav av amv need with
                | none => false
                | some c6ok =>
                  (orderOkOf iv && decide (convLoOf iv > 0) && ok2Of c dataF && ok3Of c dataF && ok4Of c dataF &&
                    decide (wpp > 0) && decide (wF0 > 0) && decide (wsame > 0) && (m0 == 0 || c6ok) &&
                    negcOf iv s data0 == 0 && decide (x22_4Of iv < SQ) && decide (m0 ≤ 1)) && parityOkOf iv
  := rfl


end G2Num.M0d
