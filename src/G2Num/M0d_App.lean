/-
G2Num.M0d_App (generated from CertMirror5c, 5cb, 5cc): X_app args : X args = body, proved by
rewriting with X_fun (G2Num.M0d_Fun), for the same definitions as M0d_Fun. These are not rfl lemmas, so simp and rw insert them
as proof terms and the kernel never unfolds X against a projection-headed body. Skipped: iterStep, itOf, c6StepOf, verdictOf (their
X_fun bodies carry matchers and non-dependent lets of M0d_Fun that differ from a re-elaboration; they are handled by X_fun directly).
-/
import G2Num.M0d_Fun

set_option autoImplicit false

namespace G2Num.M0d

open G2Num.PilotF5c G2Num.Cert5c

theorem cfOf_app (iv : IvData) : cfOf iv = (
    if iv.model == 3 then
      (let SL := G2Num.StripS3.buildStruct3 iv.L P; (⟨iv.L, SL.nS, SL.nH⟩ : Cfg))
    else
      (let SL := G2Num.StripS.buildStruct iv.L P; (⟨iv.L, SL.nS, SL.nH⟩ : Cfg))
  ) := by rw [cfOf_fun]

theorem stOf_app (iv : IvData) : stOf iv = (
    if iv.model == 3 then statesOf3 (G2Num.StripS3.buildStruct3 iv.L P) else statesOf (G2Num.StripS.buildStruct iv.L P)
  ) := by rw [stOf_fun]

theorem SOf_app (iv : IvData) : SOf iv = (
    if iv.model == 3 then structOf3 (G2Num.StripS3.buildStruct3 iv.L P) else structOf (G2Num.StripS.buildStruct iv.L P)
  ) := by rw [SOf_fun]

theorem swpOf_app (iv : IvData) : swpOf iv = (iv.model == 3) := by rw [swpOf_fun]

theorem ctxOf_app (iv : IvData) : ctxOf iv = (mkCtx (G2Num.L5.hQ iv)) := by rw [ctxOf_fun]

theorem kapOf_app (iv : IvData) : kapOf iv = (SI.pt iv.kapQ) := by rw [kapOf_fun]

theorem cwOf_app (iv : IvData) : cwOf iv = (SI.pt iv.cwQ) := by rw [cwOf_fun]

theorem kbOf_app (iv : IvData) : kbOf iv = (SI.pt iv.kbQ) := by rw [kbOf_fun]

theorem IloOf_app (iv : IvData) : IloOf iv = (G2Num.L5.pairsSI iv.iLo) := by rw [IloOf_fun]

theorem IhiOf_app (iv : IvData) : IhiOf iv = (G2Num.L5.pairsSI iv.iHi) := by rw [IhiOf_fun]

theorem ImidOf_app (iv : IvData) : ImidOf iv = (G2Num.L5.pairsSI iv.iMid) := by rw [ImidOf_fun]

theorem setupOk_app (iv : IvData) : setupOk iv = (
    (iv.model == 3 || iv.model == 4) &&
      ((IloOf iv).all (fun x => decide (x.lo > 0)) && (IhiOf iv).all (fun x => decide (x.lo > 0)) &&
        (ImidOf iv).all (fun x => decide (x.lo > 0)) && decide (G2Num.L5.J0Q iv - G2Num.L5.hQ iv > 0))
  ) := by rw [setupOk_fun]

theorem B0Of_app (iv : IvData) : B0Of iv = (G2Num.L5.B0of iv (cfOf iv)) := by rw [B0Of_fun]

theorem B0sOf_app (iv : IvData) : B0sOf iv = ({ B0Of iv with W := (B0Of iv).W.map (fun x => x * cwOf iv) }) := by rw [B0sOf_fun]

theorem BIOf_app (iv : IvData) : BIOf iv = (G2Num.L5.BIof iv (cfOf iv)) := by rw [BIOf_fun]

theorem JaOf_app (iv : IvData) : JaOf iv = (SI.pt (G2Num.L5.J0Q iv + G2Num.L5.hQ iv)) := by rw [JaOf_fun]

theorem JlOf_app (iv : IvData) : JlOf iv = (SI.pt (G2Num.L5.J0Q iv - G2Num.L5.hQ iv)) := by rw [JlOf_fun]

theorem ksOfC_app (iv : IvData) : ksOfC iv = (G2Num.L5.ksOf iv (cfOf iv)) := by rw [ksOfC_fun]

theorem PTOf_app (iv : IvData) : PTOf iv = (buildPT (cfOf iv) (SOf iv) (stOf iv) (B0sOf iv) (kapOf iv) SI.one (swpOf iv)) := by rw [PTOf_fun]

theorem BLOf_app (iv : IvData) : BLOf iv = (
    buildBL (cfOf iv) (SOf iv) (stOf iv) (ctxOf iv) (B0sOf iv) (BIOf iv) (kapOf iv) SI.one (swpOf iv)
  ) := by rw [BLOf_fun]

theorem VOf_app (iv : IvData) : VOf iv = (
    let fr := unpackI iv.frames
    (Array.range 4).map (fun k =>
      (Array.range 3).map (fun b => fr.extract ((3 * k + b) * (cfOf iv).nS) ((3 * k + b + 1) * (cfOf iv).nS)))
  ) := by rw [VOf_fun]

theorem VFOf_app (iv : IvData) : VFOf iv = (
    (VOf iv).map (fun vk => ⟨IVec.ofPoint vk[0]!, IVec.ofPoint vk[1]!, IVec.ofPoint vk[2]!, IVec.zero (cfOf iv).nS⟩)
  ) := by rw [VFOf_fun]

theorem frSv_app (iv : IvData) (k : ℕ) : frSv iv k = ((vtmv (ctxOf iv) (PTOf iv) (BLOf iv) #[Kind.S] (VFOf iv)[k]!).1[0]!) := by rw [frSv_fun]

theorem frNum_app (iv : IvData) (k : ℕ) : frNum iv k = (vdot (ctxOf iv) (VFOf iv)[k]! (frSv iv k)) := by rw [frNum_fun]

theorem frDen_app (iv : IvData) (k : ℕ) : frDen iv k = (vdot (ctxOf iv) (VFOf iv)[k]! (VFOf iv)[k]!) := by rw [frDen_fun]

theorem frRho_app (iv : IvData) (k : ℕ) : frRho iv k = (TM.mul (ctxOf iv) (frNum iv k) (TM.inv (ctxOf iv) (frDen iv k))) := by rw [frRho_fun]

theorem frRk_app (iv : IvData) (k : ℕ) : frRk iv k = (
    let c := ctxOf iv
    let r := (frSv iv k).sub (vsmul c (TM.midTM (frRho iv k)) (VFOf iv)[k]!)
    normUpQ r.c0 + umul c.h (normUpQ r.c1) + umul c.H2 (normUpQ r.c2) + umul c.H3 (normUpQ r.R)
  ) := by rw [frRk_fun]

theorem frameOk_app (iv : IvData) : frameOk iv = ((List.range' 0 4).all (fun k => TM.rangePos (ctxOf iv) (frDen iv k))) := by rw [frameOk_fun]

theorem CfOf_app (iv : IvData) : CfOf iv = (
  (Array.range 4).map (fun k =>
    let ck := TM.mul (ctxOf iv) (frRho iv k) (TM.inv (ctxOf iv) (frDen iv k))
    #[fdiv (TM.mid ck.a0) SQP, fdiv (TM.mid ck.a1) SQP, fdiv (TM.mid ck.a2) SQP])
  ) := by rw [CfOf_fun]

theorem lam5Of_app (iv : IvData) : lam5Of iv = ((lam5Frob (cfOf iv) (ctxOf iv) (PTOf iv) (BLOf iv) (VOf iv) (CfOf iv)).1) := by rw [lam5Of_fun]

theorem denloOf_app (iv : IvData) (k : ℕ) : denloOf iv k = (TM.lower (ctxOf iv) (frDen iv k)) := by rw [denloOf_fun]

theorem sqdOf_app (iv : IvData) (k : ℕ) : sqdOf iv k = (SI.sqrt (SI.pt (denloOf iv k))) := by rw [sqdOf_fun]

theorem rrOf_app (iv : IvData) (k : ℕ) : rrOf iv k = ((SI.pt (frRk iv k) / sqdOf iv k).hi) := by rw [rrOf_fun]

theorem sepfC_app (c : Ctx) (a b : TM) : sepfC c a b = (
    let d := a - b
    let lo := TM.lower c d
    let hi := TM.upper c d
    if (lo > 0 && hi > 0) || (lo < 0 && hi < 0) then ((min lo.natAbs hi.natAbs : Nat) : Int) else 0
  ) := by rw [sepfC_fun]

theorem gapOf_app (iv : IvData) (k : ℕ) : gapOf iv k = (
    min ((List.range' 0 4).foldl (fun g j => if j != k then min g (sepfC (ctxOf iv) (frRho iv k) (frRho iv j) - rrOf iv j) else g)
      SI.BIG) (TM.lower (ctxOf iv) (frRho iv k) - frRk iv k - lam5Of iv)
  ) := by rw [gapOf_fun]

theorem disjointOf_app (iv : IvData) : disjointOf iv = (
    (List.range' 0 4).all (fun k => (List.range' (k + 1) (3 - k)).all (fun j =>
      decide (sepfC (ctxOf iv) (frRho iv k) (frRho iv j) > rrOf iv k + rrOf iv j)))
  ) := by rw [disjointOf_fun]

theorem gapsOk_app (iv : IvData) : gapsOk iv = (
    (List.range' 0 4).all (fun k => decide (denloOf iv k > 0)) && (List.range' 0 4).all (fun k => decide (gapOf iv k > 0)) &&
      disjointOf iv
  ) := by rw [gapsOk_fun]

theorem tcC_app (iv : IvData) : tcC iv = (G2Num.L5.tcOf iv (cfOf iv)) := by rw [tcC_fun]

theorem ctOf_app (iv : IvData) : ctOf iv = (mkCT iv.model (cfOf iv) (ksOfC iv) (tcC iv).kapt (JaOf iv) (unpackI iv.grid) (stOf iv)) := by rw [ctOf_fun]

theorem truncOk_app (iv : IvData) : truncOk iv = ((tcC iv).ok && (ctOf iv).ok) := by rw [truncOk_fun]

theorem eEupOf_app (iv : IvData) : eEupOf iv = ((expPt (cdQ (SI.mag (kapOf iv) * G2Num.L5.hQ iv))).hi) := by rw [eEupOf_fun]

theorem scOf_app (iv : IvData) : scOf iv = ((cwOf iv * cwOf iv * cwOf iv * cwOf iv * cwOf iv * SI.pt (eEupOf iv)).hi) := by rw [scOf_fun]

theorem tausOf_app (iv : IvData) : tausOf iv = (umul (tcC iv).tauInf (scOf iv)) := by rw [tausOf_fun]

theorem rloOf_app (iv : IvData) (k : ℕ) : rloOf iv k = (TM.lower (ctxOf iv) (frRho iv k)) := by rw [rloOf_fun]

theorem schurOk1_app (iv : IvData) : schurOk1 iv = (
    (List.range' 0 4).all (fun k => decide (rloOf iv k > tausOf iv)) && decide (lam5Of iv > tausOf iv) && decide (tausOf iv ≥ 0)
  ) := by rw [schurOk1_fun]

theorem lam1SupOf_app (iv : IvData) : lam1SupOf iv = (
    (SI.pt (TM.upper (ctxOf iv) (frRho iv 0)) + SI.pt (frRk iv 0) * SI.pt (frRk iv 0) / SI.pt (gapOf iv 0) / SI.pt (denloOf iv 0)).hi
  ) := by rw [lam1SupOf_fun]

theorem cQsOf_app (iv : IvData) : cQsOf iv = (min (umul (tcC iv).cQ (scOf iv)) (SI.sqrt (SI.pt (lam1SupOf iv) * SI.pt (tausOf iv))).hi) := by rw [cQsOf_fun]

theorem cQ2Of_app (iv : IvData) : cQ2Of iv = (SI.pt (cQsOf iv) * SI.pt (cQsOf iv)) := by rw [cQ2Of_fun]

theorem lamTOf_app (iv : IvData) (k : ℕ) : lamTOf iv k = (
    let kt := SI.pt (frRk iv k) * SI.pt (frRk iv k) / SI.pt (gapOf iv k) / SI.pt (denloOf iv k)
    let tr := cQ2Of iv / (SI.pt (rloOf iv k) - SI.pt (tausOf iv))
    TM.addball (frRho iv k) (kt + tr).hi
  ) := by rw [lamTOf_fun]

theorem lam5fullOf_app (iv : IvData) : lam5fullOf iv = (max (SI.pt (lam5Of iv) + cQ2Of iv / (SI.pt (lam5Of iv) - SI.pt (tausOf iv))).hi (tausOf iv)) := by rw [lam5fullOf_fun]

theorem convLoOf_app (iv : IvData) : convLoOf iv = (TM.lower (ctxOf iv) (lamTOf iv 1 + lamTOf iv 3 - TM.smulN 2 (lamTOf iv 2))) := by rw [convLoOf_fun]

theorem lloOf_app (iv : IvData) (k : ℕ) : lloOf iv k = (TM.lower (ctxOf iv) (lamTOf iv k)) := by rw [lloOf_fun]

theorem lhiOf_app (iv : IvData) (k : ℕ) : lhiOf iv k = (TM.upper (ctxOf iv) (lamTOf iv k)) := by rw [lhiOf_fun]

theorem schurOk2_app (iv : IvData) : schurOk2 iv = ((List.range' 0 4).all (fun k => decide (lloOf iv k > tausOf iv))) := by rw [schurOk2_fun]

theorem orderOkOf_app (iv : IvData) : orderOkOf iv = (
    decide (TM.lower (ctxOf iv) (lamTOf iv 0 - lamTOf iv 1) > 0) && decide (TM.lower (ctxOf iv) (lamTOf iv 1 - lamTOf iv 2) > 0) &&
      decide (TM.lower (ctxOf iv) (lamTOf iv 2 - lamTOf iv 3) > 0) && decide (lloOf iv 3 > lam5fullOf iv)
  ) := by rw [orderOkOf_fun]

theorem nrm2Of_app (iv : IvData) (k : ℕ) : nrm2Of iv k = (TM.invsqrt (ctxOf iv) (frDen iv k)) := by rw [nrm2Of_fun]

theorem ef2Of_app (iv : IvData) : ef2Of iv = (
    (List.range' 0 4).foldl (fun a k => (List.range' 0 4).foldl (fun a l =>
      let c := ctxOf iv
      let g0 := TM.mul c (TM.mul c (vdot c (VFOf iv)[k]! (VFOf iv)[l]!) (nrm2Of iv k)) (nrm2Of iv l)
      let g := if k == l then g0 - TM.ofSI 1 else g0
      let mg : Int := ((max (TM.lower c g).natAbs (TM.upper c g).natAbs : Nat) : Int)
      a + umul mg mg) a) 0
  ) := by rw [ef2Of_fun]

theorem efOf_app (iv : IvData) : efOf iv = ((SI.sqrt (SI.pt (ef2Of iv))).hi) := by rw [efOf_fun]

theorem vlnOf_app (iv : IvData) (l : ℕ) : vlnOf iv l = (vsmul (ctxOf iv) (nrm2Of iv l) (VFOf iv)[l]!) := by rw [vlnOf_fun]

theorem bvOf_app (iv : IvData) (l : ℕ) : bvOf iv l = (umul (beta (ctOf iv) (vrange (ctxOf iv) (vlnOf iv l)).absMax) (scOf iv)) := by rw [bvOf_fun]

theorem thDKOf_app (iv : IvData) (k : ℕ) : thDKOf iv k = ((SI.pt (frRk iv k) / SI.pt (gapOf iv k) / sqdOf iv k).hi) := by rw [thDKOf_fun]

theorem schurOf_app (iv : IvData) (k : ℕ) : schurOf iv k = ((cQ2Of iv / (SI.pt (lloOf iv k) - SI.pt (tausOf iv)) / SI.pt (gapOf iv k)).hi) := by rw [schurOf_fun]

theorem thTrOf_app (iv : IvData) (k : ℕ) : thTrOf iv k = (
    ((SI.pt (bvOf iv k) + SI.pt (cQsOf iv) * (SI.pt (thDKOf iv k) + SI.pt (schurOf iv k))) / (SI.pt (lloOf iv k) - SI.pt (tausOf iv)) +
      SI.pt (schurOf iv k)).hi
  ) := by rw [thTrOf_fun]

theorem thetaOf_app (iv : IvData) (k : ℕ) : thetaOf iv k = (thDKOf iv k + thTrOf iv k) := by rw [thetaOf_fun]

theorem resBOf_app (iv : IvData) : resBOf iv = (
    (SI.sqrt (SI.pt ((List.range' 0 3).foldl (fun a i => a + umul (rrOf iv (i + 1)) (rrOf iv (i + 1))) 0))).hi
  ) := by rw [resBOf_fun]

theorem deltaBOf_app (iv : IvData) : deltaBOf iv = (
    min (TM.lower (ctxOf iv) (lamTOf iv 0 - lamTOf iv 1)) (lloOf iv 3 - lam5fullOf iv) - 2 * resBOf iv
  ) := by rw [deltaBOf_fun]

theorem angleOk_app (iv : IvData) : angleOk iv = (decide (deltaBOf iv > 0) && decide (2 * efOf iv < SQ)) := by rw [angleOk_fun]

theorem s1efOf_app (iv : IvData) : s1efOf iv = (SI.sqrt (SI.one - SI.pt (efOf iv))) := by rw [s1efOf_fun]

theorem thBDKOf_app (iv : IvData) : thBDKOf iv = ((SI.pt (resBOf iv) / s1efOf iv / SI.pt (deltaBOf iv)).hi) := by rw [thBDKOf_fun]

theorem schurBOf_app (iv : IvData) : schurBOf iv = ((cQ2Of iv / (SI.pt (lloOf iv 3) - SI.pt (tausOf iv)) / SI.pt (deltaBOf iv)).hi) := by rw [schurBOf_fun]

theorem bBOf_app (iv : IvData) : bBOf iv = (
    (SI.sqrt (SI.pt ((List.range' 0 3).foldl (fun a i => a + umul (bvOf iv (i + 1)) (bvOf iv (i + 1))) 0)) / s1efOf iv).hi
  ) := by rw [bBOf_fun]

theorem thBtrOf_app (iv : IvData) : thBtrOf iv = (
    ((SI.pt (bBOf iv) + SI.pt (cQsOf iv) * (SI.pt (thBDKOf iv) + SI.pt (schurBOf iv))) / (SI.pt (lloOf iv 3) - SI.pt (tausOf iv)) +
      SI.pt (schurBOf iv)).hi
  ) := by rw [thBtrOf_fun]

theorem r21Of_app (iv : IvData) : r21Of iv = ((SI.pt (lhiOf iv 1) / SI.pt (lloOf iv 0)).hi) := by rw [r21Of_fun]

theorem r51_4Of_app (iv : IvData) : r51_4Of iv = ((SI.pt (lam5fullOf iv) / SI.pt (lloOf iv 3)).hi) := by rw [r51_4Of_fun]

theorem r51_3Of_app (iv : IvData) : r51_3Of iv = ((SI.pt (lam5fullOf iv) / SI.pt (lloOf iv 2)).hi) := by rw [r51_3Of_fun]

theorem x22_4Of_app (iv : IvData) : x22_4Of iv = ((SI.pt (lhiOf iv 1) * SI.pt (lhiOf iv 1) / SI.pt (lloOf iv 0) / SI.pt (lloOf iv 3)).hi) := by rw [x22_4Of_fun]

theorem x22_3Of_app (iv : IvData) : x22_3Of iv = ((SI.pt (lhiOf iv 1) * SI.pt (lhiOf iv 1) / SI.pt (lloOf iv 0) / SI.pt (lloOf iv 2)).hi) := by rw [x22_3Of_fun]

theorem mkDTOf_app (iv : IvData) (lab : Array Nat) : mkDTOf iv lab = (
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
  ) := by rw [mkDTOf_fun]

theorem rtOf_app (iv : IvData) : rtOf iv = (#[mkDTOf iv (stOf iv).t, mkDTOf iv (stOf iv).h, mkDTOf iv (stOf iv).b]) := by rw [rtOf_fun]

theorem rmaxOf_app (iv : IvData) : rmaxOf iv = (
    let H : SI := SI.pt (G2Num.L5.hQ iv)
    (Array.range ((cfOf iv).LL + 1)).foldl (fun a l =>
      max a (SI.magI (B0Of iv).r[l]! + H * (SI.magI (B0Of iv).r1[l]! + H * (SI.magI (B0Of iv).r2[l]! + H * SI.magI (BIOf iv).r3[l]!))).hi) 0
  ) := by rw [rmaxOf_fun]

theorem swlOf_app (iv : IvData) : swlOf iv = ((Array.range ((cfOf iv).LL + 1)).map (fun l => SI.sqrt (B0Of iv).W[l]!)) := by rw [swlOf_fun]

theorem gSOf_app (iv : IvData) (x y z : Nat) : gSOf iv x y z = (
    if iv.model == 3 then (let g := G2Num.SixJ.gFacP (G2Num.SixJ.factTable (3 * (cfOf iv).LL + 2)) Q x y z; ⟨g.1, g.2⟩) else SI.one
  ) := by rw [gSOf_fun]

theorem rbmOf_app (iv : IvData) (x : Array SI) (s : Nat) : rbmOf iv x s = (
    (SI.smulN 3 x[(stOf iv).t[s]!]! + x[(stOf iv).h[s]!]! + SI.smulN 3 x[(stOf iv).b[s]!]!).divN 2
  ) := by rw [rbmOf_fun]

theorem bvalsOf_app (iv : IvData) : bvalsOf iv = (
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
  ) := by rw [bvalsOf_fun]

theorem bvtOf_app (iv : IvData) : bvtOf iv = (
    ⟨ivecOfSI ((bvalsOf iv).map (·[0]!)), ivecOfSI ((bvalsOf iv).map (·[1]!)), ivecOfSI ((bvalsOf iv).map (·[2]!)),
      ivecOfSI ((bvalsOf iv).map (·[3]!))⟩
  ) := by rw [bvtOf_fun]

theorem sq0Of_app (iv : IvData) : sq0Of iv = (TM.sqrt (ctxOf iv) (frDen iv 0)) := by rw [sq0Of_fun]

theorem phi0Of_app (iv : IvData) : phi0Of iv = (vsmul (ctxOf iv) (nrm2Of iv 0) (VFOf iv)[0]!) := by rw [phi0Of_fun]

theorem qpolyC_app (c : Ctx) (nn : TM) : qpolyC c nn = (
    if !(TM.rangeNZ c nn) then none else
    let iv' := TM.inv c nn
    let q : TM := ⟨SI.pt (TM.mid iv'.a0), SI.pt (TM.mid iv'.a1), SI.pt (TM.mid iv'.a2), SI.zero⟩
    if TM.lower c q > 0 then some q else none
  ) := by rw [qpolyC_fun]

theorem clsOf_app (iv : IvData) (s : ItSt) : clsOf iv s = (
    ((List.range' 0 3).flatMap (fun tau => (List.range' 0 (II + 2)).map (fun i =>
        (tau, i, s.1[i]!, vdm (ctxOf iv) (rtOf iv)[tau]! s.1[i]!))) ++
      [((3 : Nat), (1 : Nat)), (4, 2)].flatMap (fun vk => (List.range' 1 (II + 1)).map (fun j =>
        (vk.1, j, s.1[j]!, vsmul (ctxOf iv) s.2.1[j]! ((s.2.2.2[j - 1]!)[vk.2]!))))).toArray
  ) := by rw [clsOf_fun]

theorem thqOf_app (iv : IvData) : thqOf iv = (
    (SI.sqrt (SI.pt ((List.range' 0 4).foldl (fun a k => a + umul (thetaOf iv k) (thetaOf iv k)) 0)) / s1efOf iv).hi
  ) := by rw [thqOf_fun]

theorem thBOf_app (iv : IvData) : thBOf iv = (thBDKOf iv + thBtrOf iv) := by rw [thBOf_fun]

theorem efBOf_app (iv : IvData) : efBOf iv = ((SI.pt (efOf iv) * (SI.one + SI.pt (efOf iv)) / (SI.one - SI.pt (efOf iv))).hi) := by rw [efBOf_fun]

theorem classDataOf_app (iv : IvData) (s : ItSt) (cl : Nat × Nat × VT × VT) : classDataOf iv s cl = (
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
  ) := by rw [classDataOf_fun]

theorem data0Of_app (iv : IvData) (s : ItSt) : data0Of iv s = ((clsOf iv s).mapM (classDataOf iv s)) := by rw [data0Of_fun]

theorem eps0Of_app (data : Array CData) : eps0Of data = (data.foldl (fun a d => if d.pos == 0 then max a d.neps else a) 0) := by rw [eps0Of_fun]

theorem u0bOf_app (iv : IvData) : u0bOf iv = (
    TM.lower (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) (bvtOf iv)) - umul (umul sq2C (thetaOf iv 0)) (vnorm (ctxOf iv) (bvtOf iv))
  ) := by rw [u0bOf_fun]

theorem rhoOf_app (iv : IvData) : rhoOf iv = ((SI.one + cQ2Of iv / (SI.pt (lloOf iv 0) - SI.pt (tausOf iv)) / SI.pt (lloOf iv 0)).hi) := by rw [rhoOf_fun]

theorem bxOf_app (iv : IvData) (s : ItSt) (j : ℕ) : bxOf iv s j = (
    let c := ctxOf iv
    let cxl := TM.lower c (vdot c (phi0Of iv) s.1[j]!) - umul (umul sq2C (thetaOf iv 0)) (vnorm c s.1[j]!)
    if cxl > 0 then (SI.pt (umul (beta (ctOf iv) (vrange c s.1[j]!).absMax) (scOf iv)) / SI.pt cxl).hi else SI.BIG
  ) := by rw [bxOf_fun]

theorem rhoPowOf_app (iv : IvData) (k : ℕ) : rhoPowOf iv k = ((Array.range k).foldl (fun a _ => umul a (rhoOf iv)) SQ) := by rw [rhoPowOf_fun]

theorem trelAOf_app (iv : IvData) (s : ItSt) : trelAOf iv s = (
    (SI.pt ((Array.range (II + 2)).foldl (fun a j => a + umul (rhoPowOf iv (II + 2 - 1 - j)) (bxOf iv s j)) 0) / SI.pt (lloOf iv 0)).hi
  ) := by rw [trelAOf_fun]

theorem ebsOf_app (iv : IvData) : ebsOf iv = ((expPt (cdQ (SI.mag (kbOf iv) * G2Num.L5.hQ iv))).hi) := by rw [ebsOf_fun]

theorem trelBOf_app (iv : IvData) : trelBOf iv = ((SI.pt (umul (umul (rhoPowOf iv (II + 2)) (tcC iv).Qb) (ebsOf iv)) / SI.pt (u0bOf iv)).hi) := by rw [trelBOf_fun]

theorem trelOf_app (iv : IvData) (s : ItSt) : trelOf iv s = (trelAOf iv s + trelBOf iv) := by rw [trelOf_fun]

theorem kap0Of_app (iv : IvData) (data : Array CData) : kap0Of iv data = ((SI.one - SI.pt (thTrOf iv 0) * (SI.one + SI.pt (eps0Of data))).lo) := by rw [kap0Of_fun]

theorem yv0Of_app (iv : IvData) (data : Array CData) : yv0Of iv data = (((SI.one + SI.pt (eps0Of data)) / SI.pt (kap0Of iv data)).hi) := by rw [yv0Of_fun]

theorem dyOf_app (iv : IvData) (s : ItSt) (data : Array CData) : dyOf iv s data = (
    (SI.pt (trelOf iv s) * (SI.one + SI.pt (yv0Of iv data)) / (SI.pt (kap0Of iv data) - SI.pt (trelOf iv s))).hi
  ) := by rw [dyOf_fun]

theorem rQmOf_app (iv : IvData) : rQmOf iv = (max (rmaxOf iv) (tcC iv).rQ) := by rw [rQmOf_fun]

theorem rTfOf_app (iv : IvData) : rTfOf iv = ((SI.pt (rQmOf iv) * (SI.one + (SI.pt (cQsOf iv) + SI.pt (tausOf iv)) / SI.pt (lloOf iv 0))).hi) := by rw [rTfOf_fun]

theorem RdLrawOf_app (iv : IvData) (s : ItSt) : RdLrawOf iv s = (
    (SI.pt (rTfOf iv) * SI.pt (rhoOf iv) * SI.pt (trelAOf iv s) +
      SI.pt (max (tcC iv).RQb (umul (umul (rTfOf iv) (rhoPowOf iv (II + 2))) (tcC iv).Qb)) * SI.pt (ebsOf iv) / SI.pt (u0bOf iv)).hi
  ) := by rw [RdLrawOf_fun]

theorem RdYOf_app (iv : IvData) (s : ItSt) (data : Array CData) : RdYOf iv s data = (
    ((SI.pt (RdLrawOf iv s) + SI.pt (rmaxOf iv) * SI.pt (yv0Of iv data) * SI.pt (trelOf iv s)) /
      (SI.pt (kap0Of iv data) - SI.pt (trelOf iv s))).hi
  ) := by rw [RdYOf_fun]

theorem eps0fOf_app (iv : IvData) (s : ItSt) (data : Array CData) : eps0fOf iv s data = (eps0Of data + dyOf iv s data) := by rw [eps0fOf_fun]

theorem veOf_app (iv : IvData) (s : ItSt) (data : Array CData) : veOf iv s data = (SI.one - SI.pt (thetaOf iv 0) - SI.pt (eps0fOf iv s data)) := by rw [veOf_fun]

theorem deneOf_app (iv : IvData) (s : ItSt) (data : Array CData) : deneOf iv s data = ((veOf iv s data * veOf iv s data).lo) := by rw [deneOf_fun]

theorem r21POf_app (iv : IvData) (k : ℕ) : r21POf iv k = ((Array.range k).foldl (fun a _ => umul a (r21Of iv)) SQ) := by rw [r21POf_fun]

theorem thtr0Of_app (iv : IvData) : thtr0Of iv = ((SI.pt (thTrOf iv 0) / (SI.one - SI.pt (thTrOf iv 0))).hi) := by rw [thtr0Of_fun]

theorem geoOf_app (iv : IvData) (s : ItSt) (data : Array CData) (i : ℕ) : geoOf iv s data i = (
    (SI.smulN 2 (SI.one + SI.pt (eps0fOf iv s data)) * SI.pt (r21POf iv i) * SI.pt (eps0fOf iv s data) / SI.pt (deneOf iv s data) +
      SI.pt (thtr0Of iv)).hi
  ) := by rw [geoOf_fun]

theorem truncClassOk_app (iv : IvData) (s : ItSt) (data : Array CData) : truncClassOk iv s data = (
    decide (u0bOf iv > 0) && decide (2 * (kap0Of iv data - trelOf iv s) > SQ) && decide (kap0Of iv data > 0) &&
      decide ((veOf iv s data).lo > 0) && decide (2 * deneOf iv s data > SQ) && decide ((SI.one - SI.pt (thTrOf iv 0)).lo > 0)
  ) := by rw [truncClassOk_fun]

theorem data1Of_app (iv : IvData) (s : ItSt) (data : Array CData) : data1Of iv s data = (
    data.map (fun d => { d with neps := min d.neps (geoOf iv s data d.pos) })
  ) := by rw [data1Of_fun]

theorem RqOf_app (iv : IvData) : RqOf iv = (
    (List.range' 0 4).foldl (fun a l => (List.range' 0 3).foldl (fun a tau =>
      max a (vnorm (ctxOf iv) (vdm (ctxOf iv) (rtOf iv)[tau]! (vlnOf iv l)) + umul (umul (rmaxOf iv) sq2C) (thetaOf iv l) +
        (SI.pt (rQmOf iv) * (SI.pt (cQsOf iv) + SI.pt (tausOf iv)) / SI.pt (lloOf iv l)).hi)) a) 0
  ) := by rw [RqOf_fun]

theorem TqaOf_app (iv : IvData) : TqaOf iv = (
    (List.range' 0 4).foldl (fun a l =>
      let res := (vtmv (ctxOf iv) (PTOf iv) (BLOf iv) #[Kind.TX, Kind.TY] (vlnOf iv l)).1
      (List.range' 0 2).foldl (fun a q =>
        max a (vnorm (ctxOf iv) res[q]! + umul (umul (lhiOf iv 0) sq2C) (thetaOf iv l) + 2 * cQsOf iv)) a) 0
  ) := by rw [TqaOf_fun]

theorem nfzhOf_app (iv : IvData) (s : ItSt) (data : Array CData) : nfzhOf iv s data = (
    umul (RdYOf iv s data) (SQ + yv0Of iv data + dyOf iv s data) + umul (umul (RqOf iv) (yv0Of iv data)) (dyOf iv s data)
  ) := by rw [nfzhOf_fun]

theorem tfzhOf_app (iv : IvData) (s : ItSt) (data : Array CData) : tfzhOf iv s data = (
    min (nfzhOf iv s data) (umul (umul (dyOf iv s data) (RqOf iv)) (SQ + geoOf iv s data 0 + dyOf iv s data + yv0Of iv data))
  ) := by rw [tfzhOf_fun]

theorem yvfOf_app (iv : IvData) (s : ItSt) (data : Array CData) : yvfOf iv s data = (SQ + geoOf iv s data 0 + umul sq2C (thetaOf iv 0)) := by rw [yvfOf_fun]

theorem afrOf_app (iv : IvData) (s : ItSt) : afrOf iv s = (
    (Array.range (II + 1)).foldl (fun a j => min a (TM.lower (ctxOf iv) s.2.2.1[j + 1]!)) SI.BIG
  ) := by rw [afrOf_fun]

theorem dAlOf_app (iv : IvData) (s : ItSt) (data : Array CData) : dAlOf iv s data = (SI.one + SI.pt (umul (umul sq2C (thetaOf iv 0)) (yvfOf iv s data))) := by rw [dAlOf_fun]

theorem aloOf_app (iv : IvData) (s : ItSt) (data : Array CData) : aloOf iv s data = (
    ((SI.pt (afrOf iv s) - SI.pt (umul (umul (umul sq2C (thetaOf iv 0)) (lhiOf iv 0)) (yvfOf iv s data))) / dAlOf iv s data).lo
  ) := by rw [aloOf_fun]

theorem bxmaxOf_app (iv : IvData) (s : ItSt) : bxmaxOf iv s = ((Array.range (II + 1)).foldl (fun a j => max a (bxOf iv s j)) 0) := by rw [bxmaxOf_fun]

theorem d1Of_app (iv : IvData) (s : ItSt) (data : Array CData) : d1Of iv s data = (
    umul (lhiOf iv 0) (dyOf iv s data) + (SI.pt (bxmaxOf iv s) / SI.pt (kap0Of iv data)).hi
  ) := by rw [d1Of_fun]

theorem dEOf_app (iv : IvData) (s : ItSt) (data : Array CData) : dEOf iv s data = (umul (lhiOf iv 0) (dyOf iv s data) + umul (2 * cQsOf iv) (yv0Of iv data)) := by rw [dEOf_fun]

theorem amOf_app (iv : IvData) (s : ItSt) (data : Array CData) : amOf iv s data = (aloOf iv s data - d1Of iv s data) := by rw [amOf_fun]

theorem vertNormOk_app (iv : IvData) (s : ItSt) (data : Array CData) : vertNormOk iv s data = (
    decide ((dAlOf iv s data).lo > 0) && decide (amOf iv s data > 0) && decide (aloOf iv s data > 0)
  ) := by rw [vertNormOk_fun]

theorem nfzvOf_app (iv : IvData) (s : ItSt) (data : Array CData) : nfzvOf iv s data = (
    let L1n := umul (lhiOf iv 0) (yv0Of iv data)
    let LEn := umul (lhiOf iv 0) (yv0Of iv data)
    let eabs := umul (TqaOf iv) (yv0Of iv data)
    let Ai := SI.pt (aloOf iv s data)
    let Mi := SI.pt (amOf iv s data)
    let D1 := SI.pt (d1Of iv s data)
    let DE := SI.pt (dEOf iv s data)
    (DE / Mi + SI.pt LEn * D1 / Ai / Mi + DE * (SI.pt L1n + D1) / Mi / Mi + SI.pt eabs * D1 / Mi / Mi
      + SI.pt eabs * SI.pt L1n * D1 * (SI.smulN 2 Ai + D1) / Ai / Ai / Mi / Mi).hi
  ) := by rw [nfzvOf_fun]

theorem dvvOf_app (iv : IvData) (s : ItSt) (data : Array CData) : dvvOf iv s data = (
    let L1n := umul (lhiOf iv 0) (yv0Of iv data)
    let LEn := umul (lhiOf iv 0) (yv0Of iv data)
    let Ai := SI.pt (aloOf iv s data)
    let Mi := SI.pt (amOf iv s data)
    let D1 := SI.pt (d1Of iv s data)
    let DE := SI.pt (dEOf iv s data)
    (((D1 + SI.pt L1n * D1 / Ai) / Mi).hi, ((DE + SI.pt LEn * D1 / Ai) / Mi).hi)
  ) := by rw [dvvOf_fun]

theorem edOf_app (iv : IvData) (s : ItSt) (data : Array CData) : edOf iv s data = (
    (SI.smulN 2 (SI.one + SI.pt (eps0fOf iv s data)) * SI.pt (r21POf iv (II + 1) + r21POf iv (II + 2)) * SI.pt (eps0fOf iv s data) /
      SI.pt (deneOf iv s data)).hi
  ) := by rw [edOf_fun]

theorem edvOf_app (iv : IvData) (s : ItSt) (data : Array CData) : edvOf iv s data = (
    (SI.smulN 2 (SI.one + SI.pt (eps0fOf iv s data)) * SI.pt (r21POf iv II + r21POf iv (II + 1)) * SI.pt (eps0fOf iv s data) /
      SI.pt (deneOf iv s data)).hi
  ) := by rw [edvOf_fun]

theorem yhOf_app (iv : IvData) (s : ItSt) (data : Array CData) : yhOf iv s data = (SQ + geoOf iv s data (II + 1) + umul sq2C (thetaOf iv 0)) := by rw [yhOf_fun]

theorem yvOf_app (iv : IvData) (s : ItSt) (data : Array CData) : yvOf iv s data = (SQ + geoOf iv s data II + umul sq2C (thetaOf iv 0)) := by rw [yvOf_fun]

theorem deepOf_app (iv : IvData) (s : ItSt) (data : Array CData) (arep : Int) : deepOf iv s data arep = (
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
  ) := by rw [deepOf_fun]

theorem dRyOf_app (iv : IvData) (s : ItSt) (data : Array CData) (av amv : Int) : dRyOf iv s data av amv = (
    (SI.pt (rTfOf iv) * SI.pt (lhiOf iv 0) / SI.pt amv * (SI.one + SI.pt (lhiOf iv 0) * SI.pt (yvOf iv s data) / SI.pt av) *
      SI.pt (edvOf iv s data)).hi
  ) := by rw [dRyOf_fun]

theorem etahOf_app (iv : IvData) (s : ItSt) (data : Array CData) (av amv : Int) : etahOf iv s data av amv = (
    umul (dRyOf iv s data av amv) (SQ + yhOf iv s data + edOf iv s data) +
      (SI.pt (rTfOf iv) * SI.pt (lhiOf iv 0) * SI.pt (yvOf iv s data) / SI.pt av * SI.pt (edOf iv s data)).hi
  ) := by rw [etahOf_fun]

theorem dataFOf_app (iv : IvData) (s : ItSt) (data : Array CData) (etav av amv : Int) : dataFOf iv s data etav av amv = (
    let d1 := data1Of iv s data
    d1.map (fun d =>
      let vert := d.typ ≥ 3
      let etad := if d.pos == II + 1 then (if vert then etav else etahOf iv s data av amv) else 0
      let tfz := if vert then nfzvOf iv s data else tfzhOf iv s data
      let nfz := if vert then nfzvOf iv s data else nfzhOf iv s data
      { d with al := d.al.map (fun a => TM.addball a (tfz + etad)), nut := d.nut + nfz + etad, q5 := d.q5 + nfz + etad,
               dB := d.du + nfz + etad, neps := (if d.pos == II + 1 then geoOf iv s data (II + 1) else d.neps) + dyOf iv s data })
  ) := by rw [dataFOf_fun]

theorem sgnC_app (x : Int) : sgnC x = (if x ≥ 0 then 1 else -1) := by rw [sgnC_fun]

theorem findCOf_app (data : Array CData) (typ pos : Nat) : findCOf data typ pos = ((data.find? (fun d => d.typ == typ && d.pos == pos)).getD default) := by rw [findCOf_fun]

theorem s2Of_app (data : Array CData) : s2Of data = (sgnC (TM.mid (findCOf data 0 0).al[0]!.a0)) := by rw [s2Of_fun]

theorem s4Of_app (data : Array CData) : s4Of data = (sgnC (TM.mid (findCOf data 0 0).al[2]!.a0)) := by rw [s4Of_fun]

theorem s3Of_app (data : Array CData) : s3Of data = (sgnC (TM.mid (findCOf data 0 (II + 1)).al[1]!.a0)) := by rw [s3Of_fun]

theorem ok2Of_app (c : Ctx) (data : Array CData) : ok2Of c data = (data.all (fun d => decide (TM.lower c (TM.smulN (s2Of data) d.al[0]!) > 0))) := by rw [ok2Of_fun]

theorem ok4Of_app (c : Ctx) (data : Array CData) : ok4Of c data = (data.all (fun d => decide (TM.lower c (TM.smulN (s4Of data) d.al[2]!) > 0))) := by rw [ok4Of_fun]

theorem ok3Of_app (c : Ctx) (data : Array CData) : ok3Of c data = (
    data.all (fun d => sideOf d.typ == 0 || decide (TM.lower c (TM.smulN (s3Of data * sideOf d.typ) d.al[1]!) > 0))
  ) := by rw [ok3Of_fun]

theorem pairOf_app (iv : IvData) (s : ItSt) (data : Array CData) (dX dY : CData) : pairOf iv s data dX dY = (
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
  ) := by rw [pairOf_fun]

theorem pairLoopOf_app (iv : IvData) (s : ItSt) (data : Array CData) : pairLoopOf iv s data = (
    (List.range' 0 data.size).foldl (fun acc iX => (List.range' 0 data.size).foldl (fun acc iY =>
      let pr := pairOf iv s data data[iX]! data[iY]!
      let (wF0, wpp, wsame, m0, need) := acc
      let wF0 := if pr.opp then min wF0 pr.F0 else wF0
      let wpp := if pr.opp then min wpp pr.pp else wpp
      let wsame := if pr.opp then wsame else min wsame pr.base
      (wF0, wpp, wsame, max m0 pr.m, if pr.m > 0 then need.push (iX, iY, if pr.base > 0 then pr.m else 99) else need)) acc)
      (SI.BIG, SI.BIG, SI.BIG, 0, #[])
  ) := by rw [pairLoopOf_fun]

theorem devOf_app (iv : IvData) (s : ItSt) (data0 data : Array CData) (etav av amv : Int) (i : ℕ) : devOf iv s data0 data etav av amv i = (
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
  ) := by rw [devOf_fun]

theorem negcOf_app (iv : IvData) (s : ItSt) (data0 : Array CData) : negcOf iv s data0 = (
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
  ) := by rw [negcOf_fun]

theorem parOf_app (iv : IvData) : parOf iv = (TM.upper (ctxOf iv) (vdot (ctxOf iv) (vlnOf iv 2) ((vlnOf iv 2).perm (stOf iv).flip))) := by rw [parOf_fun]


end G2Num.M0d
