/-
G2Num.M0d_D (kernel-only; M0 for core 5d, part D: stage 10): every field of core 5d's record R6 for an iteration state s and class data
data, the functions of the deep classes, the deep loop deepFold5 and the final class data dataF5 equal the mirror definitions of the same
names (G2Num.Cert5c) at the mirror's values. Same method as parts A-C. In the deep loop the two definitions use different matchers;
deepOf iv s data is generalized to a variable before the two folds are compared, since the kernel compares two matcher
applications by iota on the discriminant, and whnf of a specialized deepOf runs into a square-root divisor (deep recursion).
-/
import G2Num.M0d_C

set_option autoImplicit false

namespace G2Num.M0d

open G2Num.PilotF5c G2Num.Cert5c G2Num.PilotF5d

/- as in M0d_C: the elaborator must not evaluate interval divisions or products over symbolic records; the kernel ignores this. -/
attribute [local irreducible] SI.div SI.mul

abbrev E6 (iv : IvData) (s : ItSt5) (data : Array CData) : R6 := r6Of (E5 iv) s data

theorem eps05_eq : eps05 = eps0Of := by
  funext data
  rw [eps05_def, eps0Of_app]

/-! ### stage 10 record (generic) -/

section
variable (e : R5) (s : ItSt5) (data : Array CData)

theorem r6_p : (r6Of e s data).p = e := rfl
theorem r6_s : (r6Of e s data).s = s := rfl
theorem r6_data : (r6Of e s data).data = data := rfl
theorem r6_bxA : (r6Of e s data).bxA = (Array.range (II + 2)).map (fun j => bx5 e s j) := rfl
theorem r6_trelA : (r6Of e s data).trelA = (SI.pt ((Array.range (II + 2)).foldl (fun a j => a + umul (rhoPow5 e.rho (II + 2 - 1 - j))
    (if j < II + 2 then (r6Of e s data).bxA[j]! else bx5 e s j)) 0) / SI.pt (lloF e.p.p 0)).hi := rfl
theorem r6_trel : (r6Of e s data).trel =
    (r6Of e s data).trelA + (SI.pt (umul (umul (rhoPow5 e.rho (II + 2)) e.p.p.tc.Qb) e.ebs) / SI.pt e.u0b).hi := rfl
theorem r6_kap0 : (r6Of e s data).kap0 = (SI.one - SI.pt (thTrF e.p 0) * (SI.one + SI.pt (eps05 data))).lo := rfl
theorem r6_yv0 : (r6Of e s data).yv0 = ((SI.one + SI.pt (eps05 data)) / SI.pt (r6Of e s data).kap0).hi := rfl
theorem r6_dy : (r6Of e s data).dy = (SI.pt (r6Of e s data).trel * (SI.one + SI.pt (r6Of e s data).yv0) /
    (SI.pt (r6Of e s data).kap0 - SI.pt (r6Of e s data).trel)).hi := rfl
theorem r6_RdY : (r6Of e s data).RdY = ((SI.pt (SI.pt e.rTf * SI.pt e.rho * SI.pt (r6Of e s data).trelA +
    SI.pt (max e.p.p.tc.RQb (umul (umul e.rTf (rhoPow5 e.rho (II + 2))) e.p.p.tc.Qb)) * SI.pt e.ebs / SI.pt e.u0b).hi +
    SI.pt e.rmax * SI.pt (r6Of e s data).yv0 * SI.pt (r6Of e s data).trel) /
    (SI.pt (r6Of e s data).kap0 - SI.pt (r6Of e s data).trel)).hi := rfl
theorem r6_eps0f : (r6Of e s data).eps0f = eps05 data + (r6Of e s data).dy := rfl
theorem r6_dene : (r6Of e s data).dene = ((SI.one - SI.pt (thetaF e.p 0) - SI.pt (r6Of e s data).eps0f) *
    (SI.one - SI.pt (thetaF e.p 0) - SI.pt (r6Of e s data).eps0f)).lo := rfl
theorem r6_ed : (r6Of e s data).ed = (SI.smulN 2 (SI.one + SI.pt (r6Of e s data).eps0f) *
    SI.pt (r21P5 (r215 e.p) (II + 1) + r21P5 (r215 e.p) (II + 2)) * SI.pt (r6Of e s data).eps0f / SI.pt (r6Of e s data).dene).hi := rfl
theorem r6_edv : (r6Of e s data).edv = (SI.smulN 2 (SI.one + SI.pt (r6Of e s data).eps0f) *
    SI.pt (r21P5 (r215 e.p) II + r21P5 (r215 e.p) (II + 1)) * SI.pt (r6Of e s data).eps0f / SI.pt (r6Of e s data).dene).hi := rfl
theorem r6_alo : (r6Of e s data).alo = ((SI.pt ((Array.range (II + 1)).foldl (fun a j => min a (TM.lower e.c s.2.2.1[j + 1]!)) SI.BIG) -
    SI.pt (umul (umul (umul sq2C5 (thetaF e.p 0)) e.lhi0) (yvf5 (r6Of e s data)))) / dAl5 (r6Of e s data)).lo := rfl
theorem r6_d1 : (r6Of e s data).d1 = umul e.lhi0 (r6Of e s data).dy +
    (SI.pt ((Array.range (II + 1)).foldl (fun a j => max a (if j < II + 2 then (r6Of e s data).bxA[j]! else bx5 e s j)) 0) /
      SI.pt (r6Of e s data).kap0).hi := rfl
theorem r6_am : (r6Of e s data).am = (r6Of e s data).alo - (r6Of e s data).d1 := rfl
theorem r6_dE : (r6Of e s data).dE = umul e.lhi0 (r6Of e s data).dy + umul (2 * e.p.p.cQs) (r6Of e s data).yv0 := rfl

theorem bxI (j : Nat) : (if j < II + 2 then (r6Of e s data).bxA[j]! else bx5 e s j) = bx5 e s j := by
  by_cases h : j < II + 2
  · rw [if_pos h, r6_bxA, grm _ h]
  · rw [if_neg h]

end

/-! ### stage 10: the mirror values -/

section
variable (iv : IvData) (s : ItSt5) (data : Array CData)

theorem rhoPow5_eq (k : Nat) : rhoPow5 (E5 iv).rho k = rhoPowOf iv k := by
  rw [rhoPow5_def, rho_eq, rhoPowOf_app]
theorem r21P5_eq (k : Nat) : r21P5 (r215 (E4 iv)) k = r21POf iv k := by
  rw [r21P5_def, r215_eq, r21POf_app]
theorem bx5_eq (j : Nat) : bx5 (E5 iv) s j = bxOf iv s j := by
  rw [bx5_def, c_eq, phi0_eq, r5_p, thetaF_eq, sq2C5_eq, ct5_eq, sc5_eq, bxOf_app]

theorem trelA_eq : (E6 iv s data).trelA = trelAOf iv s := by
  rw [r6_trelA, r5_p, r4_p, lloF_eq, trelAOf_app]
  simp only [bxI]
  simp only [rhoPow5_eq, bx5_eq]
theorem trel_eq : (E6 iv s data).trel = trelOf iv s := by
  rw [r6_trel, trelA_eq, rhoPow5_eq, r5_p, r4_p, tc_eq, ebs_eq, u0b_eq, ← trelBOf_app, trelOf_app]
theorem kap0_eq : (E6 iv s data).kap0 = kap0Of iv data := by
  rw [r6_kap0, r5_p, thTrF_eq, eps05_eq, kap0Of_app]
theorem yv0_eq : (E6 iv s data).yv0 = yv0Of iv data := by
  rw [r6_yv0, kap0_eq, eps05_eq, yv0Of_app]
theorem dy_eq : (E6 iv s data).dy = dyOf iv s data := by
  rw [r6_dy, trel_eq, yv0_eq, kap0_eq, dyOf_app]
theorem RdY_eq : (E6 iv s data).RdY = RdYOf iv s data := by
  rw [r6_RdY, rhoPow5_eq, trelA_eq, yv0_eq, trel_eq, kap0_eq, rTf_eq, rho_eq, r5_p, r4_p, tc_eq, ebs_eq, u0b_eq, rmax_eq,
    ← RdLrawOf_app, RdYOf_app]
theorem eps0f_eq : (E6 iv s data).eps0f = eps0fOf iv s data := by
  rw [r6_eps0f, dy_eq, eps05_eq, eps0fOf_app]
theorem dene_eq : (E6 iv s data).dene = deneOf iv s data := by
  rw [r6_dene, r5_p, thetaF_eq, eps0f_eq, ← veOf_app, deneOf_app]
theorem ed_eq : (E6 iv s data).ed = edOf iv s data := by
  rw [r6_ed, eps0f_eq, dene_eq, r5_p, r21P5_eq, r21P5_eq, edOf_app]
theorem edv_eq : (E6 iv s data).edv = edvOf iv s data := by
  rw [r6_edv, eps0f_eq, dene_eq, r5_p, r21P5_eq, r21P5_eq, edvOf_app]

theorem geo5_eq (i : Nat) : geo5 (E6 iv s data) i = geoOf iv s data i := by
  rw [geo5_def, eps0f_eq, dene_eq, r6_p, r5_p, r21P5_eq, thtr0_eq, geoOf_app]
theorem yvf5_eq : yvf5 (E6 iv s data) = yvfOf iv s data := by
  rw [yvf5_def, geo5_eq, r6_p, r5_p, thetaF_eq, sq2C5_eq, yvfOf_app]
theorem dAl5_eq : dAl5 (E6 iv s data) = dAlOf iv s data := by
  rw [dAl5_def, yvf5_eq, r6_p, r5_p, thetaF_eq, sq2C5_eq, dAlOf_app]
theorem alo_eq : (E6 iv s data).alo = aloOf iv s data := by
  rw [r6_alo, yvf5_eq, dAl5_eq, c_eq, r5_p, thetaF_eq, lhi0_eq, sq2C5_eq, ← afrOf_app, aloOf_app]
theorem d1_eq : (E6 iv s data).d1 = d1Of iv s data := by
  rw [r6_d1, lhi0_eq, dy_eq, kap0_eq, d1Of_app, bxmaxOf_app]
  simp only [bxI]
  simp only [bx5_eq]
theorem am_eq : (E6 iv s data).am = amOf iv s data := by
  rw [r6_am, alo_eq, d1_eq, amOf_app]
theorem dE_eq : (E6 iv s data).dE = dEOf iv s data := by
  rw [r6_dE, lhi0_eq, dy_eq, r5_p, r4_p, cQs_eq, yv0_eq, dEOf_app]

theorem ve5_eq : ve5 (E6 iv s data) = veOf iv s data := by
  rw [ve5_def, eps0f_eq, r6_p, r5_p, thetaF_eq, veOf_app]
theorem truncClassOk5_eq : truncClassOk5 (E6 iv s data) = truncClassOk iv s data := by
  rw [truncClassOk5_def, ve5_eq, kap0_eq, trel_eq, dene_eq, r6_p, u0b_eq, r5_p, thTrF_eq, truncClassOk_app]
theorem data15_eq : data15 (E6 iv s data) = data1Of iv s data := by
  rw [data15_def, r6_data, data1Of_app]
  simp only [geo5_eq]
theorem nfzh5_eq : nfzh5 (E6 iv s data) = nfzhOf iv s data := by
  rw [nfzh5_def, RdY_eq, yv0_eq, dy_eq, r6_p, Rq_eq, nfzhOf_app]
theorem tfzh5_eq : tfzh5 (E6 iv s data) = tfzhOf iv s data := by
  rw [tfzh5_def, nfzh5_eq, geo5_eq, dy_eq, yv0_eq, r6_p, Rq_eq, tfzhOf_app]
theorem vertNormOk5_eq : vertNormOk5 (E6 iv s data) = vertNormOk iv s data := by
  rw [vertNormOk5_def, dAl5_eq, am_eq, alo_eq, vertNormOk_app]
theorem nfzv5_eq : nfzv5 (E6 iv s data) = nfzvOf iv s data := by
  rw [nfzv5_def, yv0_eq, alo_eq, am_eq, d1_eq, dE_eq, r6_p, lhi0_eq, Tqa_eq, nfzvOf_app]
theorem dvv5_eq : dvv5 (E6 iv s data) = dvvOf iv s data := by
  rw [dvv5_def, yv0_eq, alo_eq, am_eq, d1_eq, dE_eq, r6_p, lhi0_eq, dvvOf_app]
theorem yh5_eq : yh5 (E6 iv s data) = yhOf iv s data := by
  rw [yh5_def, geo5_eq, r6_p, r5_p, thetaF_eq, sq2C5_eq, yhOf_app]
theorem yv5_eq : yv5 (E6 iv s data) = yvOf iv s data := by
  rw [yv5_def, geo5_eq, r6_p, r5_p, thetaF_eq, sq2C5_eq, yvOf_app]

theorem deep5_eq (arep : Int) : deep5 (E6 iv s data) arep = deepOf iv s data arep := by
  rw [deep5_def, yv5_eq, edv_eq, dy_eq, r6_p, lhi0_eq, r5_p, thetaF_eq, sq2C5_eq, deepOf_app]

theorem deepFold5_eq : deepFold5 (E6 iv s data) = deepFoldOf iv s data := by
  rw [deepFold5, deepFoldOf, r6_data]
  simp only [deep5_eq]
  generalize deepOf iv s data = g
  congr 1

theorem dRy5_eq (av amv : Int) : dRy5 (E6 iv s data) av amv = dRyOf iv s data av amv := by
  rw [dRy5_def, yv5_eq, edv_eq, r6_p, rTf_eq, lhi0_eq, dRyOf_app]
theorem etah5_eq (av amv : Int) : etah5 (E6 iv s data) av amv = etahOf iv s data av amv := by
  rw [etah5_def, dRy5_eq, yh5_eq, yv5_eq, ed_eq, r6_p, rTf_eq, lhi0_eq, etahOf_app]

theorem dataF5_eq (etav av amv : Int) : dataF5 (E6 iv s data) etav av amv = dataFOf iv s data etav av amv := by
  rw [dataF5_def, data15_eq, dataFOf_app]
  simp only [etah5_eq, nfzv5_eq, tfzh5_eq, nfzh5_eq, geo5_eq, dy_eq]

end

end G2Num.M0d
