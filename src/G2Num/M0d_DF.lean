-- G2Num.M0d_DF: N3F copy of G2Num.M0d_D (the rename map: the dependency scan-dependent declarations kept and renamed, all others dropped (imported from G2Num.M0d_D), imports re-pointed, bIt expression replaced; the inverse transform gives back the source.
/-
G2Num.M0d_D (kernel-only; M0 for core 5d, part D: stage 10): every field of core 5d's record R6 for an iteration state s and class data
data, the functions of the deep classes, the deep loop deepFold5 and the final class data dataF5 equal the mirror definitions of the same
names (G2Num.Cert5c) at the mirror's values. Same method as parts A-C. In the deep loop the two definitions use different matchers;
deepOfF iv s data is generalized to a variable before the two folds are compared, since the kernel compares two matcher
applications by iota on the discriminant, and whnf of a specialized deepOfF runs into a square-root divisor (deep recursion).
-/
import G2Num.M0d_CF
import G2Num.M0d_D

set_option autoImplicit false

namespace G2Num.M0d

open G2Num.PilotF5c G2Num.Cert5c G2Num.PilotF5d

/- as in M0d_C: the elaborator must not evaluate interval divisions or products over symbolic records; the kernel ignores this. -/
attribute [local irreducible] SI.div SI.mul

abbrev E6F (iv : IvData) (s : ItSt5) (data : Array CData) : R6 := r6Of (E5F iv) s data


/-! ### stage 10 record (generic) -/

section
variable (e : R5) (s : ItSt5) (data : Array CData)



end

/-! ### stage 10: the mirror values -/

section
variable (iv : IvData) (s : ItSt5) (data : Array CData)

theorem rhoPow5_eqF (k : Nat) : rhoPow5 (E5F iv).rho k = rhoPowOf iv k := by
  rw [rhoPow5_def, rho_eqF, rhoPowOf_app]
theorem bx5_eqF (j : Nat) : bx5 (E5F iv) s j = bxOf iv s j := by
  rw [bx5_def, c_eqF, phi0_eqF, r5_pF, thetaF_eq, sq2C5_eq, ct5_eqF, sc5_eqF, bxOf_app]

theorem trelA_eqF : (E6F iv s data).trelA = trelAOf iv s := by
  rw [r6_trelA, r5_pF, r4_p, lloF_eq, trelAOf_app]
  simp only [bxI]
  simp only [rhoPow5_eqF, bx5_eqF]
theorem trel_eqF : (E6F iv s data).trel = trelOfF iv s := by
  rw [r6_trel, trelA_eqF, rhoPow5_eqF, r5_pF, r4_p, tc_eq, ebs_eqF, u0b_eqF, ← trelBOf_appF, trelOf_appF]
theorem kap0_eqF : (E6F iv s data).kap0 = kap0Of iv data := by
  rw [r6_kap0, r5_pF, thTrF_eq, eps05_eq, kap0Of_app]
theorem yv0_eqF : (E6F iv s data).yv0 = yv0Of iv data := by
  rw [r6_yv0, kap0_eqF, eps05_eq, yv0Of_app]
theorem dy_eqF : (E6F iv s data).dy = dyOfF iv s data := by
  rw [r6_dy, trel_eqF, yv0_eqF, kap0_eqF, dyOf_appF]
theorem RdY_eqF : (E6F iv s data).RdY = RdYOfF iv s data := by
  rw [r6_RdY, rhoPow5_eqF, trelA_eqF, yv0_eqF, trel_eqF, kap0_eqF, rTf_eqF, rho_eqF, r5_pF, r4_p, tc_eq, ebs_eqF, u0b_eqF, rmax_eqF,
    ← RdLrawOf_appF, RdYOf_appF]
theorem eps0f_eqF : (E6F iv s data).eps0f = eps0fOfF iv s data := by
  rw [r6_eps0f, dy_eqF, eps05_eq, eps0fOf_appF]
theorem dene_eqF : (E6F iv s data).dene = deneOfF iv s data := by
  rw [r6_dene, r5_pF, thetaF_eq, eps0f_eqF, ← veOf_appF, deneOf_appF]
theorem ed_eqF : (E6F iv s data).ed = edOfF iv s data := by
  rw [r6_ed, eps0f_eqF, dene_eqF, r5_pF, r21P5_eq, r21P5_eq, edOf_appF]
theorem edv_eqF : (E6F iv s data).edv = edvOfF iv s data := by
  rw [r6_edv, eps0f_eqF, dene_eqF, r5_pF, r21P5_eq, r21P5_eq, edvOf_appF]

theorem geo5_eqF (i : Nat) : geo5 (E6F iv s data) i = geoOfF iv s data i := by
  rw [geo5_def, eps0f_eqF, dene_eqF, r6_p, r5_pF, r21P5_eq, thtr0_eqF, geoOf_appF]
theorem yvf5_eqF : yvf5 (E6F iv s data) = yvfOfF iv s data := by
  rw [yvf5_def, geo5_eqF, r6_p, r5_pF, thetaF_eq, sq2C5_eq, yvfOf_appF]
theorem dAl5_eqF : dAl5 (E6F iv s data) = dAlOfF iv s data := by
  rw [dAl5_def, yvf5_eqF, r6_p, r5_pF, thetaF_eq, sq2C5_eq, dAlOf_appF]
theorem alo_eqF : (E6F iv s data).alo = aloOfF iv s data := by
  rw [r6_alo, yvf5_eqF, dAl5_eqF, c_eqF, r5_pF, thetaF_eq, lhi0_eqF, sq2C5_eq, ← afrOf_app, aloOf_appF]
theorem d1_eqF : (E6F iv s data).d1 = d1OfF iv s data := by
  rw [r6_d1, lhi0_eqF, dy_eqF, kap0_eqF, d1Of_appF, bxmaxOf_app]
  simp only [bxI]
  simp only [bx5_eqF]
theorem am_eqF : (E6F iv s data).am = amOfF iv s data := by
  rw [r6_am, alo_eqF, d1_eqF, amOf_appF]
theorem dE_eqF : (E6F iv s data).dE = dEOfF iv s data := by
  rw [r6_dE, lhi0_eqF, dy_eqF, r5_pF, r4_p, cQs_eq, yv0_eqF, dEOf_appF]

theorem ve5_eqF : ve5 (E6F iv s data) = veOfF iv s data := by
  rw [ve5_def, eps0f_eqF, r6_p, r5_pF, thetaF_eq, veOf_appF]
theorem truncClassOk5_eqF : truncClassOk5 (E6F iv s data) = truncClassOkF iv s data := by
  rw [truncClassOk5_def, ve5_eqF, kap0_eqF, trel_eqF, dene_eqF, r6_p, u0b_eqF, r5_pF, thTrF_eq, truncClassOk_appF]
theorem data15_eqF : data15 (E6F iv s data) = data1OfF iv s data := by
  rw [data15_def, r6_data, data1Of_appF]
  simp only [geo5_eqF]
theorem nfzh5_eqF : nfzh5 (E6F iv s data) = nfzhOfF iv s data := by
  rw [nfzh5_def, RdY_eqF, yv0_eqF, dy_eqF, r6_p, Rq_eqF, nfzhOf_appF]
theorem tfzh5_eqF : tfzh5 (E6F iv s data) = tfzhOfF iv s data := by
  rw [tfzh5_def, nfzh5_eqF, geo5_eqF, dy_eqF, yv0_eqF, r6_p, Rq_eqF, tfzhOf_appF]
theorem vertNormOk5_eqF : vertNormOk5 (E6F iv s data) = vertNormOkF iv s data := by
  rw [vertNormOk5_def, dAl5_eqF, am_eqF, alo_eqF, vertNormOk_appF]
theorem nfzv5_eqF : nfzv5 (E6F iv s data) = nfzvOfF iv s data := by
  rw [nfzv5_def, yv0_eqF, alo_eqF, am_eqF, d1_eqF, dE_eqF, r6_p, lhi0_eqF, Tqa_eqF, nfzvOf_appF]
theorem dvv5_eqF : dvv5 (E6F iv s data) = dvvOfF iv s data := by
  rw [dvv5_def, yv0_eqF, alo_eqF, am_eqF, d1_eqF, dE_eqF, r6_p, lhi0_eqF, dvvOf_appF]
theorem yh5_eqF : yh5 (E6F iv s data) = yhOfF iv s data := by
  rw [yh5_def, geo5_eqF, r6_p, r5_pF, thetaF_eq, sq2C5_eq, yhOf_appF]
theorem yv5_eqF : yv5 (E6F iv s data) = yvOfF iv s data := by
  rw [yv5_def, geo5_eqF, r6_p, r5_pF, thetaF_eq, sq2C5_eq, yvOf_appF]

theorem deep5_eqF (arep : Int) : deep5 (E6F iv s data) arep = deepOfF iv s data arep := by
  rw [deep5_def, yv5_eqF, edv_eqF, dy_eqF, r6_p, lhi0_eqF, r5_pF, thetaF_eq, sq2C5_eq, deepOf_appF]

theorem deepFold5_eqF : deepFold5 (E6F iv s data) = deepFoldOfF iv s data := by
  rw [deepFold5, deepFoldOfF, r6_data]
  simp only [deep5_eqF]
  generalize deepOfF iv s data = g
  congr 1

theorem dRy5_eqF (av amv : Int) : dRy5 (E6F iv s data) av amv = dRyOfF iv s data av amv := by
  rw [dRy5_def, yv5_eqF, edv_eqF, r6_p, rTf_eqF, lhi0_eqF, dRyOf_appF]
theorem etah5_eqF (av amv : Int) : etah5 (E6F iv s data) av amv = etahOfF iv s data av amv := by
  rw [etah5_def, dRy5_eqF, yh5_eqF, yv5_eqF, ed_eqF, r6_p, rTf_eqF, lhi0_eqF, etahOf_appF]

theorem dataF5_eqF (etav av amv : Int) : dataF5 (E6F iv s data) etav av amv = dataFOfF iv s data etav av amv := by
  rw [dataF5_def, data15_eqF, dataFOf_appF]
  simp only [etah5_eqF, nfzv5_eqF, tfzh5_eqF, nfzh5_eqF, geo5_eqF, dy_eqF]

end

end G2Num.M0d
