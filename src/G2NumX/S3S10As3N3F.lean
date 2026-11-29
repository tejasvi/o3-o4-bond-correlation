/-
G2NumX.S3S10As3N3 (kernel-only; generated from G2NumX.S3S10As3M with the port file and the name map;
do not edit by hand): the N = 3 (model 3) forms of the model-dependent declarations of G2NumX.S3S10As3M used by S10. Hand blocks
scripts/n3s10hand/S3S10As3N3__<name>.lean replace generated blocks; model-free declarations are used from G2NumX.S3S10As3M.
-/
import G2NumX.S3S10As3M
import G2NumX.S3S10As2N3F
import G2NumX.S3S10As3N3

set_option autoImplicit false
noncomputable section
namespace G2Num.Cert5c
open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace
/-- dataFOf's norm fuzz, projected fuzz and deep term of a class (typ, pos) -/
def s3_nfzN3F (iv : IvData) (s : ItSt) (data0 : Array CData) (typ : ℕ) : Int :=
  if typ ≥ 3 then nfzvOfF iv s data0 else nfzhOfF iv s data0
def s3_tfzN3F (iv : IvData) (s : ItSt) (data0 : Array CData) (typ : ℕ) : Int :=
  if typ ≥ 3 then nfzvOfF iv s data0 else tfzhOfF iv s data0
def s3_etadN3F (iv : IvData) (s : ItSt) (data0 : Array CData) (etav av amv : Int) (typ pos : ℕ) : Int :=
  if pos == II + 1 then (if typ ≥ 3 then etav else etahOfF iv s data0 av amv) else 0

/-- devOf's relative radii (the pair ab) of a class (typ, pos) -/
def s3_devN3F (iv : IvData) (s : ItSt) (data0 : Array CData) (av amv : Int) (typ pos : ℕ) : Int × Int :=
  let vert := typ ≥ 3
  let Sn := lhiOf iv 0
  let base := if vert then dvvOfF iv s data0 else (dyOfF iv s data0, RdYOfF iv s data0)
  let fac := ((SI.one + SI.pt Sn * SI.pt (yvOfF iv s data0) / SI.pt av) / SI.pt amv * SI.pt (edvOfF iv s data0)).hi
  if pos == II + 1 then
      (if vert then (base.1 + umul Sn fac, base.2 + umul (lhiOf iv 0) fac)
       else (base.1 + edOfF iv s data0, base.2 + dRyOfF iv s data0 av amv))
    else base

theorem s3_devOf_eqN3F : devOfF = fun (iv : IvData) (s : ItSt) (data0 data : Array CData) (_etav av amv : Int) (i : ℕ) =>
    (umul (s3_devN3F iv s data0 av amv data[i]!.typ data[i]!.pos).1 (vnorm (ctxOf iv) data[i]!.L1),
      umul (s3_devN3F iv s data0 av amv data[i]!.typ data[i]!.pos).2 (vnorm (ctxOf iv) data[i]!.L1)) := rfl



/-- **the vertical package** (types a, b at distance i, class position p = min(i + 1, II + 1)) -/
theorem s3_vpkgN3F (h0 : stmt_S0_vtmv2_3) {iv : IvData} (hC2 : HypC2_3 iv) (hF : frameOk iv = true)
    (htc : (tcC iv).ok = true) (hgrid : iv.grid.signed = false) {s : ItSt} (hs : itOfF iv = some s)
    {data0 : Array CData} (hd : data0Of iv s = some data0) (hcxl : ∀ j < II + 2, 0 < cxlOf iv s j)
    (hbeta : ∀ j < II + 2, beta (ctOf iv) (vrange (ctxOf iv) s.1[j]!).absMax < SI.BIG)
    (htco : truncClassOkF iv s data0 = true) (hvn : vertNormOkF iv s data0 = true)
    (htl : tausOf iv < lloOf iv 0) (ht0 : 0 ≤ tausOf iv) {t : ℝ} (ht : InI iv t) (hpt : s3PtN3 iv t)
    {etav av amv : Int} (hav : 0 < av) (hamv : 0 < amv)
    (hdeep : ∃ a am' η, deepOfF iv s data0 (TM.lower (ctxOf iv) s.2.2.1[II + 1]!) = some (a, am', η) ∧ η ≤ etav ∧
      av ≤ a ∧ amv ≤ am')
    (hw1 : ∀ l < 3, ‖sigF3 iv (l + 1) t • phi 3 (J0F iv + t) (l + 2)‖ = 1) (ty : EType) (i : ℕ) (hty : 3 ≤ typOf ty) :
    s3_pkgN3 iv t ty i s.1[posOf ty i]! (vsmul (ctxOf iv) s.2.1[posOf ty i]! ((s.2.2.2[posOf ty i - 1]!)[typOf ty - 2]!))
      (s3_devN3F iv s data0 av amv (typOf ty) (posOf ty i)).1 (s3_devN3F iv s data0 av amv (typOf ty) (posOf ty i)).2
      (s3_nfzN3F iv s data0 (typOf ty) + s3_etadN3F iv s data0 etav av amv (typOf ty) (posOf ty i))
      (s3_tfzN3F iv s data0 (typOf ty) + s3_etadN3F iv s data0 etav av amv (typOf ty) (posOf ty i)) := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hN : (2 : ℕ) ≤ 3 := by norm_num
  have hJ := pos_of_absN3 iv hC2.1 (inI_absN3 iv hC2.1 ht)
  have hst : IsEnum iv.L (stE iv) := G2S4a.L53.stmt_stRep_isEnum_holds iv.L
  obtain ⟨k, Op, hk, hkq, hksz, hpos, hL1m, hLEm⟩ : ∃ (k : Kind) (Op : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3)),
      ((k = Kind.TX ∧ Op = TX 3 (J0F iv + t)) ∨ (k = Kind.TY ∧ Op = TY 3 (J0F iv + t))) ∧ kinds4[typOf ty - 2]! = k ∧
      typOf ty - 2 < kinds4.size ∧ (∀ i', pos ty i' = i' + 1) ∧
      (∀ i', L1 3 (J0F iv + t) ty i' = (Top 3 (J0F iv + t) ^ (i' + 1)) (bvec 3 (J0F iv + t))) ∧
      ∀ i', LE 3 (J0F iv + t) ty i' = Op ((Top 3 (J0F iv + t) ^ i') (bvec 3 (J0F iv + t))) := by
    rcases ty with _ | _ | _ | _ | _
    · simp [typOf] at hty
    · simp [typOf] at hty
    · simp [typOf] at hty
    · exact ⟨Kind.TX, _, Or.inl ⟨rfl, rfl⟩, rfl, by decide, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    · exact ⟨Kind.TY, _, Or.inr ⟨rfl, rfl⟩, rfl, by decide, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have hposi : posOf ty i = min (i + 1) (II + 1) := by unfold posOf; rw [hpos]
  obtain ⟨q0, hq0, -, -, -, -, hx0, hok, -⟩ := itOf_specN3F hs
  have hφi := phiIt_enclN3F h0 hC2 hq0 hx0 hok
  have hσa : |sigF3 iv 0 t| = 1 := by unfold sigF3 sgnR; split_ifs <;> norm_num
  have hψ1 : ‖sigF3 iv 0 t • phi 3 (J0F iv + t) 1‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, hσa, one_mul]; exact dPhi_unit_of_pos _ (S0op_good hN hJ) 0 (lam1_pos hN hJ)
  have hLEenc : ∀ i' ≤ II, VT.Encl (G2Num.L5.hQ iv) (vsmul (ctxOf iv) s.2.1[i' + 1]! ((s.2.2.2[i']!)[typOf ty - 2]!))
      (nSt iv) (fun t j => qFn s.2.1[i' + 1]! t * (if h : j < nSt iv then
        ∑ k' : Fin (nSt iv), Xtil3 iv k t ⟨j, h⟩ k' * phiItN3 iv s q0 i' t k'.val else 0)) := fun i' hi' => by
    obtain ⟨qj, hqj, -, f2, f3⟩ := hok i' (by omega)
    have hres := h0 iv hC2.1 hC2.2.1 hC2.2.2 kinds4 s.1[i']! (phiItN3 iv s q0 i') (hφi i' (by omega)) (typOf ty - 2) hksz
    rw [hkq] at hres
    rw [f2, f3]
    exact encl_vsmul (qpoly_encl hqj) hres
  have hnz : s3_nfzN3F iv s data0 (typOf ty) = nfzvOfF iv s data0 := by unfold s3_nfzN3F; simp [hty]
  have htz : s3_tfzN3F iv s data0 (typOf ty) = nfzvOfF iv s data0 := by unfold s3_tfzN3F; simp [hty]
  obtain ⟨a, b, hab⟩ : ∃ a b : ℤ, dvvOfF iv s data0 = (a, b) := ⟨_, _, rfl⟩
  rcases lt_or_ge i II with hi | hi
  · -- i < II: the class at i + 1 < II + 1
    have hp : posOf ty i = i + 1 := by rw [hposi]; omega
    obtain ⟨hfz, hdv⟩ := s3_vert_fuzzN3F h0 hC2 hF htc hgrid hs hd hcxl hbeta htco hvn htl ht0 ht hpt hq0 (i := i) hi.le k Op hk
    obtain ⟨hμ, h1, h2⟩ := hdv a b hab
    have hlast : (i + 1 == II + 1) = false := by simp; omega
    have hdev : s3_devN3F iv s data0 av amv (typOf ty) (i + 1) = (a, b) := by unfold s3_devN3F; simp [hlast, hty, hab]
    have het : s3_etadN3F iv s data0 etav av amv (typOf ty) (i + 1) = 0 := by unfold s3_etadN3F; simp [hlast]
    rw [hp, hdev, het, hnz, htz, add_zero, Nat.add_sub_cancel]
    unfold s3_pkgN3; simp only [hL1m, hLEm]
    refine ⟨phiItN3 iv s q0 (i + 1), _, _, hφi (i + 1) (by omega), hLEenc i hi.le, hμ, ?_, ?_, hfz, fun l hl => ?_⟩
    · rw [← norm_embSN3 hst]; exact h1
    · rw [← norm_embSN3 hst]; exact h2
    · exact le_trans (abs_real_inner_le_norm _ _) (by rw [hw1 l hl, one_mul]; exact hfz)
  · -- i ≥ II: the deep class at II + 1
    have hp : posOf ty i = II + 1 := by rw [hposi]; omega
    obtain ⟨a', am', η, hdo, hη, hav', hamv'⟩ := hdeep
    obtain ⟨hfz, hdv⟩ := s3_vert_fuzzN3F h0 hC2 hF htc hgrid hs hd hcxl hbeta htco hvn htl ht0 ht hpt hq0 (i := II) le_rfl k Op hk
    obtain ⟨hμ, h1, h2⟩ := hdv a b hab
    obtain ⟨hdz, hT1, hOp⟩ := s3_vert_deepN3F h0 hC2 hF htc hgrid hs hd hcxl hbeta htco htl ht0 ht hpt hq0 k Op hk hdo hη hav'
      hamv' hav hamv hi
    obtain ⟨fac, hfac⟩ : ∃ f : ℤ, f = ((SI.one + SI.pt (lhiOf iv 0) * SI.pt (yvOfF iv s data0) / SI.pt av) / SI.pt amv *
      SI.pt (edvOfF iv s data0)).hi := ⟨_, rfl⟩
    rw [← hfac] at hT1 hOp
    have hdev : s3_devN3F iv s data0 av amv (typOf ty) (II + 1) = (a + umul (lhiOf iv 0) fac, b + umul (lhiOf iv 0) fac) := by
      unfold s3_devN3F; simp [hty, hab, hfac]
    have het : s3_etadN3F iv s data0 etav av amv (typOf ty) (II + 1) = etav := by unfold s3_etadN3F; simp [hty]
    rw [hp, hdev, het, hnz, htz, Nat.add_sub_cancel]
    unfold s3_pkgN3; simp only [hL1m, hLEm]
    have hc : ⟪sigF3 iv 0 t • phi 3 (J0F iv + t) 1, (Top 3 (J0F iv + t) ^ (i + 1)) (bvec 3 (J0F iv + t))⟫_ℝ =
        lam 3 (J0F iv + t) 1 ^ (i - II) *
          ⟪sigF3 iv 0 t • phi 3 (J0F iv + t) 1, (Top 3 (J0F iv + t) ^ (II + 1)) (bvec 3 (J0F iv + t))⟫_ℝ := by
      rw [s3_inner_powN3 hJ, s3_inner_powN3 hJ, ← mul_assoc, ← pow_add, show i - II + (II + 1) = i + 1 by omega]
    have hΔ : ‖uT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) ((Top 3 (J0F iv + t) ^ (i + 1)) (bvec 3 (J0F iv + t)))
        (Op ((Top 3 (J0F iv + t) ^ i) (bvec 3 (J0F iv + t)))) -
        uT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) (xItN3 iv s q0 t (II + 1)) (embS3 (stE iv) (vecAt (nSt iv)
          (fun t j => qFn s.2.1[II + 1]! t * (if h : j < nSt iv then
            ∑ k' : Fin (nSt iv), Xtil3 iv k t ⟨j, h⟩ k' * phiItN3 iv s q0 II t k'.val else 0)) t))‖ ≤
        ((nfzvOfF iv s data0 + etav : ℤ) : ℝ) / 2 ^ Q := by
      rw [Int.cast_add, add_div]
      linarith [norm_sub_le_norm_sub_add_norm_sub
        (uT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) ((Top 3 (J0F iv + t) ^ (i + 1)) (bvec 3 (J0F iv + t)))
          (Op ((Top 3 (J0F iv + t) ^ i) (bvec 3 (J0F iv + t)))))
        (uT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) ((Top 3 (J0F iv + t) ^ (II + 1)) (bvec 3 (J0F iv + t)))
          (Op ((Top 3 (J0F iv + t) ^ II) (bvec 3 (J0F iv + t)))))
        (uT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) (xItN3 iv s q0 t (II + 1)) (embS3 (stE iv) (vecAt (nSt iv)
          (fun t j => qFn s.2.1[II + 1]! t * (if h : j < nSt iv then
            ∑ k' : Fin (nSt iv), Xtil3 iv k t ⟨j, h⟩ k' * phiItN3 iv s q0 II t k'.val else 0)) t)))]
    have hfr : (lhiOf iv 0 : ℝ) / 2 ^ Q * ((fac : ℝ) / 2 ^ Q) ≤ (umul (lhiOf iv 0) fac : ℝ) / 2 ^ Q := s3_umul_ge _ _
    refine ⟨phiItN3 iv s q0 (II + 1), _, ⟪sigF3 iv 0 t • phi 3 (J0F iv + t) 1, xItN3 iv s q0 t (II + 1)⟫_ℝ *
      (⟪sigF3 iv 0 t • phi 3 (J0F iv + t) 1, (Top 3 (J0F iv + t) ^ (i + 1)) (bvec 3 (J0F iv + t))⟫_ℝ)⁻¹,
      hφi (II + 1) le_rfl, hLEenc II le_rfl, ?_, ?_, ?_, hΔ, fun l hl => ?_⟩
    · have e : ⟪sigF3 iv 0 t • phi 3 (J0F iv + t) 1, xItN3 iv s q0 t (II + 1)⟫_ℝ *
          (lam 3 (J0F iv + t) 1 ^ (i - II) * ⟪sigF3 iv 0 t • phi 3 (J0F iv + t) 1,
            (Top 3 (J0F iv + t) ^ (II + 1)) (bvec 3 (J0F iv + t))⟫_ℝ)⁻¹ =
          ⟪sigF3 iv 0 t • phi 3 (J0F iv + t) 1, xItN3 iv s q0 t (II + 1)⟫_ℝ / ⟪sigF3 iv 0 t • phi 3 (J0F iv + t) 1,
            (Top 3 (J0F iv + t) ^ (II + 1)) (bvec 3 (J0F iv + t))⟫_ℝ * (lam 3 (J0F iv + t) 1 ^ (i - II))⁻¹ := by
        rw [mul_inv, div_eq_mul_inv]; ring
      rw [hc, e]
      exact mul_pos hμ (inv_pos.mpr (pow_pos (lam1_pos hN hJ) _))
    · rw [← norm_embSN3 hst]
      refine le_trans (s3_deepmu hψ1 hT1 h1) (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [Int.cast_add, add_div]; linarith
    · rw [← norm_embSN3 hst]
      refine le_trans (s3_deepmu hψ1 hOp h2) (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [Int.cast_add, add_div]; linarith
    · exact le_trans (abs_real_inner_le_norm _ _) (by rw [hw1 l hl, one_mul]; exact hΔ)

end G2Num.Cert5c
