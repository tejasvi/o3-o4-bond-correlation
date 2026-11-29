/- generated from G2SJ3.As3S 6f62120b -/
/- generated from S3S10As3.lean 619aa241; hand patches follow (small-J S10 port) -/
/-
G2Num.S3S10As3 (S10b assembly part 3; core 5c, model 3): the radii of the final class data as functions of the class
(s3_nfz, s3_tfz, s3_etad: dataFF's lets; s3_dev: devF's pair), the package of a class (s3_pkg: the shape of stmt_S10_horiz's
conclusion), and the vertical package from S10's vertical classes: s3_vert_fuzz for i < iv.II, and for i ≥ iv.II s3_vert_fuzz at iv.II
with s3_vert_deep at i, the multiple μ = μ_II / λ_1^{i-iv.II} (⟨σ φ_1, T^m b⟩ = λ_1^m ⟨σ φ_1, b⟩).
-/
import G2NumX.As2S3yM

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.S10

open G2Num.CertSJ3N G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 G2Num.CertSJ3Y.P14 G2Num.CertSJ3Y.IR MeasureTheory
open scoped InnerProductSpace

/-- dataFF's norm fuzz, projected fuzz and deep term of a class (typ, pos) -/
def s3_nfz (iv : IvData) (s : ItSt) (data0 : Array CData) (typ : ℕ) : Int :=
  if typ ≥ 3 then nfzvOf iv s data0 else nfzhOf iv s data0
def s3_tfz (iv : IvData) (s : ItSt) (data0 : Array CData) (typ : ℕ) : Int :=
  if typ ≥ 3 then nfzvOf iv s data0 else tfzhOf iv s data0
def s3_etad (iv : IvData) (s : ItSt) (data0 : Array CData) (etav av amv : Int) (typ pos : ℕ) : Int :=
  if pos == iv.II + 1 then (if typ ≥ 3 then etav else etahOf iv s data0 av amv) else 0

/-- devF's relative radii (the pair ab) of a class (typ, pos) -/
def s3_dev (iv : IvData) (s : ItSt) (data0 : Array CData) (av amv : Int) (typ pos : ℕ) : Int × Int :=
  let vert := typ ≥ 3
  let Sn := lhiOf iv 0
  let base := if vert then dvvOf iv s data0 else (dyF iv s data0, RdYOf iv s data0)
  let fac := ((SI.one + SI.pt Sn * SI.pt (yvOf iv s data0) / SI.pt av) / SI.pt amv * SI.pt ((s10Of iv s data0).edv)).hi
  if pos == iv.II + 1 then
      (if vert then (base.1 + umul Sn fac, base.2 + umul (lhiOf iv 0) fac)
       else (base.1 + (s10Of iv s data0).ed, base.2 + dRyOf iv s data0 av amv))
    else base

theorem s3_devOf_eq : devF = fun (iv : IvData) (s : ItSt) (data0 data : Array CData) (_etav av amv : Int) (i : ℕ) =>
    (umul (s3_dev iv s data0 av amv data[i]!.typ data[i]!.pos).1 (vnorm (ctxOf iv) data[i]!.L1),
      umul (s3_dev iv s data0 av amv data[i]!.typ data[i]!.pos).2 (vnorm (ctxOf iv) data[i]!.L1)) := rfl

/-- the package of a class at t: enclosures of its vectors, one μ > 0 with μ L¹, μ Lᴱ within A, B relative to ‖x1‖, and
the fuzz of uT at σ0 φ1 within nf (norm) and tf (against σ_{l+1} φ_{l+2}) -/
def s3_pkg (iv : IvData) (t : ℝ) (ty : EType) (i : ℕ) (L1v LEv : VT) (A B nf tf : ℤ) : Prop :=
  ∃ (φ1 φE : ℝ → ℕ → ℝ) (μ : ℝ),
    VTEncl ((s0Of iv).hq) L1v (nSt iv) φ1 ∧ VTEncl ((s0Of iv).hq) LEv (nSt iv) φE ∧ 0 < μ ∧
    ‖μ • L1 3 (J0S3 iv + t) ty i - embS3 (stE iv) (vecAt (nSt iv) φ1 t)‖ ≤ (A : ℝ) / 2 ^ Q * ‖vecAt (nSt iv) φ1 t‖ ∧
    ‖μ • LE 3 (J0S3 iv + t) ty i - embS3 (stE iv) (vecAt (nSt iv) φE t)‖ ≤ (B : ℝ) / 2 ^ Q * ‖vecAt (nSt iv) φ1 t‖ ∧
    ‖uT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) (L1 3 (J0S3 iv + t) ty i) (LE 3 (J0S3 iv + t) ty i) -
        uT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) (embS3 (stE iv) (vecAt (nSt iv) φ1 t))
          (embS3 (stE iv) (vecAt (nSt iv) φE t))‖ ≤ (nf : ℝ) / 2 ^ Q ∧
    ∀ l < 3, |⟪sigF iv (l + 1) t • phi 3 (J0S3 iv + t) (l + 2),
      uT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) (L1 3 (J0S3 iv + t) ty i) (LE 3 (J0S3 iv + t) ty i) -
        uT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) (embS3 (stE iv) (vecAt (nSt iv) φ1 t))
          (embS3 (stE iv) (vecAt (nSt iv) φE t))⟫_ℝ| ≤ (tf : ℝ) / 2 ^ Q

theorem s3_inner_pow {J : ℝ} (hJ : 0 < J) (σ : ℝ) (m : ℕ) :
    ⟪σ • phi 3 J 1, (Top 3 J ^ m) (bvec 3 J)⟫_ℝ = lam 3 J 1 ^ m * ⟪σ • phi 3 J 1, bvec 3 J⟫_ℝ := by
  rw [← Top_pow_isSelfAdjoint (by norm_num) hJ m, show phi 3 J 1 = dPhi (S0op 3 J) 0 from rfl, map_smul,
    Top_pow_dPhi (by norm_num) hJ 0 m, smul_comm, real_inner_smul_left]
  rfl

/-- the deep multiple: μ = ⟨ψ, x⟩/c moves the bound at d to c through the normalized difference -/
theorem s3_deepmu {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ψ x y U V : E} {c d A B : ℝ}
    (hψ : ‖ψ‖ = 1) (h1 : ‖c⁻¹ • U - d⁻¹ • V‖ ≤ A) (h2 : ‖(⟪ψ, x⟫_ℝ / d) • V - y‖ ≤ B * ‖x‖) :
    ‖(⟪ψ, x⟫_ℝ * c⁻¹) • U - y‖ ≤ (A + B) * ‖x‖ := by
  have e : (⟪ψ, x⟫_ℝ * c⁻¹) • U - y = ⟪ψ, x⟫_ℝ • (c⁻¹ • U - d⁻¹ • V) + ((⟪ψ, x⟫_ℝ / d) • V - y) := by
    rw [smul_sub, smul_smul, smul_smul, div_eq_mul_inv]; abel
  have hx : |⟪ψ, x⟫_ℝ| ≤ ‖x‖ := by have := abs_real_inner_le_norm ψ x; rwa [hψ, one_mul] at this
  rw [e]
  calc _ ≤ ‖⟪ψ, x⟫_ℝ • (c⁻¹ • U - d⁻¹ • V)‖ + ‖(⟪ψ, x⟫_ℝ / d) • V - y‖ := norm_add_le _ _
    _ ≤ ‖x‖ * A + B * ‖x‖ := by
        rw [norm_smul, Real.norm_eq_abs]; exact add_le_add (mul_le_mul hx h1 (norm_nonneg _) (norm_nonneg _)) h2
    _ = (A + B) * ‖x‖ := by ring

theorem s3_carep {iv : IvData} {s : ItSt} {typ pos : ℕ} {L1 LE : VT} {d : CData}
    (h : classDataOf iv s (typ, pos, L1, LE) = some d) :
    d.arep = if typ ≥ 3 && pos == iv.II + 1 then some (TM.lower (ctxOf iv) s.2.2.1[pos]!) else none := by
  unfold classDataOf classDataS at h
  dsimp only at h
  rw [show (s0Of iv).II = iv.II from rfl] at h
  split_ifs at h with h1 h2 h3 <;> (obtain rfl := Option.some.inj h; simp [h3, ctxOf])

/-- **the vertical package** (types a, b at distance i, class position p = min(i + 1, iv.II + 1)) -/
theorem s3_vpkg (h4 : stmt_S4_L5) {iv : IvData} (hH : HypSJ iv) (hF : frameOk iv = true)
    (htc : truncOk iv = true) (hgp : gapsOk iv = true) (hs1 : schurOk1 iv = true) (hord : orderOkOf iv = true) (hcR : 0 < cR iv) {s : ItSt} (hs : itOf iv = some s)
    {data0 : Array CData} (hd : data0Of iv s = some data0)
    (htco : truncClassOk iv s data0 = true) (hvn : vertNormOk iv s data0 = true)
    (htl : tausOf iv < lloOf iv 0) (ht0 : 0 ≤ tausOf iv) {t : ℝ} (ht : InI iv t) (hpt : s3Pt iv t)
    (h0u : eigR (Xtil iv .S t) 0 ≤ (lhiOf iv 0 : ℝ) / 2 ^ Q)
    {etav av amv : Int} (hav : 0 < av) (hamv : 0 < amv)
    (hdeep : ∃ a am' η, deepOf iv s data0 (TM.lower (ctxOf iv) s.2.2.1[iv.II + 1]!) = some (a, am', η) ∧ η ≤ etav ∧
      av ≤ a ∧ amv ≤ am')
    (hw1 : ∀ l < 3, ‖sigF iv (l + 1) t • phi 3 (J0S3 iv + t) (l + 2)‖ = 1) (ty : EType) (i : ℕ) (hty : 3 ≤ typOf ty) :
    s3_pkg iv t ty i s.1[posOf iv ty i]! (vsmul (ctxOf iv) s.2.1[posOf iv ty i]! ((s.2.2.2[posOf iv ty i - 1]!)[typOf ty - 2]!))
      (s3_dev iv s data0 av amv (typOf ty) (posOf iv ty i)).1 (s3_dev iv s data0 av amv (typOf ty) (posOf iv ty i)).2
      (s3_nfz iv s data0 (typOf ty) + s3_etad iv s data0 etav av amv (typOf ty) (posOf iv ty i))
      (s3_tfz iv s data0 (typOf ty) + s3_etad iv s data0 etav av amv (typOf ty) (posOf iv ty i)) := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hN : (2 : ℕ) ≤ 3 := by norm_num
  have hJ := S0b.InI_pos3 iv hH ht
  have hst : IsEnum iv.L (stE iv) := s3_hst iv
  obtain ⟨k, Op, hk, hkq, hksz, hpos, hL1m, hLEm⟩ : ∃ (k : Kind) (Op : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3)),
      ((k = Kind.TX ∧ Op = TX 3 (J0S3 iv + t)) ∨ (k = Kind.TY ∧ Op = TY 3 (J0S3 iv + t))) ∧ kinds4[typOf ty - 2]! = k ∧
      typOf ty - 2 < kinds4.size ∧ (∀ i', pos ty i' = i' + 1) ∧
      (∀ i', L1 3 (J0S3 iv + t) ty i' = (Top 3 (J0S3 iv + t) ^ (i' + 1)) (bvec 3 (J0S3 iv + t))) ∧
      ∀ i', LE 3 (J0S3 iv + t) ty i' = Op ((Top 3 (J0S3 iv + t) ^ i') (bvec 3 (J0S3 iv + t))) := by
    rcases ty with _ | _ | _ | _ | _
    · simp [typOf] at hty
    · simp [typOf] at hty
    · simp [typOf] at hty
    · exact ⟨Kind.TX, _, Or.inl ⟨rfl, rfl⟩, rfl, by decide, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    · exact ⟨Kind.TY, _, Or.inr ⟨rfl, rfl⟩, rfl, by decide, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have hposi : posOf iv ty i = min (i + 1) (iv.II + 1) := by unfold posOf; rw [hpos]
  obtain ⟨q0, hq0, -, -, -, -, hx0, hok, -⟩ := itOf_spec hs
  have hφi := phiIt_encl hH hq0 hx0 hok
  have hσa : |sigF iv 0 t| = 1 := by unfold sigF sgnR; split_ifs <;> norm_num
  have hψ1 : ‖sigF iv 0 t • phi 3 (J0S3 iv + t) 1‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, hσa, one_mul]; exact dPhi_unit_of_pos _ (S0op_good hN hJ) 0 (lam1_pos hN hJ)
  have hLEenc : ∀ i' ≤ iv.II, VTEncl ((s0Of iv).hq) (vsmul (ctxOf iv) s.2.1[i' + 1]! ((s.2.2.2[i']!)[typOf ty - 2]!))
      (nSt iv) (fun t j => qFn s.2.1[i' + 1]! t * (if h : j < nSt iv then
        ∑ k' : Fin (nSt iv), Xtil iv k t ⟨j, h⟩ k' * phiIt iv s q0 i' t k'.val else 0)) := fun i' hi' => by
    obtain ⟨qj, hqj, -, f2, f3⟩ := hok i' (by omega)
    have hres := T3.S0_vtmv_full iv hH kinds4 s.1[i']! (phiIt iv s q0 i') (hφi i' (by omega)) (typOf ty - 2) hksz
    rw [hkq] at hres
    rw [f2, f3]
    exact encl_vsmul (qpoly_encl hqj) hres
  have hnz : s3_nfz iv s data0 (typOf ty) = nfzvOf iv s data0 := by unfold s3_nfz; simp [hty]
  have htz : s3_tfz iv s data0 (typOf ty) = nfzvOf iv s data0 := by unfold s3_tfz; simp [hty]
  obtain ⟨a, b, hab⟩ : ∃ a b : ℤ, dvvOf iv s data0 = (a, b) := ⟨_, _, rfl⟩
  rcases lt_or_ge i iv.II with hi | hi
  · -- i < iv.II: the class at i + 1 < iv.II + 1
    have hp : posOf iv ty i = i + 1 := by rw [hposi]; omega
    obtain ⟨hfz, hdv⟩ := s3_vert_fuzz h4 hH hF htc hgp hs1 hord hcR hs hd htco hvn htl ht0 ht hpt h0u hq0 (i := i) hi.le k Op hk
    obtain ⟨hμ, h1, h2⟩ := hdv a b hab
    have hlast : (i + 1 == iv.II + 1) = false := by simp; omega
    have hdev : s3_dev iv s data0 av amv (typOf ty) (i + 1) = (a, b) := by unfold s3_dev; simp [hlast, hty, hab]
    have het : s3_etad iv s data0 etav av amv (typOf ty) (i + 1) = 0 := by unfold s3_etad; simp [hlast]
    rw [hp, hdev, het, hnz, htz, add_zero, Nat.add_sub_cancel]
    unfold s3_pkg; simp only [hL1m, hLEm]
    refine ⟨phiIt iv s q0 (i + 1), _, _, hφi (i + 1) (by omega), hLEenc i hi.le, hμ, ?_, ?_, hfz, fun l hl => ?_⟩
    · rw [← norm_embSN3 hst]; exact h1
    · rw [← norm_embSN3 hst]; exact h2
    · exact le_trans (abs_real_inner_le_norm _ _) (by rw [hw1 l hl, one_mul]; exact hfz)
  · -- i ≥ iv.II: the deep class at iv.II + 1
    have hp : posOf iv ty i = iv.II + 1 := by rw [hposi]; omega
    obtain ⟨a', am', η, hdo, hη, hav', hamv'⟩ := hdeep
    obtain ⟨hfz, hdv⟩ := s3_vert_fuzz h4 hH hF htc hgp hs1 hord hcR hs hd htco hvn htl ht0 ht hpt h0u hq0 (i := iv.II) le_rfl k Op hk
    obtain ⟨hμ, h1, h2⟩ := hdv a b hab
    obtain ⟨hdz, hT1, hOp⟩ := s3_vert_deep h4 hH hF htc hgp hs1 hord hcR hs hd htco htl ht0 ht hpt h0u hq0 k Op hk hdo hη hav'
      hamv' hav hamv hi
    obtain ⟨fac, hfac⟩ : ∃ f : ℤ, f = ((SI.one + SI.pt (lhiOf iv 0) * SI.pt (yvOf iv s data0) / SI.pt av) / SI.pt amv *
      SI.pt ((s10Of iv s data0).edv)).hi := ⟨_, rfl⟩
    rw [← hfac] at hT1 hOp
    have hdev : s3_dev iv s data0 av amv (typOf ty) (iv.II + 1) = (a + umul (lhiOf iv 0) fac, b + umul (lhiOf iv 0) fac) := by
      unfold s3_dev; simp [hty, hab, hfac]
    have het : s3_etad iv s data0 etav av amv (typOf ty) (iv.II + 1) = etav := by unfold s3_etad; simp [hty]
    rw [hp, hdev, het, hnz, htz, Nat.add_sub_cancel]
    unfold s3_pkg; simp only [hL1m, hLEm]
    have hc : ⟪sigF iv 0 t • phi 3 (J0S3 iv + t) 1, (Top 3 (J0S3 iv + t) ^ (i + 1)) (bvec 3 (J0S3 iv + t))⟫_ℝ =
        lam 3 (J0S3 iv + t) 1 ^ (i - iv.II) *
          ⟪sigF iv 0 t • phi 3 (J0S3 iv + t) 1, (Top 3 (J0S3 iv + t) ^ (iv.II + 1)) (bvec 3 (J0S3 iv + t))⟫_ℝ := by
      rw [s3_inner_pow hJ, s3_inner_pow hJ, ← mul_assoc, ← pow_add, show i - iv.II + (iv.II + 1) = i + 1 by omega]
    have hΔ : ‖uT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) ((Top 3 (J0S3 iv + t) ^ (i + 1)) (bvec 3 (J0S3 iv + t)))
        (Op ((Top 3 (J0S3 iv + t) ^ i) (bvec 3 (J0S3 iv + t)))) -
        uT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) (xIt iv s q0 t (iv.II + 1)) (embS3 (stE iv) (vecAt (nSt iv)
          (fun t j => qFn s.2.1[iv.II + 1]! t * (if h : j < nSt iv then
            ∑ k' : Fin (nSt iv), Xtil iv k t ⟨j, h⟩ k' * phiIt iv s q0 iv.II t k'.val else 0)) t))‖ ≤
        ((nfzvOf iv s data0 + etav : ℤ) : ℝ) / 2 ^ Q := by
      rw [Int.cast_add, add_div]
      linarith [norm_sub_le_norm_sub_add_norm_sub
        (uT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) ((Top 3 (J0S3 iv + t) ^ (i + 1)) (bvec 3 (J0S3 iv + t)))
          (Op ((Top 3 (J0S3 iv + t) ^ i) (bvec 3 (J0S3 iv + t)))))
        (uT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) ((Top 3 (J0S3 iv + t) ^ (iv.II + 1)) (bvec 3 (J0S3 iv + t)))
          (Op ((Top 3 (J0S3 iv + t) ^ iv.II) (bvec 3 (J0S3 iv + t)))))
        (uT (sigF iv 0 t • phi 3 (J0S3 iv + t) 1) (xIt iv s q0 t (iv.II + 1)) (embS3 (stE iv) (vecAt (nSt iv)
          (fun t j => qFn s.2.1[iv.II + 1]! t * (if h : j < nSt iv then
            ∑ k' : Fin (nSt iv), Xtil iv k t ⟨j, h⟩ k' * phiIt iv s q0 iv.II t k'.val else 0)) t)))]
    have hfr : (lhiOf iv 0 : ℝ) / 2 ^ Q * ((fac : ℝ) / 2 ^ Q) ≤ (umul (lhiOf iv 0) fac : ℝ) / 2 ^ Q := s3_umul_ge2 _ _
    refine ⟨phiIt iv s q0 (iv.II + 1), _, ⟪sigF iv 0 t • phi 3 (J0S3 iv + t) 1, xIt iv s q0 t (iv.II + 1)⟫_ℝ *
      (⟪sigF iv 0 t • phi 3 (J0S3 iv + t) 1, (Top 3 (J0S3 iv + t) ^ (i + 1)) (bvec 3 (J0S3 iv + t))⟫_ℝ)⁻¹,
      hφi (iv.II + 1) le_rfl, hLEenc iv.II le_rfl, ?_, ?_, ?_, hΔ, fun l hl => ?_⟩
    · have e : ⟪sigF iv 0 t • phi 3 (J0S3 iv + t) 1, xIt iv s q0 t (iv.II + 1)⟫_ℝ *
          (lam 3 (J0S3 iv + t) 1 ^ (i - iv.II) * ⟪sigF iv 0 t • phi 3 (J0S3 iv + t) 1,
            (Top 3 (J0S3 iv + t) ^ (iv.II + 1)) (bvec 3 (J0S3 iv + t))⟫_ℝ)⁻¹ =
          ⟪sigF iv 0 t • phi 3 (J0S3 iv + t) 1, xIt iv s q0 t (iv.II + 1)⟫_ℝ / ⟪sigF iv 0 t • phi 3 (J0S3 iv + t) 1,
            (Top 3 (J0S3 iv + t) ^ (iv.II + 1)) (bvec 3 (J0S3 iv + t))⟫_ℝ * (lam 3 (J0S3 iv + t) 1 ^ (i - iv.II))⁻¹ := by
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

end G2Num.CertSJ3Y.S10
