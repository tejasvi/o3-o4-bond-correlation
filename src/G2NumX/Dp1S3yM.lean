/- generated from G2SJ3.Dp1S 3ed62f85 -/
/- generated from S3S10Dp1.lean 51920dd7; hand patches follow (small-J S10 port) -/
/-
G2Num.S3S10Dp1 (S10b, the deep vertical classes, part 1; core 5c, model 3): the core's deep data and the model's decay.
(1) deepOf's output (a, am', η) and η ≥ the five-term bound with D1 = DE = Sn edv, L1n = LEn = eab = Sn yv, Ai = a, Mi = am'.
(2) deepFoldF: every class with a representative has its deepOf output, with η ≤ etav, av ≤ a, amv ≤ am'.
(3) The model: with ψ = σ φ_1 and b = β ψ + w (w ⊥ φ_1), eT(ψ, T^k b) = (β λ_1^k)⁻¹ T^k w, so ‖eT(ψ, T^k b)‖ ≤ (λ_2/λ_1)^k ‖eT(ψ, b)‖.
(4) edv ≥ (r21P iv.II + r21P (iv.II+1)) E, yv ≥ 1 + 2 r21P iv.II E + √2 θ0 (E = eps0 + dy), and bx_II ≤ llo0 trel.
Small-J, op mode (2026-11-28): (4)'s leak bound bx_II ≤ llo0 trel (core 5c's Combes-Thomas leak) is replaced by
s3_leak_dy, (epsVs + cQs) yv0 ≤ lhi0 dy: the op-mode leak of the cut step at x_II is at most (epsVs + cQs) ‖x_II‖, and
trel ≥ (epsVs + cQs)/llo0 (the last term of the closed form trel_ge), dy ≥ trel (1 + yv0) (κ0 - trel ≤ 1), llo0 ≤ lhi0.
-/
import G2NumX.Vt4bS3yM

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.S10

open G2Num.CertSJ3N G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 G2Num.CertSJ3Y.P14 G2Num.CertSJ3Y.IR MeasureTheory
open scoped InnerProductSpace

/-! ### (1) deepOf -/

theorem s3_deepOf_spec {iv : IvData} {s : ItSt} {data : Array CData} {arep a am' η : Int}
    (h : deepOf iv s data arep = some (a, am', η)) :
    0 < (SI.one + SI.pt (umul (umul sq2C (thetaOf iv 0)) (yvOf iv s data))).lo ∧
    a = ((SI.pt arep - SI.pt (umul (umul (umul sq2C (thetaOf iv 0)) (lhiOf iv 0)) (yvOf iv s data))) /
      (SI.one + SI.pt (umul (umul sq2C (thetaOf iv 0)) (yvOf iv s data)))).lo - umul (lhiOf iv 0) (dyF iv s data) ∧
    am' = a - umul (lhiOf iv 0) ((s10Of iv s data).edv) ∧ 0 < am' ∧ 0 < a ∧
    η = (SI.pt (lhiOf iv 0) * SI.pt ((s10Of iv s data).edv) / SI.pt am' *
      SI.pt (SI.one + SI.pt (yvOf iv s data) * SI.pt (lhiOf iv 0) / SI.pt am' +
        SI.pt (lhiOf iv 0) * (SI.pt (yvOf iv s data) + SI.pt ((s10Of iv s data).edv)) / SI.pt am' +
        SI.pt (yvOf iv s data) * SI.pt (lhiOf iv 0) / SI.pt am' +
        SI.pt (yvOf iv s data) * SI.pt (yvOf iv s data) * SI.pt (lhiOf iv 0) * SI.pt (lhiOf iv 0) *
          (SI.smulN 2 (SI.pt a) + SI.pt (lhiOf iv 0) * SI.pt ((s10Of iv s data).edv)) / SI.pt a / SI.pt a / SI.pt am').hi).hi := by
  unfold deepOf at h
  simp only at h
  split_ifs at h with hc1 hc2
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  refine ⟨?_, rfl, rfl, ?_, ?_, rfl⟩
  · by_contra hn; exact hc1 (by simp [hn])
  · by_contra hn; exact hc2 (by simp [not_lt.mp hn])
  · by_contra hn; exact hc2 (by simp [not_lt.mp hn])

/-- the five-term bound of the deep classes against the core's η (real algebra; M ≤ A) -/
theorem s3_eta_alg {D Y A M : ℝ} (hD : 0 ≤ D) (hY : 0 ≤ Y) (_hA : 0 < A) (hM : 0 < M) (hMA : M ≤ A) :
    D / M + Y * D / A / M + D * (Y + D) / M / M + Y * D / M / M + Y * Y * D * (2 * A + D) / A / A / M / M ≤
      D / M * (1 + Y / M + (Y + D) / M + Y / M + Y * Y * (2 * A + D) / A / A / M) := by
  have h2 : Y * D / A / M ≤ Y * D / M / M := by
    rw [div_div, div_div]
    exact div_le_div_of_nonneg_left (mul_nonneg hY hD) (mul_pos hM hM) (mul_le_mul_of_nonneg_right hMA hM.le)
  have e : D / M * (1 + Y / M + (Y + D) / M + Y / M + Y * Y * (2 * A + D) / A / A / M) =
      D / M + Y * D / M / M + D * (Y + D) / M / M + Y * D / M / M + Y * Y * D * (2 * A + D) / A / A / M / M := by
    ring
  rw [e]; linarith

theorem s3_eta_real {S E V A M bh eh : ℝ} (hS : 0 ≤ S) (hE : 0 ≤ E) (hV : 0 ≤ V) (hA : 0 < A) (hM : 0 < M)
    (hMA : M ≤ A) (hbr : 1 + V * S / M + S * (V + E) / M + V * S / M + V * V * S * S * (2 * A + S * E) / A / A / M ≤ bh)
    (hη : S * E / M * bh ≤ eh) :
    S * E / M + S * V * (S * E) / A / M + S * E * (S * V + S * E) / M / M + S * V * (S * E) / M / M +
      S * V * (S * V) * (S * E) * (2 * A + S * E) / A / A / M / M ≤ eh := by
  have halg := s3_eta_alg (mul_nonneg hS hE) (mul_nonneg hS hV) hA hM hMA
  have e : S * E / M * (1 + S * V / M + (S * V + S * E) / M + S * V / M + S * V * (S * V) * (2 * A + S * E) / A / A / M) =
      S * E / M * (1 + V * S / M + S * (V + E) / M + V * S / M + V * V * S * S * (2 * A + S * E) / A / A / M) := by ring
  have h3 := mul_le_mul_of_nonneg_left hbr (div_nonneg (mul_nonneg hS hE) hM.le)
  linarith

theorem s3_eta_ge (Sn edv yv a am : ℤ) (ha : 0 < a) (ham : 0 < am) (hSn : 0 ≤ Sn) (hedv : 0 ≤ edv) (hyv : 0 ≤ yv)
    (hama : am ≤ a) :
    (Sn : ℝ) / 2 ^ Q * ((edv : ℝ) / 2 ^ Q) / ((am : ℝ) / 2 ^ Q) +
      (Sn : ℝ) / 2 ^ Q * ((yv : ℝ) / 2 ^ Q) * ((Sn : ℝ) / 2 ^ Q * ((edv : ℝ) / 2 ^ Q)) / ((a : ℝ) / 2 ^ Q) /
        ((am : ℝ) / 2 ^ Q) +
      (Sn : ℝ) / 2 ^ Q * ((edv : ℝ) / 2 ^ Q) * ((Sn : ℝ) / 2 ^ Q * ((yv : ℝ) / 2 ^ Q) +
        (Sn : ℝ) / 2 ^ Q * ((edv : ℝ) / 2 ^ Q)) / ((am : ℝ) / 2 ^ Q) / ((am : ℝ) / 2 ^ Q) +
      (Sn : ℝ) / 2 ^ Q * ((yv : ℝ) / 2 ^ Q) * ((Sn : ℝ) / 2 ^ Q * ((edv : ℝ) / 2 ^ Q)) / ((am : ℝ) / 2 ^ Q) /
        ((am : ℝ) / 2 ^ Q) +
      (Sn : ℝ) / 2 ^ Q * ((yv : ℝ) / 2 ^ Q) * ((Sn : ℝ) / 2 ^ Q * ((yv : ℝ) / 2 ^ Q)) *
        ((Sn : ℝ) / 2 ^ Q * ((edv : ℝ) / 2 ^ Q)) * (2 * ((a : ℝ) / 2 ^ Q) + (Sn : ℝ) / 2 ^ Q * ((edv : ℝ) / 2 ^ Q)) /
        ((a : ℝ) / 2 ^ Q) / ((a : ℝ) / 2 ^ Q) / ((am : ℝ) / 2 ^ Q) / ((am : ℝ) / 2 ^ Q) ≤
    ((SI.pt Sn * SI.pt edv / SI.pt am * SI.pt (SI.one + SI.pt yv * SI.pt Sn / SI.pt am +
        SI.pt Sn * (SI.pt yv + SI.pt edv) / SI.pt am + SI.pt yv * SI.pt Sn / SI.pt am +
        SI.pt yv * SI.pt yv * SI.pt Sn * SI.pt Sn * (SI.smulN 2 (SI.pt a) + SI.pt Sn * SI.pt edv) / SI.pt a / SI.pt a /
          SI.pt am).hi).hi : ℝ) / 2 ^ Q := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hA : (0 : ℤ) < (SI.pt a).lo := ha
  have hM : (0 : ℤ) < (SI.pt am).lo := ham
  have hbr := le_hi_of_mem (SI.mem_add (SI.mem_add (SI.mem_add (SI.mem_add mem_one'
    (SI.mem_div (SI.mem_mul (SI.mem_pt yv) (SI.mem_pt Sn)) (SI.mem_pt am) (Or.inl hM)))
    (SI.mem_div (SI.mem_mul (SI.mem_pt Sn) (SI.mem_add (SI.mem_pt yv) (SI.mem_pt edv))) (SI.mem_pt am) (Or.inl hM)))
    (SI.mem_div (SI.mem_mul (SI.mem_pt yv) (SI.mem_pt Sn)) (SI.mem_pt am) (Or.inl hM)))
    (SI.mem_div (SI.mem_div (SI.mem_div (SI.mem_mul (SI.mem_mul (SI.mem_mul (SI.mem_mul (SI.mem_pt yv) (SI.mem_pt yv))
      (SI.mem_pt Sn)) (SI.mem_pt Sn)) (SI.mem_add (SI.mem_smulN 2 (SI.mem_pt a)) (SI.mem_mul (SI.mem_pt Sn)
      (SI.mem_pt edv)))) (SI.mem_pt a) (Or.inl hA)) (SI.mem_pt a) (Or.inl hA)) (SI.mem_pt am) (Or.inl hM)))
  have h2 : ((2 : ℤ) : ℝ) = 2 := by norm_num
  rw [h2] at hbr
  have hη := le_hi_of_mem (SI.mem_mul (SI.mem_div (SI.mem_mul (SI.mem_pt Sn) (SI.mem_pt edv)) (SI.mem_pt am)
    (Or.inl hM)) (SI.mem_pt (SI.one + SI.pt yv * SI.pt Sn / SI.pt am +
        SI.pt Sn * (SI.pt yv + SI.pt edv) / SI.pt am + SI.pt yv * SI.pt Sn / SI.pt am +
        SI.pt yv * SI.pt yv * SI.pt Sn * SI.pt Sn * (SI.smulN 2 (SI.pt a) + SI.pt Sn * SI.pt edv) / SI.pt a / SI.pt a /
          SI.pt am).hi))
  exact s3_eta_real (div_nonneg (by exact_mod_cast hSn) hQ0.le) (div_nonneg (by exact_mod_cast hedv) hQ0.le)
    (div_nonneg (by exact_mod_cast hyv) hQ0.le) (div_pos (by exact_mod_cast ha) hQ0) (div_pos (by exact_mod_cast ham) hQ0)
    (div_le_div_of_nonneg_right (by exact_mod_cast hama) hQ0.le) hbr hη

/-! ### (2) deepFoldF -/

theorem s3_foldlM_gen {f : Int × Int × Int → CData → Option (Int × Int × Int)} {P : Int × Int × Int → CData → Prop}
    (hf : ∀ acc d acc', f acc d = some acc' → acc.1 ≤ acc'.1 ∧ acc'.2.1 ≤ acc.2.1 ∧ acc'.2.2 ≤ acc.2.2 ∧ P acc' d)
    (hP : ∀ acc acc' d, P acc d → acc.1 ≤ acc'.1 → acc'.2.1 ≤ acc.2.1 → acc'.2.2 ≤ acc.2.2 → P acc' d) :
    ∀ (l : List CData) (acc res : Int × Int × Int), l.foldlM f acc = some res →
      acc.1 ≤ res.1 ∧ res.2.1 ≤ acc.2.1 ∧ res.2.2 ≤ acc.2.2 ∧ ∀ d ∈ l, P res d
  | [], acc, res, h => by
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨le_rfl, le_rfl, le_rfl, fun d hd => absurd hd (List.not_mem_nil)⟩
  | d :: ds, acc, res, h => by
    simp only [List.foldlM_cons] at h
    obtain ⟨acc', h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨g1, g2, g3, g4⟩ := hf acc d acc' h1
    obtain ⟨k1, k2, k3, k4⟩ := s3_foldlM_gen hf hP ds acc' res h2
    refine ⟨le_trans g1 k1, le_trans k2 g2, le_trans k3 g3, fun d' hd' => ?_⟩
    rcases List.mem_cons.mp hd' with h' | h'
    · rw [h']; exact hP acc' res d g4 k1 k2 k3
    · exact k4 d' h'

theorem s3_fold_step (F : Int → Option (Int × Int × Int)) (acc acc' : Int × Int × Int) (d : CData)
    (h1 : (match d.arep with
      | none => some acc
      | some arep =>
        match F arep with
        | none => none
        | some (a, am', eta) => some (max acc.1 eta, min acc.2.1 a, min acc.2.2 am')) = some acc') :
    acc.1 ≤ acc'.1 ∧ acc'.2.1 ≤ acc.2.1 ∧ acc'.2.2 ≤ acc.2.2 ∧
      ∀ r, d.arep = some r → ∃ a am' η, F r = some (a, am', η) ∧ η ≤ acc'.1 ∧ acc'.2.1 ≤ a ∧ acc'.2.2 ≤ am' := by
  cases hda : d.arep with
  | none =>
    rw [hda] at h1
    simp only [Option.some.injEq] at h1
    subst h1
    exact ⟨le_rfl, le_rfl, le_rfl, fun r hr => absurd hr (by simp)⟩
  | some r0 =>
    rw [hda] at h1
    simp only at h1
    cases hdo : F r0 with
    | none => rw [hdo] at h1; simp at h1
    | some trip =>
      obtain ⟨a0, am0, η0⟩ := trip
      rw [hdo] at h1
      simp only [Option.some.injEq] at h1
      subst h1
      refine ⟨le_max_left _ _, min_le_left _ _, min_le_left _ _, fun r hr => ?_⟩
      obtain rfl : r0 = r := Option.some.inj hr
      exact ⟨a0, am0, η0, hdo, le_max_right _ _, min_le_right _ _, min_le_right _ _⟩

theorem s3_deepFold {iv : IvData} {s : ItSt} {data : Array CData} {etav av amv : Int}
    (h : deepFoldF iv s data = some (etav, av, amv)) {d : CData} (hd : d ∈ data.toList) {r : Int}
    (hr : d.arep = some r) :
    ∃ a am' η, deepOf iv s data r = some (a, am', η) ∧ η ≤ etav ∧ av ≤ a ∧ amv ≤ am' := by
  unfold deepFoldF at h
  generalize deepOf iv s data = F at h ⊢
  refine (s3_foldlM_gen (P := fun acc d => ∀ r, d.arep = some r → ∃ a am' η, F r = some (a, am', η) ∧
    η ≤ acc.1 ∧ acc.2.1 ≤ a ∧ acc.2.2 ≤ am') (fun acc d acc' h1 => s3_fold_step F acc acc' d h1) ?_ _ _ _ h).2.2.2 d hd r hr
  intro acc acc' d hP h1 h2 h3 r hr
  obtain ⟨a, am', η, hdo, k1, k2, k3⟩ := hP r hr
  exact ⟨a, am', η, hdo, le_trans k1 h1, le_trans h2 k2, le_trans h3 k3⟩

/-! ### (3) the model's decay -/

theorem s3_model_eT {J : ℝ} (hJ : 0 < J) {σ : ℝ} (hσ : σ * σ = 1) (hβ : 0 < ⟪σ • phi 3 J 1, bvec 3 J⟫_ℝ) (k : ℕ) :
    0 < ⟪σ • phi 3 J 1, (Top 3 J ^ k) (bvec 3 J)⟫_ℝ ∧
      ‖eT (σ • phi 3 J 1) ((Top 3 J ^ k) (bvec 3 J))‖ ≤
        (lam 3 J 2 / lam 3 J 1) ^ k * ‖eT (σ • phi 3 J 1) (bvec 3 J)‖ := by
  have hN : (2 : ℕ) ≤ 3 := by norm_num
  have hg := S0op_good hN hJ
  have hl1 : 0 < dLam (S0op 3 J) 0 := lam1_pos hN hJ
  have hd1 : ‖dPhi (S0op 3 J) 0‖ = 1 := dPhi_unit_of_pos _ hg 0 hl1
  have hσa : |σ| = 1 := by
    have h := abs_mul_abs_self σ
    rw [hσ] at h
    have h2 : (|σ| - 1) * (|σ| + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · linarith
    · linarith [abs_nonneg σ]
  have hphi : phi 3 J 1 = dPhi (S0op 3 J) 0 := rfl
  rw [hphi] at hβ ⊢
  have hφ1 : ‖σ • dPhi (S0op 3 J) 0‖ = 1 := by rw [norm_smul, Real.norm_eq_abs, hσa, hd1, one_mul]
  have hbH : bvec 3 J ∈ Hinv 3 := bvec_mem hN hJ
  have hd0H : dPhi (S0op 3 J) 0 ∈ Hinv 3 := dPhi_mem hN hJ 0
  have hw0 : ⟪dPhi (S0op 3 J) 0, bvec 3 J - ⟪σ • dPhi (S0op 3 J) 0, bvec 3 J⟫_ℝ • (σ • dPhi (S0op 3 J) 0)⟫_ℝ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hd1, real_inner_smul_left]
    linear_combination (-⟪dPhi (S0op 3 J) 0, bvec 3 J⟫_ℝ) * hσ
  have hwH : bvec 3 J - ⟪σ • dPhi (S0op 3 J) 0, bvec 3 J⟫_ℝ • (σ • dPhi (S0op 3 J) 0) ∈ Hinv 3 :=
    (Hinv 3).sub_mem hbH ((Hinv 3).smul_mem _ ((Hinv 3).smul_mem _ hd0H))
  have hTφ : ∀ m : ℕ, (Top 3 J ^ m) (σ • dPhi (S0op 3 J) 0) = dLam (S0op 3 J) 0 ^ m • (σ • dPhi (S0op 3 J) 0) := fun m => by
    rw [map_smul, Top_pow_dPhi hN hJ 0 m, smul_comm]
  have hTw0 : ∀ m : ℕ, ⟪σ • dPhi (S0op 3 J) 0, (Top 3 J ^ m) (bvec 3 J -
      ⟪σ • dPhi (S0op 3 J) 0, bvec 3 J⟫_ℝ • (σ • dPhi (S0op 3 J) 0))⟫_ℝ = 0 := fun m => by
    rw [← Top_pow_isSelfAdjoint hN hJ m, hTφ, real_inner_smul_left, real_inner_smul_left, hw0, mul_zero, mul_zero]
  have hTwn : ∀ m : ℕ, ‖(Top 3 J ^ m) (bvec 3 J - ⟪σ • dPhi (S0op 3 J) 0, bvec 3 J⟫_ℝ • (σ • dPhi (S0op 3 J) 0))‖ ≤
      dLam (S0op 3 J) 1 ^ m * ‖bvec 3 J - ⟪σ • dPhi (S0op 3 J) 0, bvec 3 J⟫_ℝ • (σ • dPhi (S0op 3 J) 0)‖ := fun m =>
    norm_Top_pow_le hN hJ 1 _ hwH (fun j hj => by obtain rfl : j = 0 := (by omega); exact hw0) m
  set φ := σ • dPhi (S0op 3 J) 0 with hφd
  set β := ⟪φ, bvec 3 J⟫_ℝ with hβd
  set w := bvec 3 J - β • φ with hwd
  set l1 := dLam (S0op 3 J) 0 with hl1d
  have hTb : (Top 3 J ^ k) (bvec 3 J) = (β * l1 ^ k) • φ + (Top 3 J ^ k) w := by
    have hb : bvec 3 J = β • φ + w := by rw [hwd]; abel
    conv_lhs => rw [hb]
    rw [map_add, map_smul, hTφ, smul_smul]
  have hin : ⟪φ, (Top 3 J ^ k) (bvec 3 J)⟫_ℝ = β * l1 ^ k := by
    rw [hTb, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hφ1, hTw0]; ring
  have hpos : 0 < β * l1 ^ k := mul_pos hβ (pow_pos hl1 k)
  refine ⟨by rw [hin]; exact hpos, ?_⟩
  have he1 : eT φ ((Top 3 J ^ k) (bvec 3 J)) = (β * l1 ^ k)⁻¹ • (Top 3 J ^ k) w := by
    rw [eT_eq φ _ (by rw [hin]; exact hpos.ne'), hin, hTb, smul_add, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]; abel
  have he0 : eT φ (bvec 3 J) = β⁻¹ • w := by
    rw [eT_eq φ _ hβ.ne', ← hβd]
    have hb : bvec 3 J = β • φ + w := by rw [hwd]; abel
    conv_lhs => rw [hb]
    rw [smul_add, smul_smul, inv_mul_cancel₀ hβ.ne', one_smul]; abel
  rw [he1, he0, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_inv, abs_of_pos hpos,
    abs_of_pos hβ]
  have hl2 : 0 ≤ dLam (S0op 3 J) 1 := dLam_nonneg _ hg 1
  calc (β * l1 ^ k)⁻¹ * ‖(Top 3 J ^ k) w‖ ≤ (β * l1 ^ k)⁻¹ * (dLam (S0op 3 J) 1 ^ k * ‖w‖) :=
        mul_le_mul_of_nonneg_left (hTwn k) (inv_nonneg.mpr hpos.le)
    _ = (dLam (S0op 3 J) 1 / l1) ^ k * (β⁻¹ * ‖w‖) := by
        rw [div_pow, mul_inv]; ring
    _ = (lam 3 J 2 / lam 3 J 1) ^ k * (β⁻¹ * ‖w‖) := rfl

/-! ### (4) the core's edv, yv and the leak at iv.II -/

theorem s3_edv_ge {iv : IvData} {s : ItSt} {data : Array CData} (hd : 0 < (s10Of iv s data).dene) :
    2 * (1 + (eps0fOf iv s data : ℝ) / 2 ^ Q) * (((r21POf iv iv.II + r21POf iv (iv.II + 1) : ℤ) : ℝ) / 2 ^ Q) *
      ((eps0fOf iv s data : ℝ) / 2 ^ Q) / (((s10Of iv s data).dene : ℝ) / 2 ^ Q) ≤ ((s10Of iv s data).edv : ℝ) / 2 ^ Q := by
  rw [edv_def, show (s0Of iv).II = iv.II from rfl, s3_r21PS_eq, s3_r21PS_eq]
  exact s3_ed_gen _ _ _ hd

theorem s3_yv_eq (iv : IvData) (s : ItSt) (data : Array CData) :
    (yvOf iv s data : ℝ) / 2 ^ Q = 1 + (geoOf iv s data iv.II : ℝ) / 2 ^ Q + (umul sq2C (thetaOf iv 0) : ℝ) / 2 ^ Q := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  unfold yvOf; push_cast; rw [add_div, add_div, SQ_cast, div_self hQ0.ne']

/-- the algebra of s3_leak_dy (free reals) -/
theorem s3_leak_alg {e c E l h T K Y d : ℝ} (he : 0 ≤ e) (hc : 0 ≤ c) (hE : 0 ≤ E) (hl : 0 < l) (hlh : l ≤ h)
    (hT : (e + c) * (1 + E) / l ≤ T) (hY : 0 ≤ Y) (hK0 : 0 < K - T) (hK1 : K - T ≤ 1)
    (hd : T * (1 + Y) / (K - T) ≤ d) : (e + c) * Y ≤ h * d := by
  have h1 : (e + c) / l ≤ T :=
    le_trans (div_le_div_of_nonneg_right (le_mul_of_one_le_right (add_nonneg he hc) (by linarith)) hl.le) hT
  have hT0 : 0 ≤ T := le_trans (div_nonneg (add_nonneg he hc) hl.le) h1
  have h2 : T * (1 + Y) ≤ d := le_trans (le_div_self (mul_nonneg hT0 (by linarith)) hK0 hK1) hd
  have h3 : e + c ≤ l * T := by rw [div_le_iff₀ hl] at h1; linarith
  have hh : 0 < h := lt_of_lt_of_le hl hlh
  calc (e + c) * Y ≤ (l * T) * (1 + Y) := mul_le_mul h3 (by linarith) hY (mul_nonneg hl.le hT0)
    _ ≤ (h * T) * (1 + Y) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlh hT0) (by linarith)
    _ = h * (T * (1 + Y)) := by ring
    _ ≤ h * d := mul_le_mul_of_nonneg_left h2 hh.le

/-- **the op-mode leak at x_II is covered by Sn dy**: (epsVs + cQs) yv0 ≤ lhi0 dy -/
theorem s3_leak_dy {iv : IvData} (s : ItSt) (data0 : Array CData) (htl : tausOf iv < lloOf iv 0) (ht0 : 0 ≤ tausOf iv)
    (hu0b : 0 < u0bOf iv) (hQb : 0 ≤ ((tcOf iv).Qb : ℝ)) (he : 0 ≤ epsVsOf iv) (hcQ : 0 ≤ cQsOf iv)
    (hkt' : trelOf iv s data0 < kap0Of iv data0)
    (hKT : 1 / 2 < (kap0Of iv data0 : ℝ) / 2 ^ Q - (trelOf iv s data0 : ℝ) / 2 ^ Q)
    (hth : 0 ≤ (thTrOf iv 0 : ℝ)) (hY : (0 : ℝ) ≤ (yv0Of iv data0 : ℝ) / 2 ^ Q)
    (hlh : (lloOf iv 0 : ℝ) / 2 ^ Q ≤ (lhiOf iv 0 : ℝ) / 2 ^ Q) :
    ((epsVsOf iv : ℝ) / 2 ^ Q + (cQsOf iv : ℝ) / 2 ^ Q) * ((yv0Of iv data0 : ℝ) / 2 ^ Q) ≤
      (lhiOf iv 0 : ℝ) / 2 ^ Q * ((dyF iv s data0 : ℝ) / 2 ^ Q) := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hllo : 0 < lloOf iv 0 := by omega
  have hl : (0 : ℝ) < (lloOf iv 0 : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hllo) hQ0
  have hρ1 := rho_ge_one htl ht0 he
  have hebs : (0 : ℝ) ≤ (ebsOf iv : ℝ) := le_trans (mul_pos (Real.exp_pos _) hQ0).le (ekb_le_ebs iv (IR.s3_inI_zero iv))
  have hE0 : (0 : ℝ) ≤ (eps0Of data0 : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast s3_eps0_nonneg data0) hQ0.le
  have hev : (0 : ℝ) ≤ (epsVsOf iv : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast he) hQ0.le
  have hcq : (0 : ℝ) ≤ (cQsOf iv : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast hcQ) hQ0.le
  have htg := trel_ge iv s data0 hllo hu0b hρ1 hQb hebs (add_nonneg hev hcq) hE0
  have hub : (0 : ℝ) < (u0bOf iv : ℝ) := by exact_mod_cast hu0b
  have hB0 : (0 : ℝ) ≤ ((tcOf iv).Qb : ℝ) * ebsOf iv / (2 ^ Q * u0bOf iv) :=
    div_nonneg (mul_nonneg hQb hebs) (mul_pos hQ0 hub).le
  have hC0 : 0 ≤ ((epsVsOf iv : ℝ) / 2 ^ Q + (cQsOf iv : ℝ) / 2 ^ Q) * (1 + (eps0Of data0 : ℝ) / 2 ^ Q) /
      ((lloOf iv 0 : ℝ) / 2 ^ Q) := div_nonneg (mul_nonneg (add_nonneg hev hcq) (by linarith)) hl.le
  have hρ0 : (0 : ℝ) ≤ (rhoOf iv : ℝ) / 2 ^ Q := by linarith
  have hTn := truncE_nonneg hρ0 hB0 (fun _ => hC0) (iv.II + 1)
  have hlast : ((epsVsOf iv : ℝ) / 2 ^ Q + (cQsOf iv : ℝ) / 2 ^ Q) * (1 + (eps0Of data0 : ℝ) / 2 ^ Q) /
      ((lloOf iv 0 : ℝ) / 2 ^ Q) ≤ (trelOf iv s data0 : ℝ) / 2 ^ Q := by
    refine le_trans ?_ htg
    show _ ≤ (rhoOf iv : ℝ) / 2 ^ Q * truncE _ _ _ (iv.II + 1) + _
    have := mul_nonneg hρ0 hTn
    linarith
  have hT0 : (0 : ℝ) ≤ (trelOf iv s data0 : ℝ) / 2 ^ Q := le_trans hC0 hlast
  have hD := s3_dy_ge (iv := iv) (s := s) (data := data0) hkt'
  have hK1 := s3_kap0_le iv data0
  have hth' : 0 ≤ (thTrOf iv 0 : ℝ) / 2 ^ Q * (1 + (eps0Of data0 : ℝ) / 2 ^ Q) :=
    mul_nonneg (div_nonneg hth hQ0.le) (by linarith)
  exact s3_leak_alg hev hcq hE0 hl hlh hlast hY (by linarith) (by linarith) hD

end G2Num.CertSJ3Y.S10
