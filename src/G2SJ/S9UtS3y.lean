/- generated from G2SJ3.S9UtS b2a45789 -/
/- generated from S3S9Ut.lean e1435737; hand patches follow (small-J S10 port) -/
/-
G2Num.S3S9Ut (S10b, stage 9 part 2; core 5c, model 3): the class data of one class at a unit vector ψ near v̂0.
For a class with classDataOf = some d whose L1 and LE enclose x1, xE (embedded at t): ut encloses u = uT(v̂0, x1, xE) and
‖u‖ ≤ nutf; cl_l encloses ⟨v̂_l, u⟩; for ψ within √2 θ0 of v̂0, ‖uT(ψ, x1, xE) - u‖ ≤ du (dinv bounds the change of
1/⟨·, L1⟩, dq that of ⟨·, LE⟩/⟨·, L1⟩²), hence ‖uT(ψ, x1, xE)‖ ≤ nut; for w within √2 θ_{l+1} of v̂_{l+1}, al_l holds
⟨w, uT(ψ, x1, xE)⟩ at t (rot_l).
-/
import G2SJ.S10IterS3y

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.S10

open G2Num.CertSJ3N G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 G2Num.CertSJ3Y.P14 G2Num.CertSJ3Y.IR MeasureTheory
open scoped InnerProductSpace

/-! ### uT -/

theorem s3_uT_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (φ a b : E) :
    uT φ a b = (⟪φ, a⟫_ℝ)⁻¹ • b - (⟪φ, b⟫_ℝ / ⟪φ, a⟫_ℝ ^ 2) • a := by
  unfold uT
  rw [smul_sub, smul_smul]
  congr 2
  ring

theorem s3_uT_neg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (φ a b : E) :
    uT (-φ) a b = -uT φ a b := by
  rw [s3_uT_eq, s3_uT_eq, inner_neg_left, inner_neg_left, inv_neg, neg_sq, neg_div, neg_smul, neg_smul]
  abel

/-- **the change of φ in uT**: with ⟨φ, a⟩ ≥ u > dU ≥ |⟨φ - ψ, a⟩|, |⟨φ - ψ, b⟩| ≤ dE and |⟨φ, b⟩| ≤ eU, the core's dinv and
dq bound the changes of 1/⟨·, a⟩ and ⟨·, b⟩/⟨·, a⟩², so ‖uT(ψ, a, b) - uT(φ, a, b)‖ ≤ ‖b‖ dinv + ‖a‖ dq -/
theorem s3_uT_change {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (φ ψ a b : E)
    {u dU dE eU di dq : ℝ} (hu : u ≤ ⟪φ, a⟫_ℝ) (hdU : |⟪φ, a⟫_ℝ - ⟪ψ, a⟫_ℝ| ≤ dU)
    (hdE : |⟪φ, b⟫_ℝ - ⟪ψ, b⟫_ℝ| ≤ dE) (heU : |⟪φ, b⟫_ℝ| ≤ eU) (hud : dU < u)
    (hdi : dU / u / (u - dU) ≤ di)
    (hdq : dE / (u - dU) / (u - dU) + eU * dU * (2 * u + dU) / u / u / (u - dU) / (u - dU) ≤ dq) :
    ‖uT ψ a b - uT φ a b‖ ≤ ‖b‖ * di + ‖a‖ * dq := by
  have hdU0 : 0 ≤ dU := le_trans (abs_nonneg _) hdU
  have heU0 : 0 ≤ eU := le_trans (abs_nonneg _) heU
  have hdE0 : 0 ≤ dE := le_trans (abs_nonneg _) hdE
  have hw : 0 < u - dU := by linarith
  have hu0 : 0 < u := by linarith
  have hwne := hw.ne'
  have hune := hu0.ne'
  have h1 := abs_le.mp hdU
  have haφ0 : 0 < ⟪φ, a⟫_ℝ := lt_of_lt_of_le hu0 hu
  have haψ' : u - dU ≤ ⟪ψ, a⟫_ℝ := by linarith [h1.2]
  have haψ0 : 0 < ⟪ψ, a⟫_ℝ := lt_of_lt_of_le hw haψ'
  have e : uT ψ a b - uT φ a b = ((⟪ψ, a⟫_ℝ)⁻¹ - (⟪φ, a⟫_ℝ)⁻¹) • b -
      (⟪ψ, b⟫_ℝ / ⟪ψ, a⟫_ℝ ^ 2 - ⟪φ, b⟫_ℝ / ⟪φ, a⟫_ℝ ^ 2) • a := by
    rw [s3_uT_eq, s3_uT_eq, sub_smul, sub_smul]; abel
  -- the change of 1/⟨·, a⟩
  have hden : (u - dU) * u ≤ ⟪ψ, a⟫_ℝ * ⟪φ, a⟫_ℝ := mul_le_mul haψ' hu hu0.le haψ0.le
  have hinv : |(⟪ψ, a⟫_ℝ)⁻¹ - (⟪φ, a⟫_ℝ)⁻¹| ≤ di := by
    rw [inv_sub_inv haψ0.ne' haφ0.ne', abs_div, abs_of_pos (mul_pos haψ0 haφ0)]
    calc |⟪φ, a⟫_ℝ - ⟪ψ, a⟫_ℝ| / (⟪ψ, a⟫_ℝ * ⟪φ, a⟫_ℝ) ≤ dU / (⟪ψ, a⟫_ℝ * ⟪φ, a⟫_ℝ) :=
          div_le_div_of_nonneg_right hdU (mul_pos haψ0 haφ0).le
      _ ≤ dU / ((u - dU) * u) := div_le_div_of_nonneg_left hdU0 (mul_pos hw hu0) hden
      _ = dU / u / (u - dU) := by rw [div_div, mul_comm]
      _ ≤ di := hdi
  -- the change of 1/⟨·, a⟩²
  have hq1 : |1 / ⟪ψ, a⟫_ℝ ^ 2 - 1 / ⟪φ, a⟫_ℝ ^ 2| ≤ dU * (2 * u + dU) / u / u / (u - dU) / (u - dU) := by
    have haψne := haψ0.ne'
    have haφne := haφ0.ne'
    have eid : 1 / ⟪ψ, a⟫_ℝ ^ 2 - 1 / ⟪φ, a⟫_ℝ ^ 2 = (⟪φ, a⟫_ℝ - ⟪ψ, a⟫_ℝ) *
        (1 / (⟪ψ, a⟫_ℝ ^ 2 * ⟪φ, a⟫_ℝ) + 1 / (⟪ψ, a⟫_ℝ * ⟪φ, a⟫_ℝ ^ 2)) := by
      field_simp; ring
    have hA : 1 / (⟪ψ, a⟫_ℝ ^ 2 * ⟪φ, a⟫_ℝ) ≤ 1 / ((u - dU) ^ 2 * u) :=
      one_div_le_one_div_of_le (mul_pos (pow_pos hw 2) hu0)
        (mul_le_mul (pow_le_pow_left₀ hw.le haψ' 2) hu hu0.le (pow_nonneg haψ0.le 2))
    have hB : 1 / (⟪ψ, a⟫_ℝ * ⟪φ, a⟫_ℝ ^ 2) ≤ 1 / ((u - dU) * u ^ 2) :=
      one_div_le_one_div_of_le (mul_pos hw (pow_pos hu0 2))
        (mul_le_mul haψ' (pow_le_pow_left₀ hu0.le hu 2) (pow_nonneg hu0.le 2) haψ0.le)
    have e1 : 1 / ((u - dU) ^ 2 * u) + 1 / ((u - dU) * u ^ 2) = (2 * u - dU) / u / u / (u - dU) / (u - dU) := by
      field_simp; ring
    have hsum : 1 / ((u - dU) ^ 2 * u) + 1 / ((u - dU) * u ^ 2) ≤ (2 * u + dU) / u / u / (u - dU) / (u - dU) := by
      rw [e1]
      apply div_le_div_of_nonneg_right _ hw.le
      apply div_le_div_of_nonneg_right _ hw.le
      apply div_le_div_of_nonneg_right _ hu0.le
      apply div_le_div_of_nonneg_right _ hu0.le
      linarith
    have hpos : 0 < 1 / (⟪ψ, a⟫_ℝ ^ 2 * ⟪φ, a⟫_ℝ) + 1 / (⟪ψ, a⟫_ℝ * ⟪φ, a⟫_ℝ ^ 2) :=
      add_pos (div_pos one_pos (mul_pos (pow_pos haψ0 2) haφ0)) (div_pos one_pos (mul_pos haψ0 (pow_pos haφ0 2)))
    rw [eid, abs_mul, abs_of_pos hpos]
    calc |⟪φ, a⟫_ℝ - ⟪ψ, a⟫_ℝ| * (1 / (⟪ψ, a⟫_ℝ ^ 2 * ⟪φ, a⟫_ℝ) + 1 / (⟪ψ, a⟫_ℝ * ⟪φ, a⟫_ℝ ^ 2))
        ≤ dU * ((2 * u + dU) / u / u / (u - dU) / (u - dU)) :=
          mul_le_mul hdU (le_trans (add_le_add hA hB) hsum) hpos.le hdU0
      _ = dU * (2 * u + dU) / u / u / (u - dU) / (u - dU) := by ring
  -- the change of ⟨·, b⟩/⟨·, a⟩²
  have hq : |⟪ψ, b⟫_ℝ / ⟪ψ, a⟫_ℝ ^ 2 - ⟪φ, b⟫_ℝ / ⟪φ, a⟫_ℝ ^ 2| ≤ dq := by
    have eid : ⟪ψ, b⟫_ℝ / ⟪ψ, a⟫_ℝ ^ 2 - ⟪φ, b⟫_ℝ / ⟪φ, a⟫_ℝ ^ 2 =
        (⟪ψ, b⟫_ℝ - ⟪φ, b⟫_ℝ) / ⟪ψ, a⟫_ℝ ^ 2 + ⟪φ, b⟫_ℝ * (1 / ⟪ψ, a⟫_ℝ ^ 2 - 1 / ⟪φ, a⟫_ℝ ^ 2) := by ring
    have hsq : (u - dU) ^ 2 ≤ ⟪ψ, a⟫_ℝ ^ 2 := pow_le_pow_left₀ hw.le haψ' 2
    have hX : |(⟪ψ, b⟫_ℝ - ⟪φ, b⟫_ℝ) / ⟪ψ, a⟫_ℝ ^ 2| ≤ dE / (u - dU) / (u - dU) := by
      rw [abs_div, abs_of_pos (pow_pos haψ0 2), abs_sub_comm]
      calc |⟪φ, b⟫_ℝ - ⟪ψ, b⟫_ℝ| / ⟪ψ, a⟫_ℝ ^ 2 ≤ dE / ⟪ψ, a⟫_ℝ ^ 2 :=
            div_le_div_of_nonneg_right hdE (pow_pos haψ0 2).le
        _ ≤ dE / (u - dU) ^ 2 := div_le_div_of_nonneg_left hdE0 (pow_pos hw 2) hsq
        _ = dE / (u - dU) / (u - dU) := by rw [div_div, sq]
    have hY : |⟪φ, b⟫_ℝ * (1 / ⟪ψ, a⟫_ℝ ^ 2 - 1 / ⟪φ, a⟫_ℝ ^ 2)| ≤
        eU * (dU * (2 * u + dU) / u / u / (u - dU) / (u - dU)) := by
      rw [abs_mul]; exact mul_le_mul heU hq1 (abs_nonneg _) heU0
    rw [eid]
    have hXa := abs_le.mp hX
    have hYa := abs_le.mp hY
    have e2 : eU * (dU * (2 * u + dU) / u / u / (u - dU) / (u - dU)) =
        eU * dU * (2 * u + dU) / u / u / (u - dU) / (u - dU) := by ring
    rw [e2] at hYa
    exact abs_le.mpr ⟨by linarith [hXa.1, hYa.1], by linarith [hXa.2, hYa.2]⟩
  rw [e]
  calc ‖((⟪ψ, a⟫_ℝ)⁻¹ - (⟪φ, a⟫_ℝ)⁻¹) • b - (⟪ψ, b⟫_ℝ / ⟪ψ, a⟫_ℝ ^ 2 - ⟪φ, b⟫_ℝ / ⟪φ, a⟫_ℝ ^ 2) • a‖
      ≤ ‖((⟪ψ, a⟫_ℝ)⁻¹ - (⟪φ, a⟫_ℝ)⁻¹) • b‖ + ‖(⟪ψ, b⟫_ℝ / ⟪ψ, a⟫_ℝ ^ 2 - ⟪φ, b⟫_ℝ / ⟪φ, a⟫_ℝ ^ 2) • a‖ :=
        norm_sub_le _ _
    _ = |(⟪ψ, a⟫_ℝ)⁻¹ - (⟪φ, a⟫_ℝ)⁻¹| * ‖b‖ + |⟪ψ, b⟫_ℝ / ⟪ψ, a⟫_ℝ ^ 2 - ⟪φ, b⟫_ℝ / ⟪φ, a⟫_ℝ ^ 2| * ‖a‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ di * ‖b‖ + dq * ‖a‖ :=
        add_le_add (mul_le_mul_of_nonneg_right hinv (norm_nonneg _)) (mul_le_mul_of_nonneg_right hq (norm_nonneg _))
    _ = ‖b‖ * di + ‖a‖ * dq := by ring

/-! ### the lets of classDataOf -/

def cdE1 (iv : IvData) (LE : VT) : TM := vdot (ctxOf iv) (VFOf iv)[0]! LE
def cdCe (iv : IvData) (L1 LE : VT) : TM := TM.mul (ctxOf iv) (cdE1 iv LE) (TM.inv (ctxOf iv) (cdU iv L1))
def cdUt (iv : IvData) (L1 LE : VT) : VT :=
  vsmul (ctxOf iv) (cdIu0 iv L1) (LE.sub (vsmul (ctxOf iv) (cdCe iv L1 LE) L1))
def cdClv (iv : IvData) (L1 LE : VT) : Array TM :=
  (Array.range 4).map (fun l => TM.mul (ctxOf iv) (vdot (ctxOf iv) (VFOf iv)[l]! (cdUt iv L1 LE)) (nrm2Of iv l))
def cdProj (iv : IvData) (L1 LE : VT) : VT :=
  (Array.range 4).foldl (fun p l => p.sub (vsmul (ctxOf iv) (TM.mul (ctxOf iv) (cdClv iv L1 LE)[l]! (nrm2Of iv l))
    (VFOf iv)[l]!)) (cdUt iv L1 LE)
def cdEN (iv : IvData) (LE : VT) : TM := TM.mul (ctxOf iv) (cdE1 iv LE) (nrm2Of iv 0)
def cdEU (iv : IvData) (LE : VT) : Int :=
  ((max (TM.lower (ctxOf iv) (cdEN iv LE)).natAbs (TM.upper (ctxOf iv) (cdEN iv LE)).natAbs : Nat) : Int)
def cdDE (iv : IvData) (LE : VT) : Int := umul (umul sq2C (thetaOf iv 0)) (vnorm (ctxOf iv) LE)
def cdDq (iv : IvData) (L1 LE : VT) : Int :=
  (SI.pt (cdDE iv LE) / (SI.pt (cdUun iv L1) - SI.pt (cdDU iv L1)) / (SI.pt (cdUun iv L1) - SI.pt (cdDU iv L1)) +
    SI.pt (cdEU iv LE) * SI.pt (cdDU iv L1) * (SI.smulN 2 (SI.pt (cdUun iv L1)) + SI.pt (cdDU iv L1)) /
      SI.pt (cdUun iv L1) / SI.pt (cdUun iv L1) / (SI.pt (cdUun iv L1) - SI.pt (cdDU iv L1)) /
      (SI.pt (cdUun iv L1) - SI.pt (cdDU iv L1))).hi
def cdDu (iv : IvData) (L1 LE : VT) : Int :=
  umul (vnorm (ctxOf iv) LE) (cdDinv iv L1) + umul (vnorm (ctxOf iv) L1) (cdDq iv L1 LE)
def cdRot (iv : IvData) (L1 LE : VT) : Array Int :=
  (Array.range 3).map (fun l => umul (umul sq2C (thetaOf iv (l + 1))) (vnorm (ctxOf iv) (cdUt iv L1 LE) + cdDu iv L1 LE) +
    cdDu iv L1 LE)

theorem classData_alf {iv : IvData} {s : ItSt} {typ pos : ℕ} {L1 LE : VT} {d : CData}
    (h : classDataOf iv s (typ, pos, L1, LE) = some d) : d.alf = #[(cdClv iv L1 LE)[1]!, (cdClv iv L1 LE)[2]!, (cdClv iv L1 LE)[3]!] := by
  unfold classDataOf classDataS at h
  dsimp only at h
  split_ifs at h with h1 h2 h3
  all_goals
    obtain rfl := Option.some.inj h
    rfl

theorem classData_al {iv : IvData} {s : ItSt} {typ pos : ℕ} {L1 LE : VT} {d : CData}
    (h : classDataOf iv s (typ, pos, L1, LE) = some d) : d.al = (Array.range 3).map (fun l => TM.addball (#[(cdClv iv L1 LE)[1]!, (cdClv iv L1 LE)[2]!,
        (cdClv iv L1 LE)[3]!])[l]! (cdRot iv L1 LE)[l]!) := by
  unfold classDataOf classDataS at h
  dsimp only at h
  split_ifs at h with h1 h2 h3
  all_goals
    obtain rfl := Option.some.inj h
    rfl

theorem classData_nut {iv : IvData} {s : ItSt} {typ pos : ℕ} {L1 LE : VT} {d : CData}
    (h : classDataOf iv s (typ, pos, L1, LE) = some d) : d.nut = vnorm (ctxOf iv) (cdUt iv L1 LE) + cdDu iv L1 LE := by
  unfold classDataOf classDataS at h
  dsimp only at h
  split_ifs at h with h1 h2 h3
  all_goals
    obtain rfl := Option.some.inj h
    rfl

theorem classData_q5 {iv : IvData} {s : ItSt} {typ pos : ℕ} {L1 LE : VT} {d : CData}
    (h : classDataOf iv s (typ, pos, L1, LE) = some d) : d.q5 = vnorm (ctxOf iv) (cdProj iv L1 LE) + umul (s6Of iv).thq (vnorm (ctxOf iv) (cdUt iv L1 LE)) + cdDu iv L1 LE := by
  unfold classDataOf classDataS at h
  dsimp only at h
  split_ifs at h with h1 h2 h3
  all_goals
    obtain rfl := Option.some.inj h
    rfl

theorem classData_nutf {iv : IvData} {s : ItSt} {typ pos : ℕ} {L1 LE : VT} {d : CData}
    (h : classDataOf iv s (typ, pos, L1, LE) = some d) : d.nutf = vnorm (ctxOf iv) (cdUt iv L1 LE) := by
  unfold classDataOf classDataS at h
  dsimp only at h
  split_ifs at h with h1 h2 h3
  all_goals
    obtain rfl := Option.some.inj h
    rfl

theorem classData_du {iv : IvData} {s : ItSt} {typ pos : ℕ} {L1 LE : VT} {d : CData}
    (h : classDataOf iv s (typ, pos, L1, LE) = some d) : d.du = cdDu iv L1 LE := by
  unfold classDataOf classDataS at h
  dsimp only at h
  split_ifs at h with h1 h2 h3
  all_goals
    obtain rfl := Option.some.inj h
    rfl

theorem classData_fields {iv : IvData} {s : ItSt} {typ pos : ℕ} {L1 LE : VT} {d : CData}
    (h : classDataOf iv s (typ, pos, L1, LE) = some d) :
    d.alf = #[(cdClv iv L1 LE)[1]!, (cdClv iv L1 LE)[2]!, (cdClv iv L1 LE)[3]!] ∧
      d.al = (Array.range 3).map (fun l => TM.addball (#[(cdClv iv L1 LE)[1]!, (cdClv iv L1 LE)[2]!,
        (cdClv iv L1 LE)[3]!])[l]! (cdRot iv L1 LE)[l]!) ∧
      d.nut = vnorm (ctxOf iv) (cdUt iv L1 LE) + cdDu iv L1 LE ∧
      d.q5 = vnorm (ctxOf iv) (cdProj iv L1 LE) + umul (s6Of iv).thq (vnorm (ctxOf iv) (cdUt iv L1 LE)) + cdDu iv L1 LE ∧
      d.nutf = vnorm (ctxOf iv) (cdUt iv L1 LE) ∧ d.du = cdDu iv L1 LE :=
  ⟨classData_alf h, classData_al h, classData_nut h, classData_q5 h, classData_nutf h, classData_du h⟩
theorem s3_range_map_get {β : Type} [Inhabited β] (f : ℕ → β) {n l : ℕ} (hl : l < n) :
    ((Array.range n).map f)[l]! = f l := by
  rw [getElem!_amap f (Array.range n) (by rw [Array.size_range]; exact hl),
    getElem!_pos (Array.range n) l (by rw [Array.size_range]; exact hl), Array.getElem_range]

theorem s3_si_sub (a b : SI) : a - b = SI.sub a b := rfl

theorem le_hi_of_mem {a : SI} {x : ℝ} (h : a.Mem x) : x ≤ (a.hi : ℝ) / 2 ^ Q := by
  rw [le_div_iff₀ (by positivity)]; exact h.2

/-- the core's dq bounds its real formula (variables, so that the kernel never evaluates the class data) -/
theorem s3_dq_gen (uU dU dE eU : ℤ) (h : dU < uU) (hu : 0 < uU) :
    (dE : ℝ) / 2 ^ Q / ((uU : ℝ) / 2 ^ Q - (dU : ℝ) / 2 ^ Q) / ((uU : ℝ) / 2 ^ Q - (dU : ℝ) / 2 ^ Q) +
      (eU : ℝ) / 2 ^ Q * ((dU : ℝ) / 2 ^ Q) * (2 * ((uU : ℝ) / 2 ^ Q) + (dU : ℝ) / 2 ^ Q) / ((uU : ℝ) / 2 ^ Q) /
        ((uU : ℝ) / 2 ^ Q) / ((uU : ℝ) / 2 ^ Q - (dU : ℝ) / 2 ^ Q) / ((uU : ℝ) / 2 ^ Q - (dU : ℝ) / 2 ^ Q) ≤
      ((SI.pt dE / (SI.pt uU - SI.pt dU) / (SI.pt uU - SI.pt dU) + SI.pt eU * SI.pt dU * (SI.smulN 2 (SI.pt uU) +
        SI.pt dU) / SI.pt uU / SI.pt uU / (SI.pt uU - SI.pt dU) / (SI.pt uU - SI.pt dU)).hi : ℝ) / 2 ^ Q := by
  have hw : (0 : ℤ) < (SI.pt uU - SI.pt dU).lo := by show (0 : ℤ) < uU - dU; omega
  have hu' : (0 : ℤ) < (SI.pt uU).lo := hu
  have hwm := SI.mem_sub (SI.mem_pt uU) (SI.mem_pt dU)
  have hm := SI.mem_add (SI.mem_div (SI.mem_div (SI.mem_pt dE) hwm (Or.inl hw)) hwm (Or.inl hw))
    (SI.mem_div (SI.mem_div (SI.mem_div (SI.mem_div (SI.mem_mul (SI.mem_mul (SI.mem_pt eU) (SI.mem_pt dU))
      (SI.mem_add (SI.mem_smulN 2 (SI.mem_pt uU)) (SI.mem_pt dU))) (SI.mem_pt uU) (Or.inl hu')) (SI.mem_pt uU)
      (Or.inl hu')) hwm (Or.inl hw)) hwm (Or.inl hw))
  have h1 := le_hi_of_mem hm
  have h2 : ((2 : ℤ) : ℝ) = 2 := by norm_num
  rw [h2] at h1
  simp only [s3_si_div, s3_si_mul, s3_si_add, s3_si_sub]
  exact h1

/-! ### the cut vectors -/

theorem s3_inner_vhat_vec (iv : IvData) (l : ℕ) (t : ℝ) (g : ℝ → ℕ → ℝ) :
    ⟪vhatL iv l t, embS3 (stE iv) (vecAt (nSt iv) g t)⟫_ℝ =
      (∑ j ∈ Finset.range (nSt iv), P14.vFrN iv l t j * g t j) / Real.sqrt (dotR (vFr iv l t) (vFr iv l t)) := by
  unfold vhatL
  rw [s3_inner_embS_iv, Finset.sum_div,
    Finset.sum_range (fun j => P14.vFrN iv l t j * g t j / Real.sqrt (dotR (vFr iv l t) (vFr iv l t)))]
  refine Finset.sum_congr rfl (fun (i : Fin (nSt iv)) _ => ?_)
  show vFr iv l t i / normR (vFr iv l t) * g t i.val =
    P14.vFrN iv l t i.val * g t i.val / Real.sqrt (dotR (vFr iv l t) (vFr iv l t))
  rw [show normR (vFr iv l t) = Real.sqrt (dotR (vFr iv l t) (vFr iv l t)) from rfl, div_mul_eq_mul_div]
  rfl

theorem vhat0_inner_memAt {iv : IvData} (hH : HypSJ iv) (hF : frameOk iv = true) {L : VT}
    {φ : ℝ → ℕ → ℝ} (hL : VTEncl ((s0Of iv).hq) L (nSt iv) φ) {t : ℝ} (ht : InI iv t) :
    TMMemAt (TM.mul (ctxOf iv) (vdot (ctxOf iv) (VFOf iv)[0]! L) (nrm2Of iv 0)) t
      ⟪vhatL iv 0 t, embS3 (stE iv) (vecAt (nSt iv) φ t)⟫_ℝ := by
  rw [s3_inner_vhat_vec, div_eq_mul_one_div]
  exact s3_memAt_of_encl (TM.encl_mul (encl_vdot (VF_encl iv hH (k := 0) (by norm_num)) hL)
    (nrm2_encl hH hF (k := 0) (by norm_num))) ht

theorem ut_encl {iv : IvData} (hH : HypSJ iv) (hF : frameOk iv = true) {L1 LE : VT}
    {φ1 φE : ℝ → ℕ → ℝ} (hL1 : VTEncl ((s0Of iv).hq) L1 (nSt iv) φ1)
    (hLE : VTEncl ((s0Of iv).hq) LE (nSt iv) φE) (hNZ : TM.rangeNZ (ctxOf iv) (cdU iv L1) = true) :
    VTEncl ((s0Of iv).hq) (cdUt iv L1 LE) (nSt iv) (fun t i =>
      Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t)) * (1 / ∑ j ∈ Finset.range (nSt iv), P14.vFrN iv 0 t j * φ1 t j) *
        (φE t i - (∑ j ∈ Finset.range (nSt iv), P14.vFrN iv 0 t j * φE t j) *
          (1 / ∑ j ∈ Finset.range (nSt iv), P14.vFrN iv 0 t j * φ1 t j) * φ1 t i)) := by
  have hVF := VF_encl iv hH (k := 0) (by norm_num)
  have hU := encl_vdot hVF hL1
  have hE1 := encl_vdot hVF hLE
  have hUi := TM.encl_inv (hQ_nonneg iv) hU (rangeNZ_spec hNZ)
  exact encl_vsmul (TM.encl_mul (sq0_encl hH hF) hUi) (VT.encl_sub hLE (encl_vsmul (TM.encl_mul hE1 hUi) hL1))

/-- the vector enclosed by ut is uT(v̂0, x1, xE) -/
theorem ut_vec (iv : IvData) {φ1 φE : ℝ → ℕ → ℝ} (t : ℝ)
    (hU : (∑ j ∈ Finset.range (nSt iv), P14.vFrN iv 0 t j * φ1 t j) ≠ 0)
    (hN : 0 < dotR (vFr iv 0 t) (vFr iv 0 t)) :
    embS3 (stE iv) (vecAt (nSt iv) (fun t i =>
      Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t)) * (1 / ∑ j ∈ Finset.range (nSt iv), P14.vFrN iv 0 t j * φ1 t j) *
        (φE t i - (∑ j ∈ Finset.range (nSt iv), P14.vFrN iv 0 t j * φE t j) *
          (1 / ∑ j ∈ Finset.range (nSt iv), P14.vFrN iv 0 t j * φ1 t j) * φ1 t i)) t) =
      uT (vhatL iv 0 t) (embS3 (stE iv) (vecAt (nSt iv) φ1 t)) (embS3 (stE iv) (vecAt (nSt iv) φE t)) := by
  rw [s3_uT_eq, s3_inner_vhat_vec, s3_inner_vhat_vec, ← embS_smul, ← embS_smul, ← embS_sub]
  congr 1
  set U := ∑ j ∈ Finset.range (nSt iv), P14.vFrN iv 0 t j * φ1 t j with hUd
  set E1 := ∑ j ∈ Finset.range (nSt iv), P14.vFrN iv 0 t j * φE t j with hEd
  set N := Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t)) with hNd
  have hN0 : N ≠ 0 := (Real.sqrt_pos.mpr hN).ne'
  have c1 : (U / N)⁻¹ = N * (1 / U) := by rw [inv_div]; ring
  have c2 : E1 / N / (U / N) ^ 2 = N * (1 / U) * (E1 * (1 / U)) := by field_simp
  rw [c1, c2]
  ext i
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  show N * (1 / U) * (φE t i.val - E1 * (1 / U) * φ1 t i.val) =
    N * (1 / U) * φE t i.val - N * (1 / U) * (E1 * (1 / U)) * φ1 t i.val
  ring

theorem cl_encl {iv : IvData} (hH : HypSJ iv) (hF : frameOk iv = true) {L1 LE : VT}
    {φ1 φE : ℝ → ℕ → ℝ} (hL1 : VTEncl ((s0Of iv).hq) L1 (nSt iv) φ1)
    (hLE : VTEncl ((s0Of iv).hq) LE (nSt iv) φE) (hNZ : TM.rangeNZ (ctxOf iv) (cdU iv L1) = true)
    {l : ℕ} (hl : l < 4) :
    TM.Encl ((s0Of iv).hq) (cdClv iv L1 LE)[l]! (fun t =>
      (∑ i ∈ Finset.range (nSt iv), P14.vFrN iv l t i *
        (Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t)) * (1 / ∑ j ∈ Finset.range (nSt iv), P14.vFrN iv 0 t j * φ1 t j) *
          (φE t i - (∑ j ∈ Finset.range (nSt iv), P14.vFrN iv 0 t j * φE t j) *
            (1 / ∑ j ∈ Finset.range (nSt iv), P14.vFrN iv 0 t j * φ1 t j) * φ1 t i))) *
        (1 / Real.sqrt (dotR (vFr iv l t) (vFr iv l t)))) := by
  unfold cdClv
  rw [s3_range_map_get _ hl]
  exact TM.encl_mul (encl_vdot (VF_encl iv hH hl) (ut_encl hH hF hL1 hLE hNZ))
    (nrm2_encl hH hF hl)

theorem s3_memAt_addball_c {f : TM} {t x c : ℝ} {r : ℤ} (hf : TMMemAt f t x) (hc : |c| * 2 ^ Q ≤ r) :
    TMMemAt (TM.addball f r) t (x + c) := by
  obtain ⟨α0, α1, α2, ρ, h0, h1, h2, hρ, e⟩ := hf
  refine ⟨α0 + c, α1, α2, ρ, ?_, h1, h2, hρ, by rw [e]; ring⟩
  obtain ⟨l, u⟩ := h0
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hc' := abs_le.mp (show |c * 2 ^ Q| ≤ (r : ℝ) by rw [abs_mul, abs_of_pos hQ0]; exact hc)
  show ((f.a0.lo - r : ℤ) : ℝ) ≤ (α0 + c) * 2 ^ Q ∧ (α0 + c) * 2 ^ Q ≤ ((f.a0.hi + r : ℤ) : ℝ)
  push_cast
  constructor <;> linarith [hc'.1, hc'.2]

theorem s3_lit3_get {α : Type} [Inhabited α] (a b c : α) :
    (#[a, b, c])[0]! = a ∧ (#[a, b, c])[1]! = b ∧ (#[a, b, c])[2]! = c := ⟨rfl, rfl, rfl⟩

theorem s3_sq2_le (θ : ℤ) (hθ : 0 ≤ (θ : ℝ)) : Real.sqrt 2 * (θ : ℝ) ≤ (umul sq2C θ : ℝ) := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hs2 := sq2C_ge
  have h1 := s3_umul_ge sq2C θ
  have h2 : Real.sqrt 2 * (θ : ℝ) * 2 ^ Q ≤ (sq2C : ℝ) * (θ : ℝ) := by
    calc Real.sqrt 2 * (θ : ℝ) * 2 ^ Q = (Real.sqrt 2 * 2 ^ Q) * (θ : ℝ) := by ring
      _ ≤ (sq2C : ℝ) * (θ : ℝ) := mul_le_mul_of_nonneg_right hs2 hθ
  calc Real.sqrt 2 * (θ : ℝ) ≤ (sq2C : ℝ) * (θ : ℝ) / 2 ^ Q := by rw [le_div_iff₀ hQ0]; exact h2
    _ ≤ _ := h1

theorem s3_theta_nonneg {y z : Lp ℝ 2 (mu3 3)} {θ : ℤ} (h : ‖y - z‖ ≤ Real.sqrt 2 * ((θ : ℝ) / 2 ^ Q)) :
    0 ≤ (θ : ℝ) := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have h1 : 0 ≤ Real.sqrt 2 * ((θ : ℝ) / 2 ^ Q) := le_trans (norm_nonneg _) h
  have h2 := mul_nonneg (nonneg_of_mul_nonneg_right h1 (by positivity)) hQ0.le
  rwa [div_mul_cancel₀ _ hQ0.ne'] at h2

/-! ### the class at ψ -/

/-- **the class data at ψ** (stage 9): for ψ within √2 θ0 of v̂0, the cut vectors x1, xE of a class satisfy
‖uT(v̂0, x1, xE)‖ ≤ nutf, ‖uT(ψ, x1, xE) - uT(v̂0, x1, xE)‖ ≤ du, ‖uT(ψ, x1, xE)‖ ≤ nut, alf_l holds ⟨v̂_{l+1}, uT(v̂0, x1, xE)⟩
and al_l holds ⟨w, uT(ψ, x1, xE)⟩ for every w within √2 θ_{l+1} of v̂_{l+1} -/
theorem class_ut {iv : IvData} (hH : HypSJ iv) (hF : frameOk iv = true) {s : ItSt}
    {typ pos : ℕ} {L1 LE : VT} {d : CData} (hd : classDataOf iv s (typ, pos, L1, LE) = some d)
    {φ1 φE : ℝ → ℕ → ℝ} (hL1 : VTEncl ((s0Of iv).hq) L1 (nSt iv) φ1)
    (hLE : VTEncl ((s0Of iv).hq) LE (nSt iv) φE) {t : ℝ} (ht : InI iv t) (ψ : Lp ℝ 2 (mu3 3))
    (hψ : ‖vhatL iv 0 t - ψ‖ ≤ Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q)) :
    ‖uT (vhatL iv 0 t) (embS3 (stE iv) (vecAt (nSt iv) φ1 t)) (embS3 (stE iv) (vecAt (nSt iv) φE t))‖ ≤
        (d.nutf : ℝ) / 2 ^ Q ∧
      ‖uT ψ (embS3 (stE iv) (vecAt (nSt iv) φ1 t)) (embS3 (stE iv) (vecAt (nSt iv) φE t)) -
        uT (vhatL iv 0 t) (embS3 (stE iv) (vecAt (nSt iv) φ1 t)) (embS3 (stE iv) (vecAt (nSt iv) φE t))‖ ≤
          (d.du : ℝ) / 2 ^ Q ∧
      ‖uT ψ (embS3 (stE iv) (vecAt (nSt iv) φ1 t)) (embS3 (stE iv) (vecAt (nSt iv) φE t))‖ ≤ (d.nut : ℝ) / 2 ^ Q ∧
      (∀ l < 3, TMMemAt d.alf[l]! t
        ⟪vhatL iv (l + 1) t, uT (vhatL iv 0 t) (embS3 (stE iv) (vecAt (nSt iv) φ1 t))
          (embS3 (stE iv) (vecAt (nSt iv) φE t))⟫_ℝ) ∧
      (∀ l < 3, ∀ w : Lp ℝ 2 (mu3 3), ‖vhatL iv (l + 1) t - w‖ ≤ Real.sqrt 2 * ((thetaOf iv (l + 1) : ℝ) / 2 ^ Q) →
        TMMemAt d.al[l]! t ⟪w, uT ψ (embS3 (stE iv) (vecAt (nSt iv) φ1 t))
          (embS3 (stE iv) (vecAt (nSt iv) φE t))⟫_ℝ) := by
  obtain ⟨hNZ, hlt, hdU0, -, -, -, -, -⟩ := classData_neps hd
  obtain ⟨hfa, hfal, hfnut, -, hfnutf, hfdu⟩ := classData_fields hd
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hst : IsEnum iv.L (stE iv) := s3_hst iv
  have hNpos := frDen_pos hH hF (k := 0) (by norm_num) ht
  have hu0 : (0 : ℤ) < cdUun iv L1 := lt_of_le_of_lt hdU0 hlt
  -- the facts from the enclosures, before abbreviating
  have hmU : TMMemAt (TM.mul (ctxOf iv) (cdU iv L1) (nrm2Of iv 0)) t
      ⟪vhatL iv 0 t, embS3 (stE iv) (vecAt (nSt iv) φ1 t)⟫_ℝ := vhat0_inner_memAt hH hF hL1 ht
  have hmE : TMMemAt (cdEN iv LE) t ⟪vhatL iv 0 t, embS3 (stE iv) (vecAt (nSt iv) φE t)⟫_ℝ :=
    vhat0_inner_memAt hH hF hLE ht
  have huU := s3_lower_le_at hmU ht
  have eU1 : cdUun iv L1 = TM.lower (ctxOf iv) (TM.mul (ctxOf iv) (cdU iv L1) (nrm2Of iv 0)) := rfl
  rw [← eU1] at huU
  have hvx1 : 0 < ⟪vhatL iv 0 t, embS3 (stE iv) (vecAt (nSt iv) φ1 t)⟫_ℝ :=
    lt_of_lt_of_le (div_pos (by exact_mod_cast hu0) hQ0) huU
  have hUt : (∑ j ∈ Finset.range (nSt iv), P14.vFrN iv 0 t j * φ1 t j) ≠ 0 := by
    intro h
    have e := s3_inner_vhat_vec iv 0 t φ1
    rw [h, zero_div] at e
    linarith
  have hut := ut_encl hH hF hL1 hLE hNZ
  have hvec := ut_vec iv t hUt hNpos (φE := φE)
  have hcl : ∀ l < 4, TMMemAt (cdClv iv L1 LE)[l]! t
      ⟪vhatL iv l t, uT (vhatL iv 0 t) (embS3 (stE iv) (vecAt (nSt iv) φ1 t))
        (embS3 (stE iv) (vecAt (nSt iv) φE t))⟫_ℝ := fun l hl => by
    have hm := s3_memAt_of_encl (cl_encl hH hF hL1 hLE hNZ hl) ht
    rw [← hvec, s3_inner_vhat_vec, div_eq_mul_one_div]
    exact hm
  have hnorm : ∀ g : ℝ → ℕ → ℝ, ∀ L : VT, VTEncl ((s0Of iv).hq) L (nSt iv) g →
      ‖embS3 (stE iv) (vecAt (nSt iv) g t)‖ ≤ (vnorm (ctxOf iv) L : ℝ) / 2 ^ Q := fun g L hg => by
    rw [le_div_iff₀ hQ0, norm_embSN3 hst]
    show ‖(WithLp.toLp 2 (fun i : Fin (nSt iv) => g t i.val) : EuclideanSpace ℝ (Fin (nSt iv)))‖ * 2 ^ Q ≤ _
    rw [norm_toLp_eq]; exact vnorm_ge hg ht
  have hutn := hnorm _ _ hut
  rw [hvec] at hutn
  have hx1n := hnorm φ1 L1 hL1
  have hxEn := hnorm φE LE hLE
  have hθ0 : 0 ≤ (thetaOf iv 0 : ℝ) := s3_theta_nonneg hψ
  -- abbreviations
  set x1 := embS3 (stE iv) (vecAt (nSt iv) φ1 t) with hx1
  set xE := embS3 (stE iv) (vecAt (nSt iv) φE t) with hxE
  set v := vhatL iv 0 t with hv
  have heU : |⟪v, xE⟫_ℝ| ≤ ((cdEU iv LE : ℤ) : ℝ) / 2 ^ Q := by
    have hl := s3_lower_le_at hmE ht
    have hu := s3_le_upper_at hmE ht
    have hl2 : |TM.lower (ctxOf iv) (cdEN iv LE)| ≤ cdEU iv LE := by
      unfold cdEU; rw [Nat.cast_max, Int.natCast_natAbs, Int.natCast_natAbs]; exact le_max_left _ _
    have hu2 : |TM.upper (ctxOf iv) (cdEN iv LE)| ≤ cdEU iv LE := by
      unfold cdEU; rw [Nat.cast_max, Int.natCast_natAbs, Int.natCast_natAbs]; exact le_max_right _ _
    have hl3 : (|(TM.lower (ctxOf iv) (cdEN iv LE) : ℝ)|) ≤ (cdEU iv LE : ℝ) := by exact_mod_cast hl2
    have hu3 : (|(TM.upper (ctxOf iv) (cdEN iv LE) : ℝ)|) ≤ (cdEU iv LE : ℝ) := by exact_mod_cast hu2
    have hl4 := neg_abs_le (TM.lower (ctxOf iv) (cdEN iv LE) : ℝ)
    have hu4 := le_abs_self (TM.upper (ctxOf iv) (cdEN iv LE) : ℝ)
    have hl5 : -((cdEU iv LE : ℝ) / 2 ^ Q) ≤ ⟪v, xE⟫_ℝ := by
      rw [← neg_div]; exact le_trans (div_le_div_of_nonneg_right (by linarith) hQ0.le) hl
    have hu5 : ⟪v, xE⟫_ℝ ≤ (cdEU iv LE : ℝ) / 2 ^ Q :=
      le_trans hu (div_le_div_of_nonneg_right (by linarith) hQ0.le)
    exact abs_le.mpr ⟨hl5, hu5⟩
  have hsθ : ∀ (θ : ℤ) (L : VT) (y : Lp ℝ 2 (mu3 3)), 0 ≤ (θ : ℝ) → ‖y‖ ≤ (vnorm (ctxOf iv) L : ℝ) / 2 ^ Q →
      Real.sqrt 2 * ((θ : ℝ) / 2 ^ Q) * ‖y‖ ≤ ((umul (umul sq2C θ) (vnorm (ctxOf iv) L) : ℤ) : ℝ) / 2 ^ Q := by
    intro θ L y hθ hy
    have hm1 := s3_sq2_le θ hθ
    have hm0 : 0 ≤ Real.sqrt 2 * (θ : ℝ) := mul_nonneg (Real.sqrt_nonneg 2) hθ
    have h2 := s3_umul_ge (umul sq2C θ) (vnorm (ctxOf iv) L)
    calc Real.sqrt 2 * ((θ : ℝ) / 2 ^ Q) * ‖y‖ = (Real.sqrt 2 * (θ : ℝ)) * ‖y‖ / 2 ^ Q := by ring
      _ ≤ (umul sq2C θ : ℝ) * ((vnorm (ctxOf iv) L : ℝ) / 2 ^ Q) / 2 ^ Q :=
          div_le_div_of_nonneg_right (mul_le_mul hm1 hy (norm_nonneg y) (le_trans hm0 hm1)) hQ0.le
      _ = (umul sq2C θ : ℝ) * (vnorm (ctxOf iv) L : ℝ) / 2 ^ Q / 2 ^ Q := by ring
      _ ≤ _ := div_le_div_of_nonneg_right h2 hQ0.le
  -- (a) ‖uT(v, x1, xE)‖ ≤ nutf
  have ha : ‖uT v x1 xE‖ ≤ (d.nutf : ℝ) / 2 ^ Q := by rw [hfnutf]; exact hutn
  -- (b) the change to ψ
  have hdU : |⟪v, x1⟫_ℝ - ⟪ψ, x1⟫_ℝ| ≤ ((cdDU iv L1 : ℤ) : ℝ) / 2 ^ Q := by
    unfold cdDU
    rw [← inner_sub_left]
    exact le_trans (abs_real_inner_le_norm _ _) (le_trans (mul_le_mul_of_nonneg_right hψ (norm_nonneg _))
      (hsθ (thetaOf iv 0) L1 x1 hθ0 hx1n))
  have hdE : |⟪v, xE⟫_ℝ - ⟪ψ, xE⟫_ℝ| ≤ ((cdDE iv LE : ℤ) : ℝ) / 2 ^ Q := by
    unfold cdDE
    rw [← inner_sub_left]
    exact le_trans (abs_real_inner_le_norm _ _) (le_trans (mul_le_mul_of_nonneg_right hψ (norm_nonneg _))
      (hsθ (thetaOf iv 0) LE xE hθ0 hxEn))
  have hud : ((cdDU iv L1 : ℤ) : ℝ) / 2 ^ Q < ((cdUun iv L1 : ℤ) : ℝ) / 2 ^ Q :=
    div_lt_div_of_pos_right (by exact_mod_cast hlt) hQ0
  have hdi : ((cdDU iv L1 : ℤ) : ℝ) / 2 ^ Q / (((cdUun iv L1 : ℤ) : ℝ) / 2 ^ Q) /
      (((cdUun iv L1 : ℤ) : ℝ) / 2 ^ Q - ((cdDU iv L1 : ℤ) : ℝ) / 2 ^ Q) ≤ (cdDinv iv L1 : ℝ) / 2 ^ Q := by
    have h1 := SI.mem_div (SI.mem_pt (cdDU iv L1)) (SI.mem_pt (cdUun iv L1))
      (Or.inl (show (0 : ℤ) < (SI.pt (cdUun iv L1)).lo from hu0))
    have h2 := SI.mem_div h1 (SI.mem_sub (SI.mem_pt (cdUun iv L1)) (SI.mem_pt (cdDU iv L1)))
      (Or.inl (show (0 : ℤ) < (SI.sub (SI.pt (cdUun iv L1)) (SI.pt (cdDU iv L1))).lo by
        show (0 : ℤ) < cdUun iv L1 - cdDU iv L1; omega))
    have hdinvf : cdDinv = fun (iv : IvData) (L1 : VT) =>
        (SI.pt (cdDU iv L1) / SI.pt (cdUun iv L1) / (SI.pt (cdUun iv L1) - SI.pt (cdDU iv L1))).hi := rfl
    rw [congrFun (congrFun hdinvf iv) L1, le_div_iff₀ hQ0]
    simp only [s3_si_div, s3_si_sub]
    exact h2.2
  have hdqf : cdDq = fun (iv : IvData) (L1 LE : VT) =>
      (SI.pt (cdDE iv LE) / (SI.pt (cdUun iv L1) - SI.pt (cdDU iv L1)) / (SI.pt (cdUun iv L1) - SI.pt (cdDU iv L1)) +
        SI.pt (cdEU iv LE) * SI.pt (cdDU iv L1) * (SI.smulN 2 (SI.pt (cdUun iv L1)) + SI.pt (cdDU iv L1)) /
          SI.pt (cdUun iv L1) / SI.pt (cdUun iv L1) / (SI.pt (cdUun iv L1) - SI.pt (cdDU iv L1)) /
          (SI.pt (cdUun iv L1) - SI.pt (cdDU iv L1))).hi := rfl
  have hdq : ((cdDE iv LE : ℤ) : ℝ) / 2 ^ Q / (((cdUun iv L1 : ℤ) : ℝ) / 2 ^ Q - ((cdDU iv L1 : ℤ) : ℝ) / 2 ^ Q) /
      (((cdUun iv L1 : ℤ) : ℝ) / 2 ^ Q - ((cdDU iv L1 : ℤ) : ℝ) / 2 ^ Q) +
      ((cdEU iv LE : ℤ) : ℝ) / 2 ^ Q * (((cdDU iv L1 : ℤ) : ℝ) / 2 ^ Q) *
        (2 * (((cdUun iv L1 : ℤ) : ℝ) / 2 ^ Q) + ((cdDU iv L1 : ℤ) : ℝ) / 2 ^ Q) / (((cdUun iv L1 : ℤ) : ℝ) / 2 ^ Q) /
        (((cdUun iv L1 : ℤ) : ℝ) / 2 ^ Q) / (((cdUun iv L1 : ℤ) : ℝ) / 2 ^ Q - ((cdDU iv L1 : ℤ) : ℝ) / 2 ^ Q) /
        (((cdUun iv L1 : ℤ) : ℝ) / 2 ^ Q - ((cdDU iv L1 : ℤ) : ℝ) / 2 ^ Q) ≤ (cdDq iv L1 LE : ℝ) / 2 ^ Q := by
    have e := congrFun (congrFun (congrFun hdqf iv) L1) LE
    rw [e]
    exact s3_dq_gen _ _ _ _ hlt hu0
  have hchg := s3_uT_change v ψ x1 xE huU hdU hdE heU hud hdi hdq
  have hdi0 : (0 : ℝ) ≤ (cdDinv iv L1 : ℝ) / 2 ^ Q :=
    le_trans (div_nonneg (div_nonneg (div_nonneg (by exact_mod_cast hdU0) hQ0.le)
      (div_pos (by exact_mod_cast hu0) hQ0).le) (by linarith)) hdi
  have hdq0 : (0 : ℝ) ≤ (cdDq iv L1 LE : ℝ) / 2 ^ Q := by
    refine le_trans ?_ hdq
    have hw : (0 : ℝ) < ((cdUun iv L1 : ℤ) : ℝ) / 2 ^ Q - ((cdDU iv L1 : ℤ) : ℝ) / 2 ^ Q := by linarith
    have hdE0 : (0 : ℝ) ≤ ((cdDE iv LE : ℤ) : ℝ) / 2 ^ Q := le_trans (abs_nonneg _) hdE
    have heU0 : (0 : ℝ) ≤ ((cdEU iv LE : ℤ) : ℝ) / 2 ^ Q := le_trans (abs_nonneg _) heU
    have hdU0' : (0 : ℝ) ≤ ((cdDU iv L1 : ℤ) : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast hdU0) hQ0.le
    have hu0' : (0 : ℝ) < ((cdUun iv L1 : ℤ) : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hu0) hQ0
    have hA := div_nonneg (div_nonneg hdE0 hw.le) hw.le
    have hB := div_nonneg (div_nonneg (div_nonneg (div_nonneg (mul_nonneg (mul_nonneg heU0 hdU0')
      (by linarith : (0 : ℝ) ≤ 2 * (((cdUun iv L1 : ℤ) : ℝ) / 2 ^ Q) + ((cdDU iv L1 : ℤ) : ℝ) / 2 ^ Q))
      hu0'.le) hu0'.le) hw.le) hw.le
    linarith
  have hb : ‖uT ψ x1 xE - uT v x1 xE‖ ≤ (d.du : ℝ) / 2 ^ Q := by
    rw [hfdu]
    refine le_trans hchg ?_
    have h1 := s3_umul_ge (vnorm (ctxOf iv) LE) (cdDinv iv L1)
    have h2 := s3_umul_ge (vnorm (ctxOf iv) L1) (cdDq iv L1 LE)
    unfold cdDu
    push_cast
    rw [add_div]
    have k1 : ‖xE‖ * ((cdDinv iv L1 : ℝ) / 2 ^ Q) ≤ (umul (vnorm (ctxOf iv) LE) (cdDinv iv L1) : ℝ) / 2 ^ Q := by
      calc ‖xE‖ * ((cdDinv iv L1 : ℝ) / 2 ^ Q) ≤ (vnorm (ctxOf iv) LE : ℝ) / 2 ^ Q * ((cdDinv iv L1 : ℝ) / 2 ^ Q) :=
            mul_le_mul_of_nonneg_right hxEn hdi0
        _ = (vnorm (ctxOf iv) LE : ℝ) * (cdDinv iv L1 : ℝ) / 2 ^ Q / 2 ^ Q := by ring
        _ ≤ _ := div_le_div_of_nonneg_right h1 hQ0.le
    have k2 : ‖x1‖ * ((cdDq iv L1 LE : ℝ) / 2 ^ Q) ≤ (umul (vnorm (ctxOf iv) L1) (cdDq iv L1 LE) : ℝ) / 2 ^ Q := by
      calc ‖x1‖ * ((cdDq iv L1 LE : ℝ) / 2 ^ Q) ≤ (vnorm (ctxOf iv) L1 : ℝ) / 2 ^ Q * ((cdDq iv L1 LE : ℝ) / 2 ^ Q) :=
            mul_le_mul_of_nonneg_right hx1n hdq0
        _ = (vnorm (ctxOf iv) L1 : ℝ) * (cdDq iv L1 LE : ℝ) / 2 ^ Q / 2 ^ Q := by ring
        _ ≤ _ := div_le_div_of_nonneg_right h2 hQ0.le
    linarith
  -- (c) ‖uT(ψ, x1, xE)‖ ≤ nut
  have hc : ‖uT ψ x1 xE‖ ≤ (d.nut : ℝ) / 2 ^ Q := by
    have h1 := norm_sub_norm_le (uT ψ x1 xE) (uT v x1 xE)
    have ha' := ha
    have hb' := hb
    rw [hfnutf] at ha'
    rw [hfdu] at hb'
    rw [hfnut]; push_cast; rw [add_div]
    linarith
  -- (d) alf
  have hd' : ∀ l < 3, TMMemAt d.alf[l]! t ⟪vhatL iv (l + 1) t, uT v x1 xE⟫_ℝ := fun l hl => by
    rw [hfa]
    interval_cases l
    · rw [(s3_lit3_get _ _ _).1]; exact hcl 1 (by norm_num)
    · rw [(s3_lit3_get _ _ _).2.1]; exact hcl 2 (by norm_num)
    · rw [(s3_lit3_get _ _ _).2.2]; exact hcl 3 (by norm_num)
  refine ⟨ha, hb, hc, hd', ?_⟩
  -- (e) al
  intro l hl w hw
  have hal : d.al[l]! = TM.addball d.alf[l]! (cdRot iv L1 LE)[l]! := by
    rw [hfal, s3_range_map_get _ hl, hfa]
  rw [hal]
  have hv1 := vhatL_unit hH hF (k := l + 1) (by omega) ht
  have hθl : 0 ≤ (thetaOf iv (l + 1) : ℝ) := s3_theta_nonneg hw
  have hnut0 : (0 : ℝ) ≤ ((vnorm (ctxOf iv) (cdUt iv L1 LE) + cdDu iv L1 LE : ℤ) : ℝ) := by
    have h1 := le_trans (norm_nonneg _) hc
    rw [hfnut] at h1
    have h2 := mul_nonneg h1 hQ0.le
    rwa [div_mul_cancel₀ _ hQ0.ne'] at h2
  have k1 : |⟪w - vhatL iv (l + 1) t, uT ψ x1 xE⟫_ℝ| * 2 ^ Q ≤
      (umul (umul sq2C (thetaOf iv (l + 1))) (vnorm (ctxOf iv) (cdUt iv L1 LE) + cdDu iv L1 LE) : ℝ) := by
    have hc' := hc
    rw [hfnut] at hc'
    have hk : |⟪w - vhatL iv (l + 1) t, uT ψ x1 xE⟫_ℝ| ≤
        Real.sqrt 2 * ((thetaOf iv (l + 1) : ℝ) / 2 ^ Q) *
          (((vnorm (ctxOf iv) (cdUt iv L1 LE) + cdDu iv L1 LE : ℤ) : ℝ) / 2 ^ Q) := by
      refine le_trans (abs_real_inner_le_norm _ _) (mul_le_mul ?_ hc' (norm_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg 2) (div_nonneg hθl hQ0.le)))
      rw [norm_sub_rev]; exact hw
    have hm1 := s3_sq2_le (thetaOf iv (l + 1)) hθl
    have h3 := s3_umul_ge (umul sq2C (thetaOf iv (l + 1))) (vnorm (ctxOf iv) (cdUt iv L1 LE) + cdDu iv L1 LE)
    calc |⟪w - vhatL iv (l + 1) t, uT ψ x1 xE⟫_ℝ| * 2 ^ Q ≤ Real.sqrt 2 * ((thetaOf iv (l + 1) : ℝ) / 2 ^ Q) *
          (((vnorm (ctxOf iv) (cdUt iv L1 LE) + cdDu iv L1 LE : ℤ) : ℝ) / 2 ^ Q) * 2 ^ Q :=
          mul_le_mul_of_nonneg_right hk hQ0.le
      _ = Real.sqrt 2 * (thetaOf iv (l + 1) : ℝ) *
          ((vnorm (ctxOf iv) (cdUt iv L1 LE) + cdDu iv L1 LE : ℤ) : ℝ) / 2 ^ Q := by
          field_simp
      _ ≤ (umul sq2C (thetaOf iv (l + 1)) : ℝ) *
          ((vnorm (ctxOf iv) (cdUt iv L1 LE) + cdDu iv L1 LE : ℤ) : ℝ) / 2 ^ Q :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hm1 hnut0) hQ0.le
      _ ≤ _ := h3
  have k2 : |⟪vhatL iv (l + 1) t, uT ψ x1 xE - uT v x1 xE⟫_ℝ| * 2 ^ Q ≤ (cdDu iv L1 LE : ℝ) := by
    have hb' := hb
    rw [hfdu] at hb'
    have hk : |⟪vhatL iv (l + 1) t, uT ψ x1 xE - uT v x1 xE⟫_ℝ| ≤ (cdDu iv L1 LE : ℝ) / 2 ^ Q := by
      refine le_trans (abs_real_inner_le_norm _ _) ?_
      rw [hv1, one_mul]; exact hb'
    have h2 := mul_le_mul_of_nonneg_right hk hQ0.le
    rwa [div_mul_cancel₀ _ hQ0.ne'] at h2
  have hrot : |⟪w, uT ψ x1 xE⟫_ℝ - ⟪vhatL iv (l + 1) t, uT v x1 xE⟫_ℝ| * 2 ^ Q ≤ ((cdRot iv L1 LE)[l]! : ℝ) := by
    have e1 : ⟪w, uT ψ x1 xE⟫_ℝ - ⟪vhatL iv (l + 1) t, uT v x1 xE⟫_ℝ =
        ⟪w - vhatL iv (l + 1) t, uT ψ x1 xE⟫_ℝ + ⟪vhatL iv (l + 1) t, uT ψ x1 xE - uT v x1 xE⟫_ℝ := by
      rw [inner_sub_left, inner_sub_right]; ring
    have habs := abs_add_le (⟪w - vhatL iv (l + 1) t, uT ψ x1 xE⟫_ℝ) (⟪vhatL iv (l + 1) t, uT ψ x1 xE - uT v x1 xE⟫_ℝ)
    rw [e1]
    unfold cdRot
    rw [s3_range_map_get _ hl]
    push_cast
    calc |⟪w - vhatL iv (l + 1) t, uT ψ x1 xE⟫_ℝ + ⟪vhatL iv (l + 1) t, uT ψ x1 xE - uT v x1 xE⟫_ℝ| * 2 ^ Q
        ≤ (|⟪w - vhatL iv (l + 1) t, uT ψ x1 xE⟫_ℝ| + |⟪vhatL iv (l + 1) t, uT ψ x1 xE - uT v x1 xE⟫_ℝ|) * 2 ^ Q :=
          mul_le_mul_of_nonneg_right habs hQ0.le
      _ = |⟪w - vhatL iv (l + 1) t, uT ψ x1 xE⟫_ℝ| * 2 ^ Q +
          |⟪vhatL iv (l + 1) t, uT ψ x1 xE - uT v x1 xE⟫_ℝ| * 2 ^ Q := by ring
      _ ≤ _ := add_le_add k1 k2
  have hmem := s3_memAt_addball_c (hd' l hl) hrot
  have e2 : ⟪vhatL iv (l + 1) t, uT v x1 xE⟫_ℝ + (⟪w, uT ψ x1 xE⟫_ℝ - ⟪vhatL iv (l + 1) t, uT v x1 xE⟫_ℝ) =
      ⟪w, uT ψ x1 xE⟫_ℝ := by ring
  rw [e2] at hmem
  exact hmem

end G2Num.CertSJ3Y.S10
