/- generated from S3S9Q5.lean 1d425714; hand patches follow (small-J S10 port) -/
/-
G2Num.S3S9Q5 (S10b, stage 9 part 3; core 5c, model 4): the Q5 bound of one class at ψ.
proj = ut - Σ_{l<4} ⟨v̂_l, ut⟩ v̂_l (vnorm q5f), Q5 v̂_l = Q5(v̂_l - ⟨φ_{l+1}, v̂_l⟩ φ_{l+1}) has norm ≤ θ_l (the sine form, S6),
Σ_l ⟨v̂_l, u⟩² ≤ (1 + ef)‖u‖² (the Gram deviation ef of the frame, S6) and √(1 + ef) ≤ 1/√(1 - ef), so
‖Q5 uT(v̂0, x1, xE)‖ ≤ q5f + thq nutf and ‖Q5 uT(ψ, x1, xE)‖ ≤ q5f + thq nutf + du = q5.
-/
import G2SJ3.S9UtS

set_option autoImplicit false

open Lean Meta Elab Term in
/-- `s3_sub% e k j` : the k-th constructor argument v of the weak head normal form of e; for j = 0 v itself, for
j = 1, 2 the divisor, dividend of v = (N / D).hi. It states a stage-6 field at symbolic arguments in the exact form the
kernel reaches by unfolding, so that the kernel compares it syntactically and never evaluates the SI division (whose
divisor √(1 - ef) carries SQ = 2^512 inside Nat.sqrt). -/
elab "s3_sub% " e:term:max k:num j:num : term => do
  let e ← elabTerm e none
  let s ← whnf e
  let args := s.getAppArgs
  unless k.getNat < args.size do throwError "s3_sub%: no argument {k.getNat}"
  let v := args[k.getNat]!
  match j.getNat with
  | 0 => return v
  | n => do
    let d := if v.isProj then v.projExpr! else v.appArg!
    let dargs := d.getAppArgs
    unless n ≤ dargs.size do throwError "s3_sub%: no part {n}"
    return dargs[dargs.size - n]!

noncomputable section

namespace G2Num.CertSJ4.S10

open G2S4a G2Kernel G2Num.PilotS4c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.CertSJ4.P14 G2Num.CertSJ4.IR MeasureTheory
open scoped InnerProductSpace

/-! ### near-orthonormal frames and Q5 -/

/-- the Gram upper bound of a near-orthonormal frame (the companion of frame_gram_lower) -/
theorem s3_frame_gram_upper {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ} (w : Fin k → E) (ε : ℝ)
    (hε : Real.sqrt (∑ a, ∑ b, (⟪w a, w b⟫_ℝ - if a = b then 1 else 0) ^ 2) ≤ ε) (c : Fin k → ℝ) :
    ‖∑ a, c a • w a‖ ^ 2 ≤ (1 + ε) * ∑ a, c a ^ 2 := by
  have hexp0 : ‖∑ a, c a • w a‖ ^ 2 = ∑ a, ∑ b, c a * c b * ⟪w a, w b⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [real_inner_comm (w a) (w b)]
    ring
  have hdiag : ∑ a, ∑ b, (if a = b then (1 : ℝ) else 0) * (c a * c b) = ∑ a, c a ^ 2 := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a (fun b _ hb => by rw [ite_eq_right (Ne.symm hb), zero_mul])
      (fun h => absurd (Finset.mem_univ a) h)]
    rw [ite_eq_left rfl, one_mul, sq]
  have hexp : ‖∑ a, c a • w a‖ ^ 2 =
      ∑ a, c a ^ 2 + ∑ a, ∑ b, (⟪w a, w b⟫_ℝ - if a = b then 1 else 0) * (c a * c b) := by
    rw [hexp0, ← hdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  have hcs : |∑ a, ∑ b, (⟪w a, w b⟫_ℝ - if a = b then 1 else 0) * (c a * c b)| ≤ ε * ∑ a, c a ^ 2 := by
    have h1 : (∑ a, ∑ b, (⟪w a, w b⟫_ℝ - if a = b then 1 else 0) * (c a * c b)) ^ 2 ≤
        (∑ a, ∑ b, (⟪w a, w b⟫_ℝ - if a = b then 1 else 0) ^ 2) * (∑ a, ∑ b, (c a * c b) ^ 2) := by
      rw [← Finset.sum_product', ← Finset.sum_product', ← Finset.sum_product']
      exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have hcc : ∑ a, ∑ b, (c a * c b) ^ 2 = (∑ a, c a ^ 2) ^ 2 := by
      rw [sq (∑ a, c a ^ 2), Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [hcc] at h1
    have h2 := Real.abs_le_sqrt h1
    have hD0 : (0 : ℝ) ≤ ∑ a, ∑ b, (⟪w a, w b⟫_ℝ - if a = b then 1 else 0) ^ 2 :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
    rw [Real.sqrt_mul hD0, Real.sqrt_sq (Finset.sum_nonneg fun a _ => sq_nonneg (c a))] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right hε (Finset.sum_nonneg fun a _ => sq_nonneg (c a)))
  rw [hexp]
  have h3 := le_abs_self (∑ a, ∑ b, (⟪w a, w b⟫_ℝ - if a = b then 1 else 0) * (c a * c b))
  linarith

/-- Bessel's inequality for a near-orthonormal frame: (Σ_a ⟨w_a, u⟩²)^{1/2} ≤ (1 + ε)^{1/2} ‖u‖ -/
theorem s3_bessel_upper {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {k : ℕ} (w : Fin k → E) (ε : ℝ)
    (hε : Real.sqrt (∑ a, ∑ b, (⟪w a, w b⟫_ℝ - if a = b then 1 else 0) ^ 2) ≤ ε) (hε0 : 0 ≤ 1 + ε) (u : E) :
    Real.sqrt (∑ a, ⟪w a, u⟫_ℝ ^ 2) ≤ Real.sqrt (1 + ε) * ‖u‖ := by
  have h1 : ∑ a, ⟪w a, u⟫_ℝ ^ 2 = ⟪∑ a, ⟪w a, u⟫_ℝ • w a, u⟫_ℝ := by
    rw [sum_inner]; refine Finset.sum_congr rfl fun a _ => ?_; rw [real_inner_smul_left, sq]
  have h2 := s3_frame_gram_upper w ε hε (fun a => ⟪w a, u⟫_ℝ)
  have hS0 : 0 ≤ ∑ a, ⟪w a, u⟫_ℝ ^ 2 := Finset.sum_nonneg fun a _ => sq_nonneg _
  have h3 : ∑ a, ⟪w a, u⟫_ℝ ^ 2 ≤ ‖∑ a, ⟪w a, u⟫_ℝ • w a‖ * ‖u‖ := by rw [h1]; exact real_inner_le_norm _ _
  have h4 : (∑ a, ⟪w a, u⟫_ℝ ^ 2) * (∑ a, ⟪w a, u⟫_ℝ ^ 2) ≤ (∑ a, ⟪w a, u⟫_ℝ ^ 2) * ((1 + ε) * ‖u‖ ^ 2) := by
    calc (∑ a, ⟪w a, u⟫_ℝ ^ 2) * (∑ a, ⟪w a, u⟫_ℝ ^ 2) ≤ (‖∑ a, ⟪w a, u⟫_ℝ • w a‖ * ‖u‖) ^ 2 := by
          rw [← sq]; exact pow_le_pow_left₀ hS0 h3 2
      _ = ‖∑ a, ⟪w a, u⟫_ℝ • w a‖ ^ 2 * ‖u‖ ^ 2 := by ring
      _ ≤ (1 + ε) * (∑ a, ⟪w a, u⟫_ℝ ^ 2) * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      _ = (∑ a, ⟪w a, u⟫_ℝ ^ 2) * ((1 + ε) * ‖u‖ ^ 2) := by ring
  have h5 : ∑ a, ⟪w a, u⟫_ℝ ^ 2 ≤ (1 + ε) * ‖u‖ ^ 2 := by
    rcases eq_or_lt_of_le hS0 with h | h
    · rw [← h]; exact mul_nonneg hε0 (sq_nonneg _)
    · exact le_of_mul_le_mul_left h4 h
  calc Real.sqrt (∑ a, ⟪w a, u⟫_ℝ ^ 2) ≤ Real.sqrt ((1 + ε) * ‖u‖ ^ 2) := Real.sqrt_le_sqrt h5
    _ = Real.sqrt (1 + ε) * ‖u‖ := by rw [Real.sqrt_mul hε0, Real.sqrt_sq (norm_nonneg _)]

/-- Q5 is a contraction on H -/
theorem s3_Q5_norm_le {J : ℝ} {y : Lp ℝ 2 (mu3 4)} (hJ : 0 < J) (hy : y ∈ Hinv 4) : ‖Q5 4 J y‖ ≤ ‖y‖ := by
  have hN : (2 : ℕ) ≤ 4 := by norm_num
  have hdec := decomp_H J y hy
  have horth : ⟪∑ j ∈ Finset.range 4, ⟪dPhi (S0op 4 J) j, y⟫_ℝ • dPhi (S0op 4 J) j, Q5 4 J y⟫_ℝ = 0 := by
    rw [sum_inner]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [real_inner_smul_left, inner_dPhi_Q5 hN hJ j (Finset.mem_range.mp hj), mul_zero]
  have h := norm_add_sq_real (∑ j ∈ Finset.range 4, ⟪dPhi (S0op 4 J) j, y⟫_ℝ • dPhi (S0op 4 J) j) (Q5 4 J y)
  rw [horth, mul_zero, add_zero, ← hdec] at h
  have h2 : ‖Q5 4 J y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    rw [h]; nlinarith [sq_nonneg ‖∑ j ∈ Finset.range 4, ⟪dPhi (S0op 4 J) j, y⟫_ℝ • dPhi (S0op 4 J) j‖]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

/-- Q5 kills φ_1, ..., φ_4 -/
theorem s3_Q5_dPhi {J : ℝ} (hJ : 0 < J) {j : ℕ} (hj : j < 4) : Q5 4 J (dPhi (S0op 4 J) j) = 0 := by
  have hN : (2 : ℕ) ≤ 4 := by norm_num
  have hg := S0op_good hN hJ
  have hdec := decomp_H J (dPhi (S0op 4 J) j) (dPhi_mem hN hJ j)
  rcases dPhi_unit_or_zero _ hg j with h0 | h1
  · rw [h0, map_zero]
  · have hs : ∑ k ∈ Finset.range 4, ⟪dPhi (S0op 4 J) k, dPhi (S0op 4 J) j⟫_ℝ • dPhi (S0op 4 J) k =
        dPhi (S0op 4 J) j := by
      rw [Finset.sum_eq_single j]
      · rw [real_inner_self_eq_norm_sq, h1, one_pow, one_smul]
      · intro k _ hkj; rw [dPhi_orth hN hJ k j hkj, zero_smul]
      · intro h; exact absurd (Finset.mem_range.mpr hj) h
    rw [hs] at hdec
    have h2 : Q5 4 J (dPhi (S0op 4 J) j) =
        dPhi (S0op 4 J) j + Q5 4 J (dPhi (S0op 4 J) j) - dPhi (S0op 4 J) j := by abel
    rw [← hdec, sub_self] at h2
    exact h2

/-! ### the projection vector -/

def utFn (iv : IvData) (φ1 φE : ℝ → ℕ → ℝ) : ℝ → ℕ → ℝ := fun t i =>
  Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t)) * (1 / ∑ j ∈ Finset.range (nSt iv), vFrN iv 0 t j * φ1 t j) *
    (φE t i - (∑ j ∈ Finset.range (nSt iv), vFrN iv 0 t j * φE t j) *
      (1 / ∑ j ∈ Finset.range (nSt iv), vFrN iv 0 t j * φ1 t j) * φ1 t i)

def clFn (iv : IvData) (φ1 φE : ℝ → ℕ → ℝ) (l : ℕ) : ℝ → ℝ := fun t =>
  (∑ i ∈ Finset.range (nSt iv), vFrN iv l t i * utFn iv φ1 φE t i) *
    (1 / Real.sqrt (dotR (vFr iv l t) (vFr iv l t)))

theorem cdProj_eq (iv : IvData) (L1 LE : VT) : cdProj iv L1 LE =
    ((((cdUt iv L1 LE).sub (vsmul (ctxOf iv) (TM.mul (ctxOf iv) (cdClv iv L1 LE)[0]! (nrm2Of iv 0)) (VFOf iv)[0]!)).sub
      (vsmul (ctxOf iv) (TM.mul (ctxOf iv) (cdClv iv L1 LE)[1]! (nrm2Of iv 1)) (VFOf iv)[1]!)).sub
      (vsmul (ctxOf iv) (TM.mul (ctxOf iv) (cdClv iv L1 LE)[2]! (nrm2Of iv 2)) (VFOf iv)[2]!)).sub
      (vsmul (ctxOf iv) (TM.mul (ctxOf iv) (cdClv iv L1 LE)[3]! (nrm2Of iv 3)) (VFOf iv)[3]!) := by
  unfold cdProj
  rw [arr_range_foldl]
  rfl

theorem proj_encl {iv : IvData} (hH : HypSJ iv) (hF : frameOk iv = true) {L1 LE : VT}
    {φ1 φE : ℝ → ℕ → ℝ} (hL1 : VTEncl ((s0Of iv).hq) L1 (nSt iv) φ1)
    (hLE : VTEncl ((s0Of iv).hq) LE (nSt iv) φE) (hNZ : TM.rangeNZ (ctxOf iv) (cdU iv L1) = true) :
    VTEncl ((s0Of iv).hq) (cdProj iv L1 LE) (nSt iv) (fun t i =>
      utFn iv φ1 φE t i - clFn iv φ1 φE 0 t * (1 / Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t))) * vFrN iv 0 t i -
        clFn iv φ1 φE 1 t * (1 / Real.sqrt (dotR (vFr iv 1 t) (vFr iv 1 t))) * vFrN iv 1 t i -
        clFn iv φ1 φE 2 t * (1 / Real.sqrt (dotR (vFr iv 2 t) (vFr iv 2 t))) * vFrN iv 2 t i -
        clFn iv φ1 φE 3 t * (1 / Real.sqrt (dotR (vFr iv 3 t) (vFr iv 3 t))) * vFrN iv 3 t i) := by
  rw [cdProj_eq]
  have hut := ut_encl hH hF hL1 hLE hNZ
  have hA : ∀ l < 4, VTEncl ((s0Of iv).hq)
      (vsmul (ctxOf iv) (TM.mul (ctxOf iv) (cdClv iv L1 LE)[l]! (nrm2Of iv l)) (VFOf iv)[l]!) (nSt iv)
      (fun t i => clFn iv φ1 φE l t * (1 / Real.sqrt (dotR (vFr iv l t) (vFr iv l t))) * vFrN iv l t i) :=
    fun l hl => encl_vsmul (TM.encl_mul (cl_encl hH hF hL1 hLE hNZ hl) (nrm2_encl hH hF hl))
      (VF_encl iv hH hl)
  exact VT.encl_sub (VT.encl_sub (VT.encl_sub (VT.encl_sub hut (hA 0 (by norm_num))) (hA 1 (by norm_num)))
    (hA 2 (by norm_num))) (hA 3 (by norm_num))

/-- an embedded frame-coordinate vector: embS (c (1/|v_l|) v_l) = c v̂_l -/
theorem s3_embS_vhat (iv : IvData) (l : ℕ) (t c : ℝ) :
    embS 4 (stE iv) (vecAt (nSt iv) (fun _t' i => c * (1 / Real.sqrt (dotR (vFr iv l t) (vFr iv l t))) *
      vFrN iv l t i) t) = c • vhatL iv l t := by
  unfold vhatL
  rw [← embS_smul]
  congr 1
  ext i
  simp only [PiLp.smul_apply, smul_eq_mul]
  show c * (1 / Real.sqrt (dotR (vFr iv l t) (vFr iv l t))) * vFrN iv l t i.val =
    c * (vFr iv l t i / normR (vFr iv l t))
  rw [show normR (vFr iv l t) = Real.sqrt (dotR (vFr iv l t) (vFr iv l t)) from rfl,
    show vFr iv l t i = vFrN iv l t i.val from rfl]
  ring

/-- the norm of an embedded enclosed vector -/
theorem s3_embS_norm_le (iv : IvData) {g : ℝ → ℕ → ℝ} {L : VT} (hg : VTEncl ((s0Of iv).hq) L (nSt iv) g)
    {t : ℝ} (ht : InI iv t) : ‖embS 4 (stE iv) (vecAt (nSt iv) g t)‖ ≤ (vnorm (ctxOf iv) L : ℝ) / 2 ^ Q := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hst : IsEnum iv.L (stE iv) := s3_hst iv
  rw [le_div_iff₀ hQ0, norm_embS hst]
  show ‖(WithLp.toLp 2 (fun i : Fin (nSt iv) => g t i.val) : EuclideanSpace ℝ (Fin (nSt iv)))‖ * 2 ^ Q ≤ _
  rw [norm_toLp_eq]; exact vnorm_ge hg ht

/-! ### thq -/

/-- the core's thq bounds √S/√(1 - ef) (variables) -/
theorem s3_thq_gen (S e : ℤ) (hS : 0 ≤ S) (he : 2 * e < SQ) :
    Real.sqrt ((S : ℝ) / 2 ^ Q) / Real.sqrt (1 - (e : ℝ) / 2 ^ Q) ≤
      ((SI.sqrt (SI.pt S) / SI.sqrt (SI.one - SI.pt e)).hi : ℝ) / 2 ^ Q := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hSQ := s3_SQ_pos
  have hSQr : ((SQ : ℤ) : ℝ) = 2 ^ Q := SQ_cast
  have he' : (e : ℝ) / 2 ^ Q < 1 / 2 := by
    rw [div_lt_iff₀ hQ0]
    have h2 : ((2 * e : ℤ) : ℝ) < ((SQ : ℤ) : ℝ) := by exact_mod_cast he
    push_cast at h2; rw [hSQr] at h2; linarith
  have hm1 := SI.mem_sqrt (SI.mem_pt S) (div_nonneg (by exact_mod_cast hS) hQ0.le)
  have hm2 := SI.mem_sqrt (SI.mem_sub mem_one' (SI.mem_pt e)) (show (0 : ℝ) ≤ 1 - (e : ℝ) / 2 ^ Q by linarith)
  have hlo : (0 : ℤ) < (SI.sqrt (SI.sub SI.one (SI.pt e))).lo := by
    have h1 : (0 : ℤ) < (SI.sub SI.one (SI.pt e)).lo := by
      show (0 : ℤ) < 1 * SQ - e
      omega
    have hmx : max (SI.sub SI.one (SI.pt e)).lo 0 = (SI.sub SI.one (SI.pt e)).lo := max_eq_left h1.le
    have h2 : 0 < (max (SI.sub SI.one (SI.pt e)).lo 0).toNat := by rw [hmx]; omega
    have h3 : 0 < SQ.toNat := by omega
    have h4 : 0 < isqrtN ((max (SI.sub SI.one (SI.pt e)).lo 0).toNat * SQ.toNat) := by
      unfold isqrtN; exact Nat.sqrt_pos.mpr (Nat.mul_pos h2 h3)
    show (0 : ℤ) < ((isqrtN ((max (SI.sub SI.one (SI.pt e)).lo 0).toNat * SQ.toNat) : ℕ) : ℤ)
    exact_mod_cast h4
  have hm := SI.mem_div hm1 hm2 (Or.inl hlo)
  have h := le_hi_of_mem hm
  simp only [s3_si_div, s3_si_sub]
  exact h

theorem s3_foldl4 (g : ℕ → ℤ) : (List.range' 0 4).foldl (fun a k => a + g k) 0 = 0 + g 0 + g 1 + g 2 + g 3 := rfl

theorem s3_one_add_mul_one_sub (x : ℝ) : (1 + x) * (1 - x) ≤ 1 := by nlinarith [sq_nonneg x]

theorem s3_angle_ef {iv : IvData} (hA : angleOk iv = true) : 2 * efOf iv < SQ := by
  unfold angleOk angleOkR at hA
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hA
  exact hA.2

/-- (N / D).hi as an abbreviation: unfolding it next to R6.thq gives the field's own term, compared syntactically -/
abbrev s3_divHi (N D : SI) : Int := (N / D).hi

theorem s3_divHi_eq (a b : SI) : s3_divHi a b = (a / b).hi := rfl

set_option maxRecDepth 4000 in
theorem s3_thq_v (r : R0) (f : R1) (g : R3) (s : R5) :
    (anglesS r f g s).thq = s3_divHi (s3_sub% (anglesS r f g s) 9 2) (s3_sub% (anglesS r f g s) 9 1) := by
  rw [anglesS.eq_1]

set_option maxRecDepth 4000 in
theorem s3_thqN_v (r : R0) (f : R1) (g : R3) (s : R5) : s3_sub% (anglesS r f g s) 9 2 =
    SI.sqrt (SI.pt ((anglesS r f g s).theta.foldl (fun (x y : Int) => x + umul y y) (0 : Int))) := by
  rw [anglesS.eq_1]

set_option maxRecDepth 4000 in
theorem s3_thqD_v (r : R0) (f : R1) (g : R3) (s : R5) : s3_sub% (anglesS r f g s) 9 1 = (anglesS r f g s).s1ef := by
  rw [anglesS.eq_1]

theorem s3_s1ef_v (r : R0) (f : R1) (g : R3) (s : R5) :
    (anglesS r f g s).s1ef = SI.sqrt (SI.one - SI.pt (anglesS r f g s).ef) := by
  rw [anglesS.eq_1]

/-- the stage-6 thq at symbolic arguments: √(Σ θ_k²)/√(1 - ef), upper end (the chain above; kernel-checked syntactically) -/
theorem s3_thq_rec {r : R0} {f : R1} {g : R3} {s5 : R5} {a : R6} (ha : a = anglesS r f g s5) :
    a.thq = (SI.sqrt (SI.pt (a.theta.foldl (fun (x y : Int) => x + umul y y) (0 : Int))) / SI.sqrt (SI.one - SI.pt a.ef)).hi := by
  subst ha
  rw [s3_thq_v, s3_thqN_v, s3_thqD_v, s3_s1ef_v, s3_divHi_eq]

theorem s3_theta_size {r : R0} {f : R1} {g : R3} {s5 : R5} {a : R6} (ha : a = anglesS r f g s5) : a.theta.size = 4 := by
  subst ha; unfold anglesS; simp

theorem s3_foldl_sq4 (xs : Array Int) (h : xs.size = 4) :
    xs.foldl (fun (x y : Int) => x + umul y y) (0 : Int) =
      (0 : Int) + umul xs[0]! xs[0]! + umul xs[1]! xs[1]! + umul xs[2]! xs[2]! + umul xs[3]! xs[3]! := by
  rcases xs with ⟨l⟩
  simp only [List.size_toArray] at h
  match l, h with
  | [a, b, c, d], _ => rfl

/-- thq ≥ √(Σ_k θ_k²)/√(1 - ef) -/
theorem s3_thq_ge {iv : IvData} (hA : angleOk iv = true) (hθ : ∀ k < 4, 0 ≤ (thetaOf iv k : ℝ)) :
    Real.sqrt (((thetaOf iv 0 : ℝ) / 2 ^ Q) ^ 2 + ((thetaOf iv 1 : ℝ) / 2 ^ Q) ^ 2 + ((thetaOf iv 2 : ℝ) / 2 ^ Q) ^ 2 +
      ((thetaOf iv 3 : ℝ) / 2 ^ Q) ^ 2) / Real.sqrt (1 - (efOf iv : ℝ) / 2 ^ Q) ≤ ((s6Of iv).thq : ℝ) / 2 ^ Q := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have ha : s6Of iv = anglesS (s0Of iv) (s1Of iv) (s3Of iv) (s5Of iv) := rfl
  have e1 : (s6Of iv).thq = (SI.sqrt (SI.pt ((0 : Int) + umul (thetaOf iv 0) (thetaOf iv 0) + umul (thetaOf iv 1) (thetaOf iv 1) +
      umul (thetaOf iv 2) (thetaOf iv 2) + umul (thetaOf iv 3) (thetaOf iv 3))) / SI.sqrt (SI.one - SI.pt (efOf iv))).hi := by
    rw [s3_thq_rec ha, s3_foldl_sq4 _ (s3_theta_size ha), show (s6Of iv).theta[0]! = thetaOf iv 0 from rfl,
      show (s6Of iv).theta[1]! = thetaOf iv 1 from rfl, show (s6Of iv).theta[2]! = thetaOf iv 2 from rfl,
      show (s6Of iv).theta[3]! = thetaOf iv 3 from rfl, show (s6Of iv).ef = efOf iv from rfl]
  have hu : ∀ k < 4, ((thetaOf iv k : ℝ) / 2 ^ Q) ^ 2 ≤ (umul (thetaOf iv k) (thetaOf iv k) : ℝ) / 2 ^ Q := fun k hk => by
    have h1 := s3_umul_ge (thetaOf iv k) (thetaOf iv k)
    rw [le_div_iff₀ hQ0]
    calc ((thetaOf iv k : ℝ) / 2 ^ Q) ^ 2 * 2 ^ Q = (thetaOf iv k : ℝ) * (thetaOf iv k : ℝ) / 2 ^ Q := by
          rw [div_pow, sq, sq, div_mul_eq_mul_div, mul_div_mul_right _ _ hQ0.ne']
      _ ≤ _ := h1
  have hu0 : ∀ k < 4, 0 ≤ umul (thetaOf iv k) (thetaOf iv k) := fun k hk => by
    have h1 := hθ k hk
    exact s3_umul_nonneg (by exact_mod_cast h1) (by exact_mod_cast h1)
  have hS0 : (0 : ℤ) ≤ 0 + umul (thetaOf iv 0) (thetaOf iv 0) + umul (thetaOf iv 1) (thetaOf iv 1) +
      umul (thetaOf iv 2) (thetaOf iv 2) + umul (thetaOf iv 3) (thetaOf iv 3) := by
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg le_rfl (hu0 0 (by norm_num))) (hu0 1 (by norm_num)))
      (hu0 2 (by norm_num))) (hu0 3 (by norm_num))
  have hg := s3_thq_gen _ (efOf iv) hS0 (s3_angle_ef hA)
  rw [← e1] at hg
  refine le_trans ?_ hg
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply Real.sqrt_le_sqrt
  simp only [Int.cast_add, zero_add, add_div]
  linarith [hu 0 (by norm_num), hu 1 (by norm_num), hu 2 (by norm_num), hu 3 (by norm_num)]

/-! ### the Q5 bound -/

/-- **the Q5 bound of a class** (stage 9): ‖Q5 uT(ψ, x1, xE)‖ ≤ q5 for ψ within √2 θ0 of v̂0, from the frame's Gram deviation and
the sine forms of the single-mode angles (S6) -/
theorem class_q5 {iv : IvData} (hH : HypSJ iv) (hF : frameOk iv = true) (hA : angleOk iv = true)
    {s : ItSt} {typ pos : ℕ} {L1 LE : VT} {d : CData} (hd : classDataOf iv s (typ, pos, L1, LE) = some d)
    {φ1 φE : ℝ → ℕ → ℝ} (hL1 : VTEncl ((s0Of iv).hq) L1 (nSt iv) φ1)
    (hLE : VTEncl ((s0Of iv).hq) LE (nSt iv) φE) {t : ℝ} (ht : InI iv t) (ψ : Lp ℝ 2 (mu3 4))
    (hψ : ‖vhatL iv 0 t - ψ‖ ≤ Real.sqrt 2 * ((thetaOf iv 0 : ℝ) / 2 ^ Q))
    (hef : Real.sqrt (∑ k : Fin 4, ∑ l : Fin 4, (dotR (vhat iv k t) (vhat iv l t) - if k = l then 1 else 0) ^ 2) ≤
      (efOf iv : ℝ) / 2 ^ Q)
    (hsin : ∀ l < 4, ‖vhatL iv l t - ⟪phi 4 (J0S iv + t) (l + 1), vhatL iv l t⟫_ℝ • phi 4 (J0S iv + t) (l + 1)‖ ≤
      (thetaOf iv l : ℝ) / 2 ^ Q) :
    ‖Q5 4 (J0S iv + t) (uT ψ (embS 4 (stE iv) (vecAt (nSt iv) φ1 t)) (embS 4 (stE iv) (vecAt (nSt iv) φE t)))‖ ≤
      (d.q5 : ℝ) / 2 ^ Q := by
  obtain ⟨hNZ, hlt, hdU0, -, -, -, -, -⟩ := classData_neps hd
  obtain ⟨-, -, -, hfq5, hfnutf, hfdu⟩ := classData_fields hd
  obtain ⟨hua, hub, -, -, -⟩ := class_ut hH hF hd hL1 hLE ht ψ hψ
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hJ := S0b.InI_pos iv hH ht
  have hN : (2 : ℕ) ≤ 4 := by norm_num
  have hNpos := frDen_pos hH hF (k := 0) (by norm_num) ht
  have hu0 : (0 : ℤ) < cdUun iv L1 := lt_of_le_of_lt hdU0 hlt
  -- U ≠ 0 at t
  have hmU : TMMemAt (TM.mul (ctxOf iv) (cdU iv L1) (nrm2Of iv 0)) t
      ⟪vhatL iv 0 t, embS 4 (stE iv) (vecAt (nSt iv) φ1 t)⟫_ℝ := vhat0_inner_memAt hH hF hL1 ht
  have huU := s3_lower_le_at hmU ht
  have eU1 : cdUun iv L1 = TM.lower (ctxOf iv) (TM.mul (ctxOf iv) (cdU iv L1) (nrm2Of iv 0)) := rfl
  rw [← eU1] at huU
  have hvx1 : 0 < ⟪vhatL iv 0 t, embS 4 (stE iv) (vecAt (nSt iv) φ1 t)⟫_ℝ :=
    lt_of_lt_of_le (div_pos (by exact_mod_cast hu0) hQ0) huU
  have hUt : (∑ j ∈ Finset.range (nSt iv), vFrN iv 0 t j * φ1 t j) ≠ 0 := by
    intro h
    have e := s3_inner_vhat_vec iv 0 t φ1
    rw [h, zero_div] at e
    linarith
  -- the projection vector
  have hvec := ut_vec iv t hUt hNpos (φE := φE)
  have hutv : embS 4 (stE iv) (vecAt (nSt iv) (utFn iv φ1 φE) t) = uT (vhatL iv 0 t)
      (embS 4 (stE iv) (vecAt (nSt iv) φ1 t)) (embS 4 (stE iv) (vecAt (nSt iv) φE t)) := hvec
  have hcoef : ∀ l < 4, clFn iv φ1 φE l t = ⟪vhatL iv l t, uT (vhatL iv 0 t) (embS 4 (stE iv) (vecAt (nSt iv) φ1 t))
      (embS 4 (stE iv) (vecAt (nSt iv) φE t))⟫_ℝ := fun l hl => by
    rw [← hutv, s3_inner_vhat_vec, div_eq_mul_one_div]
    rfl
  have hpe := proj_encl hH hF hL1 hLE hNZ
  have hpn := s3_embS_norm_le iv hpe ht
  have hpvec : embS 4 (stE iv) (vecAt (nSt iv) (fun t i =>
      utFn iv φ1 φE t i - clFn iv φ1 φE 0 t * (1 / Real.sqrt (dotR (vFr iv 0 t) (vFr iv 0 t))) * vFrN iv 0 t i -
        clFn iv φ1 φE 1 t * (1 / Real.sqrt (dotR (vFr iv 1 t) (vFr iv 1 t))) * vFrN iv 1 t i -
        clFn iv φ1 φE 2 t * (1 / Real.sqrt (dotR (vFr iv 2 t) (vFr iv 2 t))) * vFrN iv 2 t i -
        clFn iv φ1 φE 3 t * (1 / Real.sqrt (dotR (vFr iv 3 t) (vFr iv 3 t))) * vFrN iv 3 t i) t) =
      embS 4 (stE iv) (vecAt (nSt iv) (utFn iv φ1 φE) t) - clFn iv φ1 φE 0 t • vhatL iv 0 t -
        clFn iv φ1 φE 1 t • vhatL iv 1 t - clFn iv φ1 φE 2 t • vhatL iv 2 t - clFn iv φ1 φE 3 t • vhatL iv 3 t := by
    rw [← s3_embS_vhat iv 0 t, ← s3_embS_vhat iv 1 t, ← s3_embS_vhat iv 2 t, ← s3_embS_vhat iv 3 t,
      ← embS_sub, ← embS_sub, ← embS_sub, ← embS_sub]
    rfl
  rw [hpvec, hutv] at hpn
  -- abbreviations
  set x1 := embS 4 (stE iv) (vecAt (nSt iv) φ1 t) with hx1
  set xE := embS 4 (stE iv) (vecAt (nSt iv) φE t) with hxE
  set u := uT (vhatL iv 0 t) x1 xE with hu
  have hx1H : x1 ∈ Hinv 4 := embS_mem_Hinv _ _
  have hxEH : xE ∈ Hinv 4 := embS_mem_Hinv _ _
  have huT_H : ∀ φ : Lp ℝ 2 (mu3 4), uT φ x1 xE ∈ Hinv 4 := fun φ => by
    rw [s3_uT_eq]; exact (Hinv 4).sub_mem ((Hinv 4).smul_mem _ hxEH) ((Hinv 4).smul_mem _ hx1H)
  have hvH : ∀ l : ℕ, vhatL iv l t ∈ Hinv 4 := fun l => embS_mem_Hinv _ _
  -- Q5 of the frame vectors
  have hQv : ∀ l < 4, ‖Q5 4 (J0S iv + t) (vhatL iv l t)‖ ≤ (thetaOf iv l : ℝ) / 2 ^ Q := fun l hl => by
    have hphi : phi 4 (J0S iv + t) (l + 1) = dPhi (S0op 4 (J0S iv + t)) l := rfl
    have e : Q5 4 (J0S iv + t) (vhatL iv l t) = Q5 4 (J0S iv + t) (vhatL iv l t -
        ⟪phi 4 (J0S iv + t) (l + 1), vhatL iv l t⟫_ℝ • phi 4 (J0S iv + t) (l + 1)) := by
      rw [map_sub, map_smul, hphi, s3_Q5_dPhi hJ hl, smul_zero, sub_zero]
    rw [e]
    refine le_trans (s3_Q5_norm_le hJ ?_) (hsin l hl)
    rw [hphi]
    exact (Hinv 4).sub_mem (hvH l) ((Hinv 4).smul_mem _ (dPhi_mem hN hJ l))
  -- Q5 u
  have hdecomp : u = (u - clFn iv φ1 φE 0 t • vhatL iv 0 t - clFn iv φ1 φE 1 t • vhatL iv 1 t -
      clFn iv φ1 φE 2 t • vhatL iv 2 t - clFn iv φ1 φE 3 t • vhatL iv 3 t) +
      (clFn iv φ1 φE 0 t • vhatL iv 0 t + clFn iv φ1 φE 1 t • vhatL iv 1 t + clFn iv φ1 φE 2 t • vhatL iv 2 t +
        clFn iv φ1 φE 3 t • vhatL iv 3 t) := by abel
  have hpH : u - clFn iv φ1 φE 0 t • vhatL iv 0 t - clFn iv φ1 φE 1 t • vhatL iv 1 t -
      clFn iv φ1 φE 2 t • vhatL iv 2 t - clFn iv φ1 φE 3 t • vhatL iv 3 t ∈ Hinv 4 :=
    (Hinv 4).sub_mem ((Hinv 4).sub_mem ((Hinv 4).sub_mem ((Hinv 4).sub_mem (huT_H _) ((Hinv 4).smul_mem _ (hvH 0)))
      ((Hinv 4).smul_mem _ (hvH 1))) ((Hinv 4).smul_mem _ (hvH 2))) ((Hinv 4).smul_mem _ (hvH 3))
  have hQu : ‖Q5 4 (J0S iv + t) u‖ ≤ (vnorm (ctxOf iv) (cdProj iv L1 LE) : ℝ) / 2 ^ Q +
      (|clFn iv φ1 φE 0 t| * ((thetaOf iv 0 : ℝ) / 2 ^ Q) + |clFn iv φ1 φE 1 t| * ((thetaOf iv 1 : ℝ) / 2 ^ Q) +
        |clFn iv φ1 φE 2 t| * ((thetaOf iv 2 : ℝ) / 2 ^ Q) + |clFn iv φ1 φE 3 t| * ((thetaOf iv 3 : ℝ) / 2 ^ Q)) := by
    conv_lhs => rw [hdecomp]
    rw [map_add, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
    have k0 := le_trans (s3_Q5_norm_le hJ hpH) hpn
    have q : ∀ l < 4, ‖clFn iv φ1 φE l t • Q5 4 (J0S iv + t) (vhatL iv l t)‖ ≤
        |clFn iv φ1 φE l t| * ((thetaOf iv l : ℝ) / 2 ^ Q) := fun l hl => by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hQv l hl) (abs_nonneg _)
    have q0 := q 0 (by norm_num)
    have q1 := q 1 (by norm_num)
    have q2 := q 2 (by norm_num)
    have q3 := q 3 (by norm_num)
    have t1 := norm_add_le (Q5 4 (J0S iv + t) (u - clFn iv φ1 φE 0 t • vhatL iv 0 t - clFn iv φ1 φE 1 t • vhatL iv 1 t -
      clFn iv φ1 φE 2 t • vhatL iv 2 t - clFn iv φ1 φE 3 t • vhatL iv 3 t))
      (clFn iv φ1 φE 0 t • Q5 4 (J0S iv + t) (vhatL iv 0 t) + clFn iv φ1 φE 1 t • Q5 4 (J0S iv + t) (vhatL iv 1 t) +
        clFn iv φ1 φE 2 t • Q5 4 (J0S iv + t) (vhatL iv 2 t) + clFn iv φ1 φE 3 t • Q5 4 (J0S iv + t) (vhatL iv 3 t))
    have t2 := norm_add_le (clFn iv φ1 φE 0 t • Q5 4 (J0S iv + t) (vhatL iv 0 t) +
      clFn iv φ1 φE 1 t • Q5 4 (J0S iv + t) (vhatL iv 1 t) + clFn iv φ1 φE 2 t • Q5 4 (J0S iv + t) (vhatL iv 2 t))
      (clFn iv φ1 φE 3 t • Q5 4 (J0S iv + t) (vhatL iv 3 t))
    have t3 := norm_add_le (clFn iv φ1 φE 0 t • Q5 4 (J0S iv + t) (vhatL iv 0 t) +
      clFn iv φ1 φE 1 t • Q5 4 (J0S iv + t) (vhatL iv 1 t)) (clFn iv φ1 φE 2 t • Q5 4 (J0S iv + t) (vhatL iv 2 t))
    have t4 := norm_add_le (clFn iv φ1 φE 0 t • Q5 4 (J0S iv + t) (vhatL iv 0 t))
      (clFn iv φ1 φE 1 t • Q5 4 (J0S iv + t) (vhatL iv 1 t))
    linarith
  -- Σ |c_l| θ_l ≤ √(Σ c_l²) √(Σ θ_l²)
  have hθ : ∀ k < 4, 0 ≤ (thetaOf iv k : ℝ) := fun k hk => by
    have h1 := le_trans (norm_nonneg _) (hsin k hk)
    have h2 := mul_nonneg h1 hQ0.le
    rwa [div_mul_cancel₀ _ hQ0.ne'] at h2
  have hcs : |clFn iv φ1 φE 0 t| * ((thetaOf iv 0 : ℝ) / 2 ^ Q) + |clFn iv φ1 φE 1 t| * ((thetaOf iv 1 : ℝ) / 2 ^ Q) +
      |clFn iv φ1 φE 2 t| * ((thetaOf iv 2 : ℝ) / 2 ^ Q) + |clFn iv φ1 φE 3 t| * ((thetaOf iv 3 : ℝ) / 2 ^ Q) ≤
      Real.sqrt (clFn iv φ1 φE 0 t ^ 2 + clFn iv φ1 φE 1 t ^ 2 + clFn iv φ1 φE 2 t ^ 2 + clFn iv φ1 φE 3 t ^ 2) *
        Real.sqrt (((thetaOf iv 0 : ℝ) / 2 ^ Q) ^ 2 + ((thetaOf iv 1 : ℝ) / 2 ^ Q) ^ 2 +
          ((thetaOf iv 2 : ℝ) / 2 ^ Q) ^ 2 + ((thetaOf iv 3 : ℝ) / 2 ^ Q) ^ 2) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun l : Fin 4 => |clFn iv φ1 φE l t|)
      (fun l : Fin 4 => (thetaOf iv l : ℝ) / 2 ^ Q)
    simp only [Fin.sum_univ_four, sq_abs] at h1
    have h2 := Real.abs_le_sqrt h1
    rw [Real.sqrt_mul (by positivity)] at h2
    exact le_trans (le_abs_self _) h2
  -- Bessel for the frame
  have hG : ∀ a b : Fin 4, ⟪vhatL iv a t, vhatL iv b t⟫_ℝ = dotR (vhat iv a t) (vhat iv b t) := fun a b => by
    unfold vhatL; rw [s3_inner_embS_iv]; rfl
  have hef' : Real.sqrt (∑ a : Fin 4, ∑ b : Fin 4,
      (⟪vhatL iv a t, vhatL iv b t⟫_ℝ - if a = b then 1 else 0) ^ 2) ≤ (efOf iv : ℝ) / 2 ^ Q := by
    simp only [hG]; exact hef
  have hef0 : 0 ≤ (efOf iv : ℝ) / 2 ^ Q := le_trans (Real.sqrt_nonneg _) hef
  have hbes := s3_bessel_upper (fun a : Fin 4 => vhatL iv a t) _ hef' (by linarith) u
  simp only [Fin.sum_univ_four] at hbes
  have hc2 : clFn iv φ1 φE 0 t ^ 2 + clFn iv φ1 φE 1 t ^ 2 + clFn iv φ1 φE 2 t ^ 2 + clFn iv φ1 φE 3 t ^ 2 =
      ⟪vhatL iv ((0 : Fin 4) : ℕ) t, u⟫_ℝ ^ 2 + ⟪vhatL iv ((1 : Fin 4) : ℕ) t, u⟫_ℝ ^ 2 +
        ⟪vhatL iv ((2 : Fin 4) : ℕ) t, u⟫_ℝ ^ 2 + ⟪vhatL iv ((3 : Fin 4) : ℕ) t, u⟫_ℝ ^ 2 := by
    rw [hcoef 0 (by norm_num), hcoef 1 (by norm_num), hcoef 2 (by norm_num), hcoef 3 (by norm_num)]; rfl
  rw [← hc2] at hbes
  -- thq
  have hAo : (efOf iv : ℝ) / 2 ^ Q < 1 / 2 := by
    rw [div_lt_iff₀ hQ0]
    have h2 : ((2 * efOf iv : ℤ) : ℝ) < ((SQ : ℤ) : ℝ) := by exact_mod_cast s3_angle_ef hA
    push_cast at h2; rw [SQ_cast] at h2; linarith
  have hthq := s3_thq_ge hA hθ
  have hs1 : 0 < Real.sqrt (1 - (efOf iv : ℝ) / 2 ^ Q) := Real.sqrt_pos.mpr (by linarith)
  have hsq : Real.sqrt (1 + (efOf iv : ℝ) / 2 ^ Q) ≤ 1 / Real.sqrt (1 - (efOf iv : ℝ) / 2 ^ Q) := by
    rw [le_div_iff₀ hs1, ← Real.sqrt_mul (by linarith)]
    calc Real.sqrt ((1 + (efOf iv : ℝ) / 2 ^ Q) * (1 - (efOf iv : ℝ) / 2 ^ Q)) ≤ Real.sqrt 1 :=
          Real.sqrt_le_sqrt (s3_one_add_mul_one_sub _)
      _ = 1 := Real.sqrt_one
  have hthq0 : 0 ≤ ((s6Of iv).thq : ℝ) / 2 ^ Q := le_trans (div_nonneg (Real.sqrt_nonneg _) hs1.le) hthq
  have hua' : ‖u‖ ≤ (vnorm (ctxOf iv) (cdUt iv L1 LE) : ℝ) / 2 ^ Q := by rw [← hfnutf]; exact hua
  have hthsum : |clFn iv φ1 φE 0 t| * ((thetaOf iv 0 : ℝ) / 2 ^ Q) + |clFn iv φ1 φE 1 t| * ((thetaOf iv 1 : ℝ) / 2 ^ Q) +
      |clFn iv φ1 φE 2 t| * ((thetaOf iv 2 : ℝ) / 2 ^ Q) + |clFn iv φ1 φE 3 t| * ((thetaOf iv 3 : ℝ) / 2 ^ Q) ≤
      (umul ((s6Of iv).thq) (vnorm (ctxOf iv) (cdUt iv L1 LE)) : ℝ) / 2 ^ Q := by
    set Sθ := Real.sqrt (((thetaOf iv 0 : ℝ) / 2 ^ Q) ^ 2 + ((thetaOf iv 1 : ℝ) / 2 ^ Q) ^ 2 +
      ((thetaOf iv 2 : ℝ) / 2 ^ Q) ^ 2 + ((thetaOf iv 3 : ℝ) / 2 ^ Q) ^ 2) with hSθ
    have hSθ0 : 0 ≤ Sθ := Real.sqrt_nonneg _
    have h1 := s3_umul_ge ((s6Of iv).thq) (vnorm (ctxOf iv) (cdUt iv L1 LE))
    calc _ ≤ _ * Sθ := hcs
      _ ≤ (Real.sqrt (1 + (efOf iv : ℝ) / 2 ^ Q) * ‖u‖) * Sθ := mul_le_mul_of_nonneg_right hbes hSθ0
      _ ≤ (1 / Real.sqrt (1 - (efOf iv : ℝ) / 2 ^ Q) * ‖u‖) * Sθ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq (norm_nonneg _)) hSθ0
      _ = ‖u‖ * (Sθ / Real.sqrt (1 - (efOf iv : ℝ) / 2 ^ Q)) := by ring
      _ ≤ (vnorm (ctxOf iv) (cdUt iv L1 LE) : ℝ) / 2 ^ Q * (((s6Of iv).thq : ℝ) / 2 ^ Q) :=
          mul_le_mul hua' hthq (div_nonneg hSθ0 hs1.le) (le_trans (norm_nonneg _) hua')
      _ = ((s6Of iv).thq : ℝ) * (vnorm (ctxOf iv) (cdUt iv L1 LE) : ℝ) / 2 ^ Q / 2 ^ Q := by ring
      _ ≤ _ := div_le_div_of_nonneg_right h1 hQ0.le
  -- the change to ψ
  have hQd : ‖Q5 4 (J0S iv + t) (uT ψ x1 xE) - Q5 4 (J0S iv + t) u‖ ≤ (cdDu iv L1 LE : ℝ) / 2 ^ Q := by
    rw [← map_sub]
    refine le_trans (s3_Q5_norm_le hJ ((Hinv 4).sub_mem (huT_H _) (huT_H _))) ?_
    rw [← hfdu]; exact hub
  have htri := norm_sub_norm_le (Q5 4 (J0S iv + t) (uT ψ x1 xE)) (Q5 4 (J0S iv + t) u)
  rw [hfq5]
  push_cast
  rw [add_div, add_div]
  linarith

end G2Num.CertSJ4.S10
