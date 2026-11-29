/- N = 3 port of G2S4a.CertS6c generated (do not edit by hand; hand changes are listed in
   the hand-patch record) -/
/-
G2S4a.CertS6c (kernel-only; S6 of the cert chain for core 5c, model 4, part 3): the frame Gram deviation. At a t of a
certified interval, √(Σ_{k,l<4} (⟨v̂_k, v̂_l⟩ - δ_kl)²) ≤ ef/2^Q. Entry (k, l) is held by the Taylor model g_kl of ef2Of (vdot
of the frames times the two invsqrt norms, minus 1 on the diagonal: encl_vdot and encl_invsqrt with frameOk's
margin, frame_encl), so |g_kl(t)| 2^Q ≤ mg_kl and g_kl(t)² ≤ umul(mg_kl, mg_kl)/2^Q; ef2 is the sum of the sixteen
terms and ef = ⌈√ef2⌉ (interval square root).
-/
import G2S4a.CertS6bN3
import G2Num.S3S1Frame

set_option autoImplicit false

noncomputable section

namespace G2S4a.Cert

open G2Kernel G2Num.PilotF5c G2Num.Cert5c G2Num.L5
open scoped InnerProductSpace

/-- the Taylor model of entry (k, l) of the frame Gram matrix, before the diagonal shift -/
def g0OfN3 (iv : IvData) (k l : ℕ) : TM :=
  TM.mul (ctxOf iv) (TM.mul (ctxOf iv) (vdot (ctxOf iv) (VFOf iv)[k]! (VFOf iv)[l]!) (nrm2Of iv k)) (nrm2Of iv l)
/-- the Taylor model of entry (k, l) of the Gram deviation -/
def gOfN3 (iv : IvData) (k l : ℕ) : TM := if k == l then g0OfN3 iv k l - TM.ofSI 1 else g0OfN3 iv k l
/-- the magnitude bound of entry (k, l) -/
def mgOfN3 (iv : IvData) (k l : ℕ) : ℤ :=
  ((max (TM.lower (ctxOf iv) (gOfN3 iv k l)).natAbs (TM.upper (ctxOf iv) (gOfN3 iv k l)).natAbs : ℕ) : ℤ)

theorem ef2Of_defN3 : ef2Of = fun iv => (List.range' 0 4).foldl (fun a k => (List.range' 0 4).foldl (fun a l =>
    a + umul (mgOfN3 iv k l) (mgOfN3 iv k l)) a) 0 := rfl

theorem efOf_defN3 : efOf = fun iv => (SI.sqrt (SI.pt (ef2Of iv))).hi := rfl

theorem ef2Of_sumN3 (iv : IvData) :
    (ef2Of iv : ℝ) = ∑ k ∈ Finset.range 4, ∑ l ∈ Finset.range 4, (umul (mgOfN3 iv k l) (mgOfN3 iv k l) : ℝ) := by
  have e : ef2Of iv = (List.range' 0 4).foldl (fun a k => (List.range' 0 4).foldl (fun a l =>
      a + umul (mgOfN3 iv k l) (mgOfN3 iv k l)) a) 0 := congrFun ef2Of_defN3 iv
  have hr : List.range' 0 4 = [0, 1, 2, 3] := rfl
  rw [e, hr]
  simp only [List.foldl_cons, List.foldl_nil, Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast
  ring

theorem dotR_vhatN3 (iv : IvData) (k l : ℕ) (t : ℝ) :
    dotR (vhat iv k t) (vhat iv l t) =
      dotR (vFr iv k t) (vFr iv l t) * (1 / Real.sqrt (dotR (vFr iv k t) (vFr iv k t))) *
        (1 / Real.sqrt (dotR (vFr iv l t) (vFr iv l t))) := by
  unfold dotR vhat normR dotR
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem natAbs_cast_realN3 (a : ℤ) : ((a.natAbs : ℕ) : ℝ) = |(a : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

/-- entry (k, l) of the Gram deviation against its magnitude bound -/
theorem gram_termN3 (h1 : stmt_S1_frame2_3) {iv : IvData} (hC2 : HypC2_3 iv) (hfr : frameOk iv = true) {t : ℝ}
    (ht : InI iv t) {k l : ℕ} (hk : k < 4) (hl : l < 4) :
    (dotR (vhat iv k t) (vhat iv l t) - if k = l then 1 else 0) ^ 2 ≤ (umul (mgOfN3 iv k l) (mgOfN3 iv k l) : ℝ) / 2 ^ Q := by
  have hC := hC2.1
  have hQp : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have hh : 0 ≤ G2Num.L5.hQ iv := by unfold G2Num.L5.hQ; positivity
  have hv := encl_vdot (G2S4a.Cert.frame_enclN3 iv hC k hk) (G2S4a.Cert.frame_enclN3 iv hC l hl)
  have hnk := TM.encl_invsqrt hh (h1 iv hC2 hfr k hk).1 (G2Num.S3L.frameOk_margin iv hfr k hk)
  have hnl := TM.encl_invsqrt hh (h1 iv hC2 hfr l hl).1 (G2Num.S3L.frameOk_margin iv hfr l hl)
  have hg0 : (g0OfN3 iv k l).Encl (G2Num.L5.hQ iv) (fun t =>
      (∑ i ∈ Finset.range (nSt iv), G2Num.S3L.vFn iv k t i * G2Num.S3L.vFn iv l t i) *
        (1 / Real.sqrt (dotR (vFr iv k t) (vFr iv k t))) * (1 / Real.sqrt (dotR (vFr iv l t) (vFr iv l t)))) :=
    TM.encl_mul (TM.encl_mul hv hnk) hnl
  have hsum : ∀ τ, (∑ i ∈ Finset.range (nSt iv), G2Num.S3L.vFn iv k τ i * G2Num.S3L.vFn iv l τ i) =
      dotR (vFr iv k τ) (vFr iv l τ) := fun τ => by
    unfold dotR
    rw [← Fin.sum_univ_eq_sum_range (fun i => G2Num.S3L.vFn iv k τ i * G2Num.S3L.vFn iv l τ i)]
    rfl
  -- the enclosed value at t
  have hg : ∃ φ : ℝ → ℝ, (gOfN3 iv k l).Encl (G2Num.L5.hQ iv) φ ∧
      φ t = dotR (vhat iv k t) (vhat iv l t) - if k = l then 1 else 0 := by
    by_cases hkl : k = l
    · refine ⟨fun τ => (∑ i ∈ Finset.range (nSt iv), G2Num.S3L.vFn iv k τ i * G2Num.S3L.vFn iv l τ i) *
          (1 / Real.sqrt (dotR (vFr iv k τ) (vFr iv k τ))) * (1 / Real.sqrt (dotR (vFr iv l τ) (vFr iv l τ))) - 1,
        ?_, ?_⟩
      · have e : gOfN3 iv k l = TM.sub (g0OfN3 iv k l) (TM.ofSI 1) := by
          unfold gOfN3
          rw [if_pos (by simp [hkl])]
          rfl
        rw [e]
        exact TM.encl_sub hg0 (TM.encl_ofSI _ mem_one')
      · show _ - 1 = _
        rw [if_pos hkl, hsum, dotR_vhatN3]
    · refine ⟨fun τ => (∑ i ∈ Finset.range (nSt iv), G2Num.S3L.vFn iv k τ i * G2Num.S3L.vFn iv l τ i) *
          (1 / Real.sqrt (dotR (vFr iv k τ) (vFr iv k τ))) * (1 / Real.sqrt (dotR (vFr iv l τ) (vFr iv l τ))),
        ?_, ?_⟩
      · have e : gOfN3 iv k l = g0OfN3 iv k l := by
          unfold gOfN3
          rw [if_neg (by simp [hkl])]
        rw [e]
        exact hg0
      · beta_reduce
        rw [if_neg hkl, sub_zero, hsum, dotR_vhatN3]
  obtain ⟨φ, hφ, hφt⟩ := hg
  have hlo : (TM.lower (ctxOf iv) (gOfN3 iv k l) : ℝ) ≤ φ t * 2 ^ Q := TM.lower_le hφ ht
  have hup : φ t * 2 ^ Q ≤ (TM.upper (ctxOf iv) (gOfN3 iv k l) : ℝ) := TM.le_upper hφ ht
  rw [← hφt]
  have hmg : |φ t| * 2 ^ Q ≤ (mgOfN3 iv k l : ℝ) := by
    unfold mgOfN3
    rw [Int.cast_natCast, Nat.cast_max, natAbs_cast_realN3, natAbs_cast_realN3]
    rw [← abs_of_pos hQp, ← abs_mul]
    rcases abs_cases (φ t * 2 ^ Q) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
      exact le_trans (le_abs_self _) (le_trans (abs_le_abs hup (by linarith)) (le_max_right _ _))
    · rw [h]
      have : -(φ t * 2 ^ Q) ≤ |(TM.lower (ctxOf iv) (gOfN3 iv k l) : ℝ)| := by
        rw [abs_of_neg (lt_of_le_of_lt hlo (by linarith))]
        linarith
      exact le_trans this (le_max_left _ _)
  have hmg0 : (0 : ℝ) ≤ (mgOfN3 iv k l : ℝ) := le_trans (mul_nonneg (abs_nonneg _) hQp.le) hmg
  have hcd : ((mgOfN3 iv k l * mgOfN3 iv k l : ℤ) : ℝ) / 2 ^ Q ≤ (umul (mgOfN3 iv k l) (mgOfN3 iv k l) : ℝ) := le_cdQ _
  rw [Int.cast_mul] at hcd
  have hsq : φ t ^ 2 * (2 ^ Q * 2 ^ Q) ≤ (mgOfN3 iv k l : ℝ) * (mgOfN3 iv k l : ℝ) := by
    have := mul_le_mul hmg hmg (mul_nonneg (abs_nonneg _) hQp.le) hmg0
    nlinarith [sq_abs (φ t)]
  rw [le_div_iff₀ hQp]
  rw [div_le_iff₀ hQp] at hcd
  nlinarith

/-- ★ the frame Gram deviation -/
theorem gram_ptN3 (h1 : stmt_S1_frame2_3) {iv : IvData} (hC2 : HypC2_3 iv) (hfr : frameOk iv = true) {t : ℝ}
    (ht : InI iv t) :
    Real.sqrt (∑ k : Fin 4, ∑ l : Fin 4, (dotR (vhat iv k t) (vhat iv l t) - if k = l then 1 else 0) ^ 2) ≤
      (efOf iv : ℝ) / 2 ^ Q := by
  have hQp : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have hfin : ∑ k : Fin 4, ∑ l : Fin 4, (dotR (vhat iv k t) (vhat iv l t) - if k = l then 1 else 0) ^ 2 =
      ∑ k ∈ Finset.range 4, ∑ l ∈ Finset.range 4,
        (dotR (vhat iv k t) (vhat iv l t) - if k = l then 1 else 0) ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => ∑ l ∈ Finset.range 4,
      (dotR (vhat iv k t) (vhat iv l t) - if k = l then 1 else 0) ^ 2)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun l => (dotR (vhat iv k t) (vhat iv l t) - if (k : ℕ) = l then 1 else 0) ^ 2)]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Fin.ext_iff]
  have hsum : ∑ k : Fin 4, ∑ l : Fin 4, (dotR (vhat iv k t) (vhat iv l t) - if k = l then 1 else 0) ^ 2 ≤
      (ef2Of iv : ℝ) / 2 ^ Q := by
    rw [hfin, ef2Of_sumN3, Finset.sum_div]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun l hl =>
      gram_termN3 h1 hC2 hfr ht (Finset.mem_range.mp hk) (Finset.mem_range.mp hl)
  have hnn : 0 ≤ ∑ k : Fin 4, ∑ l : Fin 4, (dotR (vhat iv k t) (vhat iv l t) - if k = l then 1 else 0) ^ 2 :=
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg _
  have hef2 : 0 ≤ (ef2Of iv : ℝ) / 2 ^ Q := le_trans hnn hsum
  have he : efOf iv = (SI.sqrt (SI.pt (ef2Of iv))).hi := congrFun efOf_defN3 iv
  rw [he]
  exact le_trans (Real.sqrt_le_sqrt hsum) (divQ_le_of_memN3 (SI.mem_sqrt (SI.mem_pt (ef2Of iv)) hef2))

end G2S4a.Cert

#check @G2S4a.Cert.gram_ptN3
