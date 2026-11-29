/- N = 3 port of G2S4a.CertS6l generated (do not edit by hand; hand changes are listed in
   the hand-patch record) -/
/-
G2S4a.CertS6l (kernel-only; S6 of the cert chain, part 12): the leak bounds of the block angle.
- leakWN3: on the frame span W = span{v̂_1, v̂_2, v̂_3}, s‖Q_L S0 x‖ ≤ bB/2^Q ‖x‖ (x = Σ c_a v̂_a, (1 - ef) Σ c_a² ≤ ‖x‖²,
  Cauchy-Schwarz, s‖Q_L S0 v̂_k‖ ≤ bv_k by leak_vhatN3; bB = ⌈√(Σ umul(bv, bv))⌉/s1ef);
- leakV (generic in the two spans): on V with ‖z - P_W z‖ ≤ θ ‖z‖ and both spans inside ran P_L,
  s‖Q S z‖ ≤ (bB/2^Q + cQs/2^Q θ) ‖z‖.
-/
import G2S4a.CertS6kN3

set_option autoImplicit false

noncomputable section

namespace G2S4a.Cert

open G2Kernel G2Num.PilotF5c G2Num.Cert5c G2Num.L5 MeasureTheory
open scoped InnerProductSpace

theorem bBOf_defN3 : bBOf = fun iv =>
    (SI.sqrt (SI.pt ((List.range' 0 3).foldl (fun a i => a + umul (bvOf iv (i + 1)) (bvOf iv (i + 1))) 0)) / s1efOf iv).hi :=
  rfl

theorem bB_geN3 (iv : IvData) (ε : ℝ) (hs1 : (s1efOf iv).Mem (Real.sqrt (1 - ε))) (hlo : 0 < (s1efOf iv).lo) :
    Real.sqrt (((bvOf iv 1 : ℝ) / 2 ^ Q) ^ 2 + ((bvOf iv 2 : ℝ) / 2 ^ Q) ^ 2 + ((bvOf iv 3 : ℝ) / 2 ^ Q) ^ 2) /
      Real.sqrt (1 - ε) ≤ (bBOf iv : ℝ) / 2 ^ Q := by
  have hQp : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have e : bBOf iv = (SI.sqrt (SI.pt ((List.range' 0 3).foldl (fun a i => a + umul (bvOf iv (i + 1))
      (bvOf iv (i + 1))) 0)) / s1efOf iv).hi := congrFun bBOf_defN3 iv
  have hf := foldl3N3 (fun i => umul (bvOf iv (i + 1)) (bvOf iv (i + 1)))
  beta_reduce at hf
  have hu : ∀ x : ℤ, ((x : ℝ) / 2 ^ Q) ^ 2 ≤ (umul x x : ℝ) / 2 ^ Q := by
    intro x
    have h : ((x * x : ℤ) : ℝ) / 2 ^ Q ≤ (cdQ (x * x) : ℝ) := le_cdQ (x * x)
    rw [Int.cast_mul] at h
    have e2 : ((x : ℝ) / 2 ^ Q) ^ 2 = (x : ℝ) * x / 2 ^ Q / 2 ^ Q := by rw [div_pow, sq, sq, div_div]
    rw [e2]
    exact div_le_div_of_nonneg_right h hQp.le
  have hsum : ((bvOf iv 1 : ℝ) / 2 ^ Q) ^ 2 + ((bvOf iv 2 : ℝ) / 2 ^ Q) ^ 2 + ((bvOf iv 3 : ℝ) / 2 ^ Q) ^ 2 ≤
      (((List.range' 0 3).foldl (fun a i => a + umul (bvOf iv (i + 1)) (bvOf iv (i + 1))) 0 : ℤ) : ℝ) / 2 ^ Q := by
    rw [hf, Int.cast_add, Int.cast_add, add_div, add_div]
    exact add_le_add (add_le_add (hu (bvOf iv 1)) (hu (bvOf iv 2))) (hu (bvOf iv 3))
  have h0 : 0 ≤ (((List.range' 0 3).foldl (fun a i => a + umul (bvOf iv (i + 1)) (bvOf iv (i + 1))) 0 : ℤ) : ℝ) / 2 ^ Q :=
    le_trans (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)) hsum
  have h1 := SI.mem_sqrt (SI.mem_pt _) h0
  have h2 := SI.mem_div h1 hs1 (Or.inl hlo)
  rw [e]
  exact le_trans (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hsum) (Real.sqrt_nonneg _)) (divQ_le_of_memN3 h2)

/-- ★ the leak on the frame span -/
theorem leakWN3 (h1 : stmt_S1_frame2_3) (hbV : stmt_betaV3) {iv : IvData} (hC2 : HypC2_3 iv) (hfr : frameOk iv = true)
    (htr : truncOk iv = true) (hgrid : iv.grid.signed = false)
    (hbeta : ∀ k, 1 ≤ k → k < 4 → beta (ctOf iv) (vrange (ctxOf iv) (vlnOf iv k)).absMax < SI.BIG)
    (hs1m : (s1efOf iv).Mem (Real.sqrt (1 - (efOf iv : ℝ) / 2 ^ Q))) (hs1lo : 0 < (s1efOf iv).lo)
    (hεR : (efOf iv : ℝ) / 2 ^ Q < 1) {t : ℝ} (ht : InI iv t) :
    ∀ x ∈ Submodule.span ℝ (Set.range (fun a : Fin 3 => vhatL3 iv (a.val + 1) t)),
      sFN3 iv t * ‖QL 3 iv.L (S0op 3 (G2Num.Link5c.J0F iv + t) x)‖ ≤ (bBOf iv : ℝ) / 2 ^ Q * ‖x‖ := by
  intro x hx
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
  have hQp : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have hcw : (0 : ℝ) ≤ cR iv := div_nonneg (by exact_mod_cast hC2.2.2) hQp.le
  have hs0 : 0 ≤ sFN3 iv t := mul_nonneg (pow_nonneg hcw 5) (Real.exp_pos _).le
  have hlin : QL 3 iv.L (S0op 3 (G2Num.Link5c.J0F iv + t) (∑ a, c a • vhatL3 iv (a.val + 1) t)) =
      ∑ a, c a • QL 3 iv.L (S0op 3 (G2Num.Link5c.J0F iv + t) (vhatL3 iv (a.val + 1) t)) := by
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, map_smul]
  have hlk : ∀ a : Fin 3, sFN3 iv t * ‖QL 3 iv.L (S0op 3 (G2Num.Link5c.J0F iv + t) (vhatL3 iv (a.val + 1) t))‖ ≤
      (bvOf iv (a.val + 1) : ℝ) / 2 ^ Q := fun a =>
    leak_vhatN3 h1 hbV hC2 hfr htr hgrid (by omega) (hbeta (a.val + 1) (by omega) (by omega)) ht
  have hB0 : ∀ a : Fin 3, 0 ≤ (bvOf iv (a.val + 1) : ℝ) / 2 ^ Q := fun a =>
    le_trans (mul_nonneg hs0 (norm_nonneg _)) (hlk a)
  -- s ‖Σ c_a u_a‖ ≤ Σ |c_a| bv_a
  have h1' : sFN3 iv t * ‖QL 3 iv.L (S0op 3 (G2Num.Link5c.J0F iv + t) (∑ a, c a • vhatL3 iv (a.val + 1) t))‖ ≤
      ∑ a, |c a| * ((bvOf iv (a.val + 1) : ℝ) / 2 ^ Q) := by
    rw [hlin]
    refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hs0) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [norm_smul, Real.norm_eq_abs, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hlk a) (abs_nonneg _)
  -- Cauchy-Schwarz
  have h2' := sum_mul_le_sqrt_mul_sqrt' (fun a => |c a|) (fun a => (bvOf iv (a.val + 1) : ℝ) / 2 ^ Q)
  have hsqc : ∑ a, |c a| ^ 2 = ∑ a, c a ^ 2 := Finset.sum_congr rfl fun a _ => sq_abs _
  rw [hsqc] at h2'
  -- (1 - ε) Σ c² ≤ ‖x‖²
  have hgl := frame_gram_lower (fun a : Fin 3 => vhatL3 iv (a.val + 1) t) _ (gram3N3 h1 hC2 hfr ht) c
  have hpos : 0 < 1 - (efOf iv : ℝ) / 2 ^ Q := by linarith
  have hc2 : Real.sqrt (∑ a, c a ^ 2) ≤ ‖∑ a, c a • vhatL3 iv (a.val + 1) t‖ / Real.sqrt (1 - (efOf iv : ℝ) / 2 ^ Q) := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr hpos), ← Real.sqrt_mul (Finset.sum_nonneg fun a _ => sq_nonneg _),
      ← Real.sqrt_sq (norm_nonneg (∑ a, c a • vhatL3 iv (a.val + 1) t)), mul_comm]
    exact Real.sqrt_le_sqrt hgl
  have hsb : Real.sqrt (∑ a : Fin 3, ((bvOf iv (a.val + 1) : ℝ) / 2 ^ Q) ^ 2) =
      Real.sqrt (((bvOf iv 1 : ℝ) / 2 ^ Q) ^ 2 + ((bvOf iv 2 : ℝ) / 2 ^ Q) ^ 2 + ((bvOf iv 3 : ℝ) / 2 ^ Q) ^ 2) := by
    rw [Fin.sum_univ_three]
    rfl
  rw [hsb] at h2'
  have hbB := bB_geN3 iv _ hs1m hs1lo
  have hsqb0 := Real.sqrt_nonneg (((bvOf iv 1 : ℝ) / 2 ^ Q) ^ 2 + ((bvOf iv 2 : ℝ) / 2 ^ Q) ^ 2 + ((bvOf iv 3 : ℝ) / 2 ^ Q) ^ 2)
  calc _ ≤ _ := h1'
    _ ≤ _ := h2'
    _ ≤ ‖∑ a, c a • vhatL3 iv (a.val + 1) t‖ / Real.sqrt (1 - (efOf iv : ℝ) / 2 ^ Q) *
          Real.sqrt (((bvOf iv 1 : ℝ) / 2 ^ Q) ^ 2 + ((bvOf iv 2 : ℝ) / 2 ^ Q) ^ 2 + ((bvOf iv 3 : ℝ) / 2 ^ Q) ^ 2) :=
        mul_le_mul_of_nonneg_right hc2 hsqb0
    _ = Real.sqrt (((bvOf iv 1 : ℝ) / 2 ^ Q) ^ 2 + ((bvOf iv 2 : ℝ) / 2 ^ Q) ^ 2 + ((bvOf iv 3 : ℝ) / 2 ^ Q) ^ 2) /
          Real.sqrt (1 - (efOf iv : ℝ) / 2 ^ Q) * ‖∑ a, c a • vhatL3 iv (a.val + 1) t‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hbB (norm_nonneg _)

/-- ★ the leak on a span close to the frame span (generic in the spans) -/
theorem leakV_genN3 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (V W : Submodule ℝ E)
    [W.HasOrthogonalProjection] (P S Qo : E →L[ℝ] E) (s bW c θ : ℝ) (hs : 0 ≤ s) (hθ0 : 0 ≤ θ)
    (hVW : ∀ z ∈ V, ‖z - W.starProjection z‖ ≤ θ * ‖z‖) (hW : ∀ x ∈ W, s * ‖Qo (S x)‖ ≤ bW * ‖x‖)
    (hc : s * ‖Qo ∘L S ∘L P‖ ≤ c) (hPV : ∀ z ∈ V, P z = z) (hPW : ∀ x ∈ W, P x = x) (hbW : 0 ≤ bW) :
    ∀ z ∈ V, s * ‖Qo (S z)‖ ≤ (bW + c * θ) * ‖z‖ := by
  intro z hz
  have hp : W.starProjection z ∈ W := Submodule.starProjection_apply_mem W z
  have hpn : ‖W.starProjection z‖ ≤ ‖z‖ := Submodule.norm_starProjection_apply_le W z
  have hPd : P (z - W.starProjection z) = z - W.starProjection z := by rw [map_sub, hPV z hz, hPW _ hp]
  have e : Qo (S z) = Qo (S (W.starProjection z)) + (Qo ∘L S ∘L P) (z - W.starProjection z) := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hPd, ← map_add, ← map_add, add_sub_cancel]
  rw [e]
  have h1 := hW _ hp
  have h2 : s * ‖(Qo ∘L S ∘L P) (z - W.starProjection z)‖ ≤ c * (θ * ‖z‖) := by
    have := ContinuousLinearMap.le_opNorm (Qo ∘L S ∘L P) (z - W.starProjection z)
    have hc0 : 0 ≤ c := le_trans (mul_nonneg hs (norm_nonneg _)) hc
    calc s * ‖(Qo ∘L S ∘L P) (z - W.starProjection z)‖ ≤ s * (‖Qo ∘L S ∘L P‖ * ‖z - W.starProjection z‖) :=
          mul_le_mul_of_nonneg_left this hs
      _ = (s * ‖Qo ∘L S ∘L P‖) * ‖z - W.starProjection z‖ := by ring
      _ ≤ c * (θ * ‖z‖) := mul_le_mul hc (hVW z hz) (norm_nonneg _) hc0
  calc s * ‖Qo (S (W.starProjection z)) + (Qo ∘L S ∘L P) (z - W.starProjection z)‖
      ≤ s * ‖Qo (S (W.starProjection z))‖ + s * ‖(Qo ∘L S ∘L P) (z - W.starProjection z)‖ := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hs
    _ ≤ bW * ‖W.starProjection z‖ + c * (θ * ‖z‖) := add_le_add h1 h2
    _ ≤ bW * ‖z‖ + c * (θ * ‖z‖) := by
        have := mul_le_mul_of_nonneg_left hpn hbW
        linarith
    _ = (bW + c * θ) * ‖z‖ := by ring

end G2S4a.Cert

#check @G2S4a.Cert.leakWN3
#check @G2S4a.Cert.leakV_genN3
