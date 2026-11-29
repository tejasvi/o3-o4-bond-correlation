/- generated from G2Num.SJ4.S3S1Frame 4fc7c5a7 -/
/- patched from S3S1Frame.lean e7236322 with (2 replacements) -/
/- generated (mode m2s4c) from S3S1Frame.lean 3318524f -/
/-
G2Num.SJ4.S3S1Frame (stage S1 for main;: the frame stage of cert_of_verdict, stmt_S1_frame
(G2Num.CertStmts5c 8a450925, l.100), from the S0 stage statement stmt_S0_vtmv (l.92), taken as a hypothesis. The frame vectors
v_k(t) = (V0 + t V1 + t² V2)/2^P are enclosed by VFOf (`frame_encl`: point coefficients, zero remainder; the sizes from
DataSize); vdot, vsmul, VT.sub, TM.mul and TM.inv are sound (encl_vdot, encl_vsmul, encl_sub, encl_mul, encl_inv,
the last with frameOk's range margin 2^128); the residual bound frRk is the Minkowski sum of the component norms normUpQ with
|t| ≤ h, t² ≤ H2, |t|³ ≤ H3 (`vt_norm_bound`). `S1_core` concludes the stage for one interval from the vtmv enclosure of frSv;
it serves stmt_S1_frame here and stmt_S1_frame2 (CertStmts5e, from stmt_S0_vtmv2) in a later module.
-/
import G2SJ.MStmt3yb
import G2Num.VTSoundS3cb
import G2Num.SJ3N.S3LeibStruct
import G2Num.S3LeibStruct

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3N.S3L

open G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 G2Num.CertSJ3N.L5 G2Num.CertSJ3N.M G2Num.CertS3c

/-! ### sizes and arrays -/

theorem range_map_get {α : Type} [Inhabited α] (F : ℕ → α) {n i : ℕ} (hi : i < n) :
    ((Array.range n).map F)[i]! = F i := by
  rw [getElem!_amap _ _ (by simp; omega), getElem!_pos (Array.range n) i (by simp; omega)]
  simp only [Array.getElem_range]

theorem buildStruct_nS (L P' : ℕ) : (G2Num.StripS.buildStruct L P').nS = (G2Num.S3L.stLoop L).1.size := rfl

theorem cfOf_nS (iv : IvData) (h : iv.model = 3) : (cfOf iv).nS = nSt iv := by
  have hc : cfOf iv = ⟨iv.L, (G2Num.StripS3v.buildStruct3V iv.L iv.L P).nS, (G2Num.StripS3v.buildStruct3V iv.L iv.L P).nH⟩ := by
    simp [cfOf, h]
  rw [hc]
  show (G2Num.StripS3v.buildStruct3V iv.L iv.L P).nS = (G2Num.StripS.buildStruct iv.L 0).nS
  rw [show (G2Num.StripS3v.buildStruct3V iv.L iv.L P).nS = (G2Num.S3L.stLoop iv.L).1.size from rfl, buildStruct_nS]

theorem VOf_size (iv : IvData) (hC : HypC3 iv) (k b : ℕ) (hk : k < 4) (hb : b < 3) :
    (((VOf iv)[k]!)[b]!).size = nSt iv := by
  have hm : iv.model = 3 := hC.1
  have hS := hC.2.2.2
  unfold setupOk at hS
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hS
  have hfr : (unpackI iv.frames).size = 12 * (cfOf iv).nS := hS.2.1.2
  unfold VOf
  rw [range_map_get _ hk, range_map_get _ hb]
  simp only [Array.size_extract]
  rw [hfr, cfOf_nS iv hm]
  have hle : (3 * k + b + 1) * nSt iv ≤ 12 * nSt iv := Nat.mul_le_mul_right _ (by omega)
  rw [min_eq_left hle, Nat.add_mul (3 * k + b) 1 (nSt iv), one_mul, Nat.add_sub_cancel_left]

/-- the frame vector v_k(t) on ℕ indices (vFr's values) -/
def vFn (iv : IvData) (k : ℕ) (t : ℝ) (j : ℕ) : ℝ :=
  (((((VOf iv)[k]!)[0]!)[j]! : ℝ) + ((((VOf iv)[k]!)[1]!)[j]! : ℝ) * t + ((((VOf iv)[k]!)[2]!)[j]! : ℝ) * t ^ 2) / 2 ^ P

/-- **the frame vectors**: VFOf encloses v_k(t) (point coefficients, zero remainder) -/
theorem frame_encl (iv : IvData) (hC : HypC3 iv) (k : ℕ) (hk : k < 4) :
    VT.Encl (G2Num.L5S3.hQs3 iv) ((VFOf iv)[k]!) (nSt iv) (vFn iv k) := by
  have hsz := fun b (hb : b < 3) => VOf_size iv hC k b hk hb
  have hVF : (VFOf iv)[k]! = ⟨IVec.ofPoint ((VOf iv)[k]!)[0]!, IVec.ofPoint ((VOf iv)[k]!)[1]!,
      IVec.ofPoint ((VOf iv)[k]!)[2]!, IVec.zero (cfOf iv).nS⟩ := by
    unfold VFOf
    rw [getElem!_amap _ _ (by simp [VOf]; omega)]
  rw [hVF]
  refine ⟨fun j => ((((VOf iv)[k]!)[0]!)[j]! : ℝ) / 2 ^ P, fun j => ((((VOf iv)[k]!)[1]!)[j]! : ℝ) / 2 ^ P,
    fun j => ((((VOf iv)[k]!)[2]!)[j]! : ℝ) / 2 ^ P, ?_, ?_, ?_, fun t _ => ⟨fun _ => 0, ?_, fun i _ => ?_⟩⟩
  · have h := IVec.mem_ofPoint (((VOf iv)[k]!)[0]!)
    rwa [hsz 0 (by norm_num)] at h
  · have h := IVec.mem_ofPoint (((VOf iv)[k]!)[1]!)
    rwa [hsz 1 (by norm_num)] at h
  · have h := IVec.mem_ofPoint (((VOf iv)[k]!)[2]!)
    rwa [hsz 2 (by norm_num)] at h
  · show (IVec.zero (cfOf iv).nS).Mem (nSt iv) (fun _ => 0)
    rw [cfOf_nS iv hC.1]
    exact IVec.mem_zero _
  · unfold vFn
    ring

/-! ### Minkowski and the residual bound -/

theorem sqrt_sum_add_le (s : Finset ℕ) (x y : ℕ → ℝ) :
    Real.sqrt (∑ i ∈ s, (x i + y i) ^ 2) ≤ Real.sqrt (∑ i ∈ s, x i ^ 2) + Real.sqrt (∑ i ∈ s, y i ^ 2) := by
  have hX : 0 ≤ ∑ i ∈ s, x i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hY : 0 ≤ ∑ i ∈ s, y i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hcs : ∑ i ∈ s, x i * y i ≤ Real.sqrt (∑ i ∈ s, x i ^ 2) * Real.sqrt (∑ i ∈ s, y i ^ 2) := by
    rw [← Real.sqrt_mul hX]
    exact (le_abs_self _).trans (Real.abs_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq s x y))
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have e : ∑ i ∈ s, (x i + y i) ^ 2 = ∑ i ∈ s, x i ^ 2 + 2 * ∑ i ∈ s, x i * y i + ∑ i ∈ s, y i ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, add_sq, Real.sq_sqrt hX, Real.sq_sqrt hY]
  nlinarith [hcs]

theorem sqrt_sum_smul (s : Finset ℕ) (c : ℝ) (x : ℕ → ℝ) :
    Real.sqrt (∑ i ∈ s, (c * x i) ^ 2) = |c| * Real.sqrt (∑ i ∈ s, x i ^ 2) := by
  have e : ∑ i ∈ s, (c * x i) ^ 2 = c ^ 2 * ∑ i ∈ s, x i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- **the residual bound**: a VT enclosing ψ bounds ‖ψ(t)‖ 2^Q by the Minkowski sum of its component norms -/
theorem vt_norm_bound {h : ℤ} {r : VT} {n : ℕ} {ψ : ℝ → ℕ → ℝ} (hr : r.Encl h n ψ) {t : ℝ}
    (ht : |t| * 2 ^ Q ≤ h) :
    Real.sqrt (∑ i ∈ Finset.range n, ψ t i ^ 2) * 2 ^ Q ≤
      ((normUpQ r.c0 + umul (mkCtx h).h (normUpQ r.c1) + umul (mkCtx h).H2 (normUpQ r.c2) +
        umul (mkCtx h).H3 (normUpQ r.R) : ℤ) : ℝ) := by
  obtain ⟨α0, α1, α2, h0, h1, h2, hρ⟩ := hr
  obtain ⟨ρ, hR, hψ⟩ := hρ t ht
  have e : ∑ i ∈ Finset.range n, ψ t i ^ 2 =
      ∑ i ∈ Finset.range n, (α0 i + t * α1 i + t ^ 2 * α2 i + t ^ 3 * ρ i) ^ 2 :=
    Finset.sum_congr rfl fun i hi => by rw [hψ i (Finset.mem_range.1 hi)]; ring
  have m1 : Real.sqrt (∑ i ∈ Finset.range n, (α0 i + t * α1 i + t ^ 2 * α2 i + t ^ 3 * ρ i) ^ 2) ≤
      Real.sqrt (∑ i ∈ Finset.range n, (α0 i + t * α1 i + t ^ 2 * α2 i) ^ 2) +
        Real.sqrt (∑ i ∈ Finset.range n, (t ^ 3 * ρ i) ^ 2) :=
    sqrt_sum_add_le _ (fun i => α0 i + t * α1 i + t ^ 2 * α2 i) (fun i => t ^ 3 * ρ i)
  have m2 : Real.sqrt (∑ i ∈ Finset.range n, (α0 i + t * α1 i + t ^ 2 * α2 i) ^ 2) ≤
      Real.sqrt (∑ i ∈ Finset.range n, (α0 i + t * α1 i) ^ 2) + Real.sqrt (∑ i ∈ Finset.range n, (t ^ 2 * α2 i) ^ 2) :=
    sqrt_sum_add_le _ (fun i => α0 i + t * α1 i) (fun i => t ^ 2 * α2 i)
  have m3 : Real.sqrt (∑ i ∈ Finset.range n, (α0 i + t * α1 i) ^ 2) ≤
      Real.sqrt (∑ i ∈ Finset.range n, α0 i ^ 2) + Real.sqrt (∑ i ∈ Finset.range n, (t * α1 i) ^ 2) :=
    sqrt_sum_add_le _ α0 (fun i => t * α1 i)
  rw [sqrt_sum_smul] at m1 m2 m3
  have n0 := normUpQ_ge h0
  have n1 := normUpQ_ge h1
  have n2 := normUpQ_ge h2
  have n3 := normUpQ_ge hR
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  have hN1 : (0 : ℝ) ≤ (normUpQ r.c1 : ℝ) := (by positivity : (0 : ℝ) ≤ _).trans n1
  have hN2 : (0 : ℝ) ≤ (normUpQ r.c2 : ℝ) := (by positivity : (0 : ℝ) ≤ _).trans n2
  have hN3 : (0 : ℝ) ≤ (normUpQ r.R : ℝ) := (by positivity : (0 : ℝ) ≤ _).trans n3
  have ht0 : 0 ≤ |t| := abs_nonneg t
  have hh0 : (0 : ℝ) ≤ (h : ℝ) := (mul_nonneg ht0 hQ.le).trans ht
  -- the powers of t at scale 2^Q
  have hH2 : t ^ 2 * 2 ^ Q ≤ (((mkCtx h).H2 : ℤ) : ℝ) := by
    show t ^ 2 * 2 ^ Q ≤ ((cdQ (h * h) : ℤ) : ℝ)
    refine le_trans ?_ (le_cdQ _)
    rw [Int.cast_mul, le_div_iff₀ hQ]
    have hm : |t| * 2 ^ Q * (|t| * 2 ^ Q) ≤ (h : ℝ) * h := mul_le_mul ht ht (by positivity) hh0
    have e : t ^ 2 * 2 ^ Q * 2 ^ Q = |t| * 2 ^ Q * (|t| * 2 ^ Q) := by rw [← sq_abs t]; ring
    rw [e]
    exact hm
  have hH3 : |t| ^ 3 * 2 ^ Q ≤ (((mkCtx h).H3 : ℤ) : ℝ) := by
    show |t| ^ 3 * 2 ^ Q ≤ ((cdQ (cdQ (h * h) * h) : ℤ) : ℝ)
    refine le_trans ?_ (le_cdQ _)
    rw [Int.cast_mul, le_div_iff₀ hQ]
    have h2' : t ^ 2 * 2 ^ Q ≤ ((cdQ (h * h) : ℤ) : ℝ) := hH2
    have hm : t ^ 2 * 2 ^ Q * (|t| * 2 ^ Q) ≤ ((cdQ (h * h) : ℤ) : ℝ) * h := mul_le_mul h2' ht (by positivity) (by
      exact (by positivity : (0 : ℝ) ≤ t ^ 2 * 2 ^ Q).trans h2')
    have e : |t| ^ 3 * 2 ^ Q * 2 ^ Q = t ^ 2 * 2 ^ Q * (|t| * 2 ^ Q) := by rw [← sq_abs t]; ring
    rw [e]
    exact hm
  have u1 : |t| * (normUpQ r.c1 : ℝ) ≤ ((umul (mkCtx h).h (normUpQ r.c1) : ℤ) : ℝ) := by
    show |t| * (normUpQ r.c1 : ℝ) ≤ ((cdQ (h * normUpQ r.c1) : ℤ) : ℝ)
    refine le_trans ?_ (le_cdQ _)
    rw [Int.cast_mul, le_div_iff₀ hQ]
    nlinarith [mul_le_mul_of_nonneg_right ht hN1]
  have u2 : t ^ 2 * (normUpQ r.c2 : ℝ) ≤ ((umul (mkCtx h).H2 (normUpQ r.c2) : ℤ) : ℝ) := by
    show t ^ 2 * (normUpQ r.c2 : ℝ) ≤ ((cdQ ((mkCtx h).H2 * normUpQ r.c2) : ℤ) : ℝ)
    refine le_trans ?_ (le_cdQ _)
    rw [Int.cast_mul, le_div_iff₀ hQ]
    nlinarith [mul_le_mul_of_nonneg_right hH2 hN2]
  have u3 : |t| ^ 3 * (normUpQ r.R : ℝ) ≤ ((umul (mkCtx h).H3 (normUpQ r.R) : ℤ) : ℝ) := by
    show |t| ^ 3 * (normUpQ r.R : ℝ) ≤ ((cdQ ((mkCtx h).H3 * normUpQ r.R) : ℤ) : ℝ)
    refine le_trans ?_ (le_cdQ _)
    rw [Int.cast_mul, le_div_iff₀ hQ]
    nlinarith [mul_le_mul_of_nonneg_right hH3 hN3]
  have ha2 : |t ^ 2| = t ^ 2 := abs_of_nonneg (sq_nonneg t)
  have ha3 : |t ^ 3| = |t| ^ 3 := abs_pow t 3
  rw [ha2] at m2
  rw [ha3] at m1
  rw [e]
  push_cast
  have s1 : 0 ≤ Real.sqrt (∑ i ∈ Finset.range n, α1 i ^ 2) := Real.sqrt_nonneg _
  have s2 : 0 ≤ Real.sqrt (∑ i ∈ Finset.range n, α2 i ^ 2) := Real.sqrt_nonneg _
  have s3 : 0 ≤ Real.sqrt (∑ i ∈ Finset.range n, ρ i ^ 2) := Real.sqrt_nonneg _
  have k1 : |t| * Real.sqrt (∑ i ∈ Finset.range n, α1 i ^ 2) * 2 ^ Q ≤ |t| * (normUpQ r.c1 : ℝ) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left n1 ht0
  have k2 : t ^ 2 * Real.sqrt (∑ i ∈ Finset.range n, α2 i ^ 2) * 2 ^ Q ≤ t ^ 2 * (normUpQ r.c2 : ℝ) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left n2 (sq_nonneg t)
  have k3 : |t| ^ 3 * Real.sqrt (∑ i ∈ Finset.range n, ρ i ^ 2) * 2 ^ Q ≤ |t| ^ 3 * (normUpQ r.R : ℝ) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left n3 (pow_nonneg ht0 3)
  have hsum : Real.sqrt (∑ i ∈ Finset.range n, (α0 i + t * α1 i + t ^ 2 * α2 i + t ^ 3 * ρ i) ^ 2) ≤
      Real.sqrt (∑ i ∈ Finset.range n, α0 i ^ 2) + |t| * Real.sqrt (∑ i ∈ Finset.range n, α1 i ^ 2) +
        t ^ 2 * Real.sqrt (∑ i ∈ Finset.range n, α2 i ^ 2) + |t| ^ 3 * Real.sqrt (∑ i ∈ Finset.range n, ρ i ^ 2) := by
    linarith
  have := mul_le_mul_of_nonneg_right hsum hQ.le
  nlinarith

/-! ### the stage -/

theorem mid_pt (x : ℤ) : TM.mid (SI.pt x) = x := by
  simp only [TM.mid, SI.pt, fdiv]
  omega

/-- the polynomial of midTM -/
theorem midPoly_midTM (f : TM) (t : ℝ) : midPoly (TM.midTM f) t =
    (TM.mid f.a0 : ℝ) / 2 ^ Q + (TM.mid f.a1 : ℝ) / 2 ^ Q * t + (TM.mid f.a2 : ℝ) / 2 ^ Q * t ^ 2 +
      (TM.mid f.R : ℝ) / 2 ^ Q * t ^ 3 := by
  simp only [midPoly, TM.midTM, mid_pt]

theorem frameOk_margin (iv : IvData) (hF : frameOk iv = true) (k : ℕ) (hk : k < 4) :
    (2 : ℤ) ^ 128 ≤ (TM.range (ctxOf iv) (frDen iv k)).lo := by
  unfold frameOk at hF
  rw [List.all_eq_true] at hF
  have h := hF k (by rw [List.mem_range'_1]; omega)
  unfold TM.rangePos at h
  have h' := of_decide_eq_true h
  simpa [MARGIN] using h'

/-- **S1 for one interval**, from the vtmv enclosure of frSv -/
theorem S1_core (iv : IvData) (hC : HypC3 iv) (hF : frameOk iv = true) (k : ℕ) (hk : k < 4)
    (hS : VT.Encl (G2Num.L5S3.hQs3 iv) (frSv iv k) (nSt iv)
      (fun t i => if h : i < nSt iv then ∑ j : Fin (nSt iv), Xtil3 iv .S t ⟨i, h⟩ j * vFn iv k t j.val else 0)) :
    TM.Encl (G2Num.L5S3.hQs3 iv) (frDen iv k) (fun t => dotR (vFr iv k t) (vFr iv k t)) ∧
    TM.Encl (G2Num.L5S3.hQs3 iv) (frRho iv k) (rhoR iv k) ∧
    ∀ t, InI iv t →
      normR (fun i => (Xtil3 iv .S t).mulVec (vFr iv k t) i - midPoly (TM.midTM (frRho iv k)) t * vFr iv k t i) ≤
        (frRk iv k : ℝ) / 2 ^ Q := by
  have hV := frame_encl iv hC k hk
  have hh : 0 ≤ G2Num.L5S3.hQs3 iv := by unfold G2Num.L5S3.hQs3; positivity
  -- the denominator
  have hden := encl_vdot hV hV
  have eden : (fun t => ∑ i ∈ Finset.range (nSt iv), vFn iv k t i * vFn iv k t i) =
      fun t => dotR (vFr iv k t) (vFr iv k t) := by
    funext t
    unfold dotR
    rw [← Fin.sum_univ_eq_sum_range (fun i => vFn iv k t i * vFn iv k t i) (nSt iv)]
    rfl
  rw [eden] at hden
  -- the numerator
  have hnum := encl_vdot hV hS
  have enum : (fun t => ∑ i ∈ Finset.range (nSt iv), vFn iv k t i *
      (if h : i < nSt iv then ∑ j : Fin (nSt iv), Xtil3 iv .S t ⟨i, h⟩ j * vFn iv k t j.val else 0)) =
      fun t => dotR (vFr iv k t) ((Xtil3 iv .S t).mulVec (vFr iv k t)) := by
    funext t
    unfold dotR
    rw [← Fin.sum_univ_eq_sum_range (fun i => vFn iv k t i *
      (if h : i < nSt iv then ∑ j : Fin (nSt iv), Xtil3 iv .S t ⟨i, h⟩ j * vFn iv k t j.val else 0)) (nSt iv)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [dite_eq_left i.isLt]
    rfl
  rw [enum] at hnum
  refine ⟨hden, ?_, ?_⟩
  · -- the Rayleigh quotient
    have hinv := TM.encl_inv hh hden (Or.inl (frameOk_margin iv hF k hk))
    have hrho := TM.encl_mul hnum hinv
    have erho : (fun t => dotR (vFr iv k t) ((Xtil3 iv .S t).mulVec (vFr iv k t)) *
        (1 / dotR (vFr iv k t) (vFr iv k t))) = rhoR iv k := by
      funext t
      unfold rhoR
      rw [mul_one_div]
    rw [erho] at hrho
    exact hrho
  · -- the residual
    intro t ht
    have hmid := TM.encl_midTM (G2Num.L5S3.hQs3 iv) (frRho iv k)
    have hsm := encl_vsmul hmid hV
    have hres := VT.encl_sub hS hsm
    have hb := vt_norm_bound hres ht
    have hQ : (0 : ℝ) < 2 ^ Q := by positivity
    rw [le_div_iff₀ hQ]
    refine le_trans (le_of_eq ?_) hb
    unfold normR dotR
    congr 2
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sq]
    congr 1
    simp only [dite_eq_left i.isLt, midPoly_midTM]
    rfl

/-- **S1 (stmt_S1_frame of CertStmts5c)** from the S0 stage statement stmt_S0_vtmv -/
theorem S1_frame_of_vtmv (h0 : stmt_S0_vtmv) : stmt_S1_frame := by
  intro iv hC hF k hk
  exact S1_core iv hC hF k hk (h0 iv hC #[Kind.S] ((VFOf iv)[k]!) (vFn iv k) (frame_encl iv hC k hk) 0 (by simp))

end G2Num.CertSJ3N.S3L
