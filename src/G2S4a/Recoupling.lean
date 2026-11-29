/-
G2S4a.Recoupling: the normalized theta-net basis e_s (tex l.1757-1759: "This subspace has an orthonormal basis e_s indexed by
the admissible label triples ... T(s,s') = (k_s k_{s'})^{1/2} ⟨e_s|e^{J(X+Y)}|e_{s'}⟩ ... rational combinations of recoupling
coefficients"), the parts of the recoupling that are proved here, and the named hypotheses `hRecoupling4`, `hRecoupling3`
(Phase 3 deferred by main): the matrix elements of the truncated vertical weight in the basis e_s, by the Racah 6j
symbols, exactly as the strip-cover replay uses them (N = 4: mfstruct2.py and mfops.py; N = 3: o3mfstruct.py). The 6j
symbols are parameters, to be instantiated with shared module.
Proved: e_s ∈ the range of Π_s, ⟪e_s, e_s'⟫ = 0 for s ≠ s', ‖e_s‖ = 1 when Θ(s) ≠ 0 (orthonormal over the admissible
triples at N = 4), K^{1/2} e_s = √k_s e_s, R_τ K^{1/2} e_s = r_{s_τ} √k_s e_s, ⟪e_s, b⟫ = √k_s k_t k_b √Θ(s).
-/
import G2S4a.Trunc7
import G2S4a.ThetaSum
import G2S4a.Theta4

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace

namespace G2S4a

open G2Kernel

variable {N : ℕ}

/-! ### The basis e_s -/

/-- e_s = I_s / ‖I_s‖ (0 if I_s = 0) -/
def eS (N : ℕ) (s : Fin 3 → ℕ) : Lp ℝ 2 (mu3 N) := (Real.sqrt (Theta N s))⁻¹ • thetaFn N s

theorem PiS_thetaFn (hN : 2 ≤ N) (s : Fin 3 → ℕ) : PiS N s (thetaFn N s) = thetaFn N s := by
  rw [thetaFn_eq_PiS hN, PiS_idem hN]

theorem PiS_eS (hN : 2 ≤ N) (s : Fin 3 → ℕ) : PiS N s (eS N s) = eS N s := by
  rw [eS, map_smul, PiS_thetaFn hN]

theorem inner_eS_of_ne (hN : 2 ≤ N) {s s' : Fin 3 → ℕ} (h : s ≠ s') : ⟪eS N s, eS N s'⟫_ℝ = 0 := by
  rw [← PiS_eS hN s, ← PiS_eS hN s']
  exact PiS_orth hN s s' h _ _

theorem norm_thetaFn (s : Fin 3 → ℕ) : ‖thetaFn N s‖ = Real.sqrt (Theta N s) := by
  rw [Theta, Real.sqrt_sq (norm_nonneg _)]

theorem norm_eS (s : Fin 3 → ℕ) (h : Theta N s ≠ 0) : ‖eS N s‖ = 1 := by
  rw [eS, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _), norm_thetaFn]
  exact inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (Theta_nonneg s) (Ne.symm h)))

theorem inner_eS_thetaFn (s : Fin 3 → ℕ) : ⟪eS N s, thetaFn N s⟫_ℝ = Real.sqrt (Theta N s) := by
  rw [eS, inner_smul_left, real_inner_self_eq_norm_sq, conj_trivial, show ‖thetaFn N s‖ ^ 2 = Theta N s from rfl]
  rcases eq_or_lt_of_le (Theta_nonneg s) with h0 | hpos
  · rw [← h0, Real.sqrt_zero]
    simp
  · have hs : Real.sqrt (Theta N s) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have e : Theta N s = Real.sqrt (Theta N s) * Real.sqrt (Theta N s) := (Real.mul_self_sqrt hpos.le).symm
    calc (Real.sqrt (Theta N s))⁻¹ * Theta N s =
        (Real.sqrt (Theta N s))⁻¹ * (Real.sqrt (Theta N s) * Real.sqrt (Theta N s)) := by rw [← e]
      _ = Real.sqrt (Theta N s) := by rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul]

/-- K^{1/2} e_s = √k_s e_s -/
theorem Khalf_eS (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (s : Fin 3 → ℕ) :
    Khalf N J (eS N s) = Real.sqrt (kS N J s) • eS N s := by
  conv_lhs => rw [← PiS_eS hN s]
  rw [← ContinuousLinearMap.comp_apply, Khalf_comp_PiS hN hJ s, ContinuousLinearMap.smul_apply, PiS_eS hN s]

/-- R_τ K^{1/2} e_s = r_{s_τ} √k_s e_s (tex l.1764: R_τ is diagonal on the label of row τ) -/
theorem RKhalf_eS (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (τ : Fin 3) (s : Fin 3 → ℕ) :
    RKhalf N J τ (eS N s) = (rate N (s τ) J * Real.sqrt (kS N J s)) • eS N s := by
  have h1 := (hasSum_RKhalf hN hJ τ).map (ContinuousLinearMap.apply ℝ (Lp ℝ 2 (mu3 N)) (eS N s))
    (ContinuousLinearMap.continuous _)
  have h2 : HasSum (fun s' : Fin 3 → ℕ => if s' = s then (rate N (s τ) J * Real.sqrt (kS N J s)) • eS N s else 0)
      ((rate N (s τ) J * Real.sqrt (kS N J s)) • eS N s) := hasSum_ite_eq s _
  refine h1.unique (h2.congr_fun fun s' => ?_)
  simp only [Function.comp_apply, ContinuousLinearMap.apply_apply, ContinuousLinearMap.smul_apply]
  by_cases h : s' = s
  · subst h
    rw [if_pos rfl, PiS_eS hN]
  · rw [if_neg h, ← PiS_eS hN s, ← ContinuousLinearMap.comp_apply, PiS_comp hN, if_neg h]
    simp

/-- ⟪e_s, b⟫ = √k_s k_t k_b √Θ(s) (the replay's boundary vector; N = 4: b(s)² = W_t W_h W_bb k_t² k_bb²) -/
theorem inner_eS_bvec (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (s : Fin 3 → ℕ) :
    ⟪eS N s, bvec N J⟫_ℝ = Real.sqrt (kS N J s) * (kConc N (s 0) J * kConc N (s 2) J) * Real.sqrt (Theta N s) := by
  rw [bvec, ← sa_inner _ (Khalf_isSelfAdjoint hN hJ), Khalf_eS hN hJ, inner_smul_left, conj_trivial,
    ← PiS_eS hN s, sa_inner _ (PiS_isSelfAdjoint s), PiS_V_one hN, inner_smul_right, inner_eS_thetaFn]
  ring

/-- the admissible label triples with labels ≤ L (tex l.1757; certint6/o3cert6 cut states) -/
def admBox (L : ℕ) : Finset (Fin 3 → ℕ) := (box L).filter fun s => adm (s 0) (s 1) (s 2)

theorem Theta4_pos_of_adm (s : Fin 3 → ℕ) (h : adm (s 0) (s 1) (s 2)) : 0 < Theta 4 s := by
  have e : s = ![s 0, s 1, s 2] := by
    funext i
    fin_cases i <;> rfl
  rw [e, Theta_N4, if_pos h]
  positivity

/-- at N = 4 the e_s, s admissible with labels ≤ L, are orthonormal -/
theorem orthonormal_eS4 (L : ℕ) : Orthonormal ℝ (fun s : admBox L => eS 4 s) :=
  ⟨fun s => norm_eS _ (Theta4_pos_of_adm s.1 (Finset.mem_filter.mp s.2).2).ne',
    fun s s' hss' => inner_eS_of_ne (by norm_num) (fun h => hss' (Subtype.ext h))⟩

/-! ### hRecoupling (N = 4) -/

/-- W_l = (l + 1) k_l (mfops, N = 4) -/
def W4 (J : ℝ) (l : ℕ) : ℝ := ((l : ℝ) + 1) * kConc 4 l J

/-- the N = 4 replay matrix (D A2(cB) A1(cA) D)_{s', s} of mfstruct2.py/mfops.py, vertical labels ≤ Lv:
A1 (bond T–M, label a): (t, h, bb) → hub (bb, g, tp), {bb g tp; a t h}² (g + 1) (a + 1) cA a;
A2 (bond M–B, label b): hub (bb, g, tp) → (tp, hp, bbp), {tp hp bbp; b bb g}² (b + 1) cB b;
D = diag √(W_t W_h W_bb); the hub label g ranges over 0..2L. With cA = cB = k this is S(J) (W_a = (a+1) k_a); the energy
insertions use cA = k' (T_X), cB = k' (T_Y), both (T_XY). -/
def replayM4 (sixjSq : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (J : ℝ) (L Lv : ℕ) (cA cB : ℕ → ℝ) (s' s : Fin 3 → ℕ) : ℝ :=
  Real.sqrt (W4 J (s' 0) * W4 J (s' 1) * W4 J (s' 2)) * Real.sqrt (W4 J (s 0) * W4 J (s 1) * W4 J (s 2)) *
    ∑ g ∈ Finset.range (2 * L + 1), ∑ a ∈ Finset.range (Lv + 1), ∑ b ∈ Finset.range (Lv + 1),
      (sixjSq (s' 0) (s' 1) (s' 2) b (s 2) g * (((b : ℝ) + 1) * cB b)) *
        (sixjSq (s 2) g (s' 0) a (s 0) (s 1) * ((g : ℝ) + 1) * (((a : ℝ) + 1) * cA a))

/-- the kernel of K^{1/2} M K^{1/2} between e_s' and e_s, M the vertical weight with labels ≤ A -/
def vertMat (N : ℕ) (J : ℝ) (A : ℕ) (cA cB : ℕ → ℝ) (s' s : Fin 3 → ℕ) : ℝ :=
  ⟪eS N s', (Khalf N J ∘L mop (mu3 N) (vertC N A cA cB) ∘L Khalf N J) (eS N s)⟫_ℝ

/-- **hRecoupling4 L** (named hypothesis; Phase 3): (i) multiplicity one, {e_s : s ∈ admBox L} spans P_L H; (ii) the matrix of
K^{1/2} V_Lv K^{1/2} in the basis e_s is the replay's matrix, for every vertical cutoff Lv and coefficient sequences;
(iii) the cutoff 2L is exact for T, T_X, T_Y, T_XY between cut states (triangle rule). -/
def hRecoupling4 (sixjSq : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (L : ℕ) : Prop :=
  (∀ x ∈ Hinv 4, PL 4 L x = ∑ s ∈ admBox L, ⟪eS 4 s, x⟫_ℝ • eS 4 s) ∧
  (∀ J : ℝ, 0 < J → ∀ (Lv : ℕ) (cA cB : ℕ → ℝ), ∀ s ∈ admBox L, ∀ s' ∈ admBox L,
    vertMat 4 J Lv cA cB s' s = replayM4 sixjSq J L Lv cA cB s' s) ∧
  (∀ J : ℝ, 0 < J → ∀ s ∈ admBox L, ∀ s' ∈ admBox L,
    ⟪eS 4 s', Top 4 J (eS 4 s)⟫_ℝ = vertMat 4 J (2 * L) (fun a => kConc 4 a J) (fun a => kConc 4 a J) s' s ∧
    ⟪eS 4 s', TX 4 J (eS 4 s)⟫_ℝ = vertMat 4 J (2 * L) (fun a => deriv (kConc 4 a) J) (fun a => kConc 4 a J) s' s ∧
    ⟪eS 4 s', TY 4 J (eS 4 s)⟫_ℝ = vertMat 4 J (2 * L) (fun a => kConc 4 a J) (fun a => deriv (kConc 4 a) J) s' s ∧
    ⟪eS 4 s', TXY 4 J (eS 4 s)⟫_ℝ =
      vertMat 4 J (2 * L) (fun a => deriv (kConc 4 a) J) (fun a => deriv (kConc 4 a) J) s' s)

/-! ### hRecoupling (N = 3) -/

/-- g(x, y, z) = √((2x+1)(2y+1)(2z+1)) (x y z; 0 0 0) (o3struct.gval), three0 the signed 3j symbol -/
def g3 (three0 : ℕ → ℕ → ℕ → ℝ) (x y z : ℕ) : ℝ :=
  Real.sqrt ((2 * (x : ℝ) + 1) * (2 * (y : ℝ) + 1) * (2 * (z : ℝ) + 1)) * three0 x y z

/-- the N = 3 replay matrix of o3mfstruct.py, vertical labels ≤ Lv, W_l = k_l, D = diag √(k_a k_b k_c):
A1 (bond M–B, label q, spectator a): (a, b, c) → hub (a, b2, c'), (-1)^{a+c+c'} g(b2,q,b) g(c',q,c) {b2 c' a; c b q} cQ q;
A2 (bond T–M, label p, spectator c'): hub (a, b2, c') → (a', b', c'), (-1)^{a+b'} g(a',p,a) g(b',p,b2) {a' b' c'; b2 a p} cP p;
b2 ranges over 0..2L. -/
def replayM3 (sixj : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (three0 : ℕ → ℕ → ℕ → ℝ) (J : ℝ) (L Lv : ℕ) (cP cQ : ℕ → ℝ)
    (s' s : Fin 3 → ℕ) : ℝ :=
  Real.sqrt (kConc 3 (s' 0) J * kConc 3 (s' 1) J * kConc 3 (s' 2) J) *
    Real.sqrt (kConc 3 (s 0) J * kConc 3 (s 1) J * kConc 3 (s 2) J) *
    ∑ b2 ∈ Finset.range (2 * L + 1), ∑ p ∈ Finset.range (Lv + 1), ∑ q ∈ Finset.range (Lv + 1),
      ((-1 : ℝ) ^ (s 0 + s' 1) * g3 three0 (s' 0) p (s 0) * g3 three0 (s' 1) p b2 *
          sixj (s' 0) (s' 1) (s' 2) b2 (s 0) p * cP p) *
        ((-1 : ℝ) ^ (s 0 + s 2 + s' 2) * g3 three0 b2 q (s 1) * g3 three0 (s' 2) q (s 2) *
          sixj b2 (s' 2) (s 0) (s 2) (s 1) q * cQ q)

/-- the replay basis at N = 3: e'_s = (-1)^{(t+h+b)/2} e_s (the sign of g(t,h,b) in o3cert6's boundary vector
b(t,h,bb) = √(W_t W_h W_bb) W_t W_bb g(t,h,bb); to be confirmed in Phase 3) -/
def eS3 (s : Fin 3 → ℕ) : Lp ℝ 2 (mu3 3) := ((-1 : ℝ) ^ ((s 0 + s 1 + s 2) / 2)) • eS 3 s

/-- **hRecoupling3 L** (named hypothesis; Phase 3): Θ ≠ 0 on admissible triples, multiplicity one, the replay's matrix
in the basis e'_s for every cutoff Lv, and exactness of the cutoff 2L for T, T_X, T_Y, T_XY -/
def hRecoupling3 (sixj : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (three0 : ℕ → ℕ → ℕ → ℝ) (L : ℕ) : Prop :=
  (∀ s ∈ admBox L, Theta 3 s ≠ 0) ∧
  (∀ x ∈ Hinv 3, PL 3 L x = ∑ s ∈ admBox L, ⟪eS 3 s, x⟫_ℝ • eS 3 s) ∧
  (∀ J : ℝ, 0 < J → ∀ (Lv : ℕ) (cP cQ : ℕ → ℝ), ∀ s ∈ admBox L, ∀ s' ∈ admBox L,
    ⟪eS3 s', (Khalf 3 J ∘L mop (mu3 3) (vertC 3 Lv cP cQ) ∘L Khalf 3 J) (eS3 s)⟫_ℝ =
      replayM3 sixj three0 J L Lv cP cQ s' s) ∧
  (∀ J : ℝ, 0 < J → ∀ s ∈ admBox L, ∀ s' ∈ admBox L,
    ⟪eS 3 s', Top 3 J (eS 3 s)⟫_ℝ = vertMat 3 J (2 * L) (fun a => kConc 3 a J) (fun a => kConc 3 a J) s' s ∧
    ⟪eS 3 s', TX 3 J (eS 3 s)⟫_ℝ = vertMat 3 J (2 * L) (fun a => deriv (kConc 3 a) J) (fun a => kConc 3 a J) s' s ∧
    ⟪eS 3 s', TY 3 J (eS 3 s)⟫_ℝ = vertMat 3 J (2 * L) (fun a => kConc 3 a J) (fun a => deriv (kConc 3 a) J) s' s ∧
    ⟪eS 3 s', TXY 3 J (eS 3 s)⟫_ℝ =
      vertMat 3 J (2 * L) (fun a => deriv (kConc 3 a) J) (fun a => deriv (kConc 3 a) J) s' s)

end G2S4a
