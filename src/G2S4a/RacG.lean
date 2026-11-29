/-
G2S4a.RacG (Phase 3 stage C, §1 (A)): the contraction with a general vertex-3 tensor. For coefficients
φ on box3 d e c, Phi3 φ is the vertex-3 tensor with those coefficients; the integral of Y3fun times Phi3 φ is the finite
contraction Ycphi φ (the proof of Tet4c with iotaC d e c replaced by φ). With φ = phiXi (the coefficients of
(-z1)^d (y0)^e (x0+x1)^c) the invariance identity of RacA becomes the rational identity
Cvert(d,e,c) (-1)^D2 Ycomb = Ycphi phiXi.
-/
import G2S4a.RacA

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace Quaternion ComplexConjugate

namespace G2S4a

open G2Kernel

/-- the vertex-3 tensor with coefficients φ -/
def Phi3 (d e c : ℕ) (φ : ℕ → ℕ → ℕ → ℚ) (z3 z4 z2 : Fin 2 → ℂ) : ℂ :=
  ∑ t ∈ box3 d e c, (φ t.1 t.2.1 t.2.2 : ℂ) * (mono d t.1 z3 * mono e t.2.1 z4 * mono c t.2.2 z2)

/-- the twelve-index coefficient with vertex-3 coefficients φ -/
def Kcg (a b c d e f : ℕ) (φ : ℕ → ℕ → ℕ → ℚ) (T : Idx) : ℚ :=
  ((iotaC a b c T.1.1 T.1.2.1 T.1.2.2 * iotaC a e f T.2.1.1 T.2.1.2.1 T.2.1.2.2 *
    iotaC d b f T.2.2.1.1 T.2.2.1.2.1 T.2.2.1.2.2 : ℤ) : ℚ) * φ T.2.2.2.1 T.2.2.2.2.1 T.2.2.2.2.2

theorem Y3Phi_expand (a b c d e f : ℕ) (h0 : G2Num.SixJ.triad a b c) (h1 : G2Num.SixJ.triad a e f)
    (h2 : G2Num.SixJ.triad d b f) (φ : ℕ → ℕ → ℕ → ℚ) (w : Fin 6 → Sph 4) :
    Y3fun a b c d e f w * Phi3 d e c φ (spin (w 3)) (spin (w 4)) (spin (w 2)) =
      ∑ T ∈ Bbox a b c d e f, (Kcg a b c d e f φ T : ℂ) * ∏ i, phiT a b c d e f T i (w i) := by
  rw [Y3fun, Phi3, iotaB_expand a b c h0, iotaB_expand a e f h1, iotaB_expand d b f h2, sum_mul4]
  simp only [Bbox, Finset.sum_product]
  refine Finset.sum_congr rfl fun t0 _ => Finset.sum_congr rfl fun t1 _ => Finset.sum_congr rfl fun t2 _ =>
    Finset.sum_congr rfl fun t3 _ => ?_
  simp only [Kcg, phiT, edgeFun, Fin.prod_univ_six, Matrix.cons_val]
  push_cast
  ring

/-- the contraction integral -/
def Yg (a b c d e f : ℕ) (φ : ℕ → ℕ → ℕ → ℚ) : ℂ :=
  ∫ w, Y3fun a b c d e f w * Phi3 d e c φ (spin (w 3)) (spin (w 4)) (spin (w 2)) ∂(Measure.pi fun _ : Fin 6 => omega 4)

theorem Yg_expand (a b c d e f : ℕ) (h0 : G2Num.SixJ.triad a b c) (h1 : G2Num.SixJ.triad a e f)
    (h2 : G2Num.SixJ.triad d b f) (φ : ℕ → ℕ → ℕ → ℚ) :
    Yg a b c d e f φ = ∑ T ∈ Bbox a b c d e f, (Kcg a b c d e f φ T : ℂ) *
      ∏ i, ∫ x, phiT a b c d e f T i x ∂(omega 4) := by
  have h4 := omega_isProbabilityMeasure 4 (by norm_num)
  rw [Yg, show (∫ w, Y3fun a b c d e f w * Phi3 d e c φ (spin (w 3)) (spin (w 4)) (spin (w 2))
      ∂(Measure.pi fun _ : Fin 6 => omega 4)) =
      ∫ w, ∑ T ∈ Bbox a b c d e f, (Kcg a b c d e f φ T : ℂ) * ∏ i, phiT a b c d e f T i (w i)
        ∂(Measure.pi fun _ : Fin 6 => omega 4) from
      integral_congr_ae (Eventually.of_forall fun w => Y3Phi_expand a b c d e f h0 h1 h2 φ w)]
  rw [integral_finsetSum
    (f := fun (T : Idx) (w : Fin 6 → Sph 4) => (Kcg a b c d e f φ T : ℂ) * ∏ i, phiT a b c d e f T i (w i)) _
    (fun T _ => integrable_of_continuous_compactC _ (continuous_const.mul
      (continuous_finsetProd _ fun i _ => (continuous_phiT a b c d e f T i).comp' (continuous_apply i))))]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [integral_const_mul, integral_fintype_prod_eq_prod (ι := Fin 6) (E := fun _ => Sph 4)
    (μ := fun _ : Fin 6 => omega 4) (phiT a b c d e f T)]

def Gcg (a b c d e f : ℕ) (φ : ℕ → ℕ → ℕ → ℚ) (T : Idx) : ℂ :=
  (Kcg a b c d e f φ T : ℂ) * (Em a T.2.1.1 T.1.1 * Em b T.2.2.1.2.1 T.1.2.1 * Em c T.2.2.2.2.2 T.1.2.2 *
    Em d T.2.2.2.1 T.2.2.1.1 * Em e T.2.2.2.2.1 T.2.1.2.1 * Em f T.2.2.1.2.2 T.2.1.2.2)

theorem Yg_eq_sum_Gcg (a b c d e f : ℕ) (h0 : G2Num.SixJ.triad a b c) (h1 : G2Num.SixJ.triad a e f)
    (h2 : G2Num.SixJ.triad d b f) (φ : ℕ → ℕ → ℕ → ℚ) :
    Yg a b c d e f φ = ∑ T ∈ Bbox a b c d e f, Gcg a b c d e f φ T := by
  rw [Yg_expand a b c d e f h0 h1 h2 φ]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [prod_int_phiT a b c d e f T hT, Gcg]

def ycTermg (a b c d e f : ℕ) (φ : ℕ → ℕ → ℕ → ℚ) (μ : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℚ :=
  ((iotaC a b c (a - μ.1) (b - μ.2.1) (c - μ.2.2.1) * iotaC a e f μ.1 (e - μ.2.2.2.2.1) (f - μ.2.2.2.2.2) *
    iotaC d b f (d - μ.2.2.2.1) μ.2.1 μ.2.2.2.2.2 : ℤ) : ℚ) * φ μ.2.2.2.1 μ.2.2.2.2.1 μ.2.2.1 *
  (edgeW a μ.1 * edgeW b μ.2.1 * edgeW c μ.2.2.1 * edgeW d μ.2.2.2.1 * edgeW e μ.2.2.2.2.1 * edgeW f μ.2.2.2.2.2)

/-- the finite contraction with vertex-3 coefficients φ -/
def Ycphi (a b c d e f : ℕ) (φ : ℕ → ℕ → ℕ → ℚ) : ℚ := ∑ μ ∈ B6 a b c d e f, ycTermg a b c d e f φ μ

theorem ycTermg_eq_Gcg (a b c d e f : ℕ) (φ : ℕ → ℕ → ℕ → ℚ) (μ : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :
    ((ycTermg a b c d e f φ μ : ℚ) : ℂ) = Gcg a b c d e f φ (psi a b c d e f μ) := by
  obtain ⟨ma, mb, mc, md, me, mf⟩ := μ
  simp only [ycTermg, Gcg, Kcg, psi, Em, eq_self_iff_true, ↓reduceIte]
  push_cast
  ring

theorem sum_Gcg_eq_Ycphi (a b c d e f : ℕ) (φ : ℕ → ℕ → ℕ → ℚ) :
    ∑ T ∈ Bbox a b c d e f, Gcg a b c d e f φ T = (Ycphi a b c d e f φ : ℂ) := by
  rw [Ycphi, Rat.cast_sum]
  symm
  refine Finset.sum_bij_ne_zero (fun μ _ _ => psi a b c d e f μ) ?_ ?_ ?_ ?_
  · rintro ⟨ma, mb, mc, md, me, mf⟩ hμ -
    simp only [B6, Finset.mem_product, Finset.mem_range] at hμ
    simp only [psi, Bbox, box3, Finset.mem_product, Finset.mem_range]
    omega
  · rintro ⟨ma, mb, mc, md, me, mf⟩ - - ⟨ma', mb', mc', md', me', mf'⟩ - - h
    simp only [psi, Prod.mk.injEq] at h
    obtain ⟨-, ⟨h1, -, -⟩, ⟨-, h2, h3⟩, ⟨h4, h5, h6⟩⟩ := h
    subst h1 h2 h3 h4 h5 h6
    rfl
  · rintro ⟨⟨x0, y0, z0⟩, ⟨x1, y1, z1⟩, ⟨x2, y2, z2⟩, ⟨x3, y3, z3⟩⟩ hT hG
    have hG' := hG
    simp only [Gcg, mul_ne_zero_iff] at hG'
    obtain ⟨-, ⟨⟨⟨⟨ea, eb⟩, ec⟩, ed⟩, ee⟩, ef⟩ := hG'
    have ca := Em_cond ea
    have cb := Em_cond eb
    have cc := Em_cond ec
    have cd := Em_cond ed
    have ce := Em_cond ee
    have cf := Em_cond ef
    subst ca cb cc cd ce cf
    simp only [Bbox, box3, Finset.mem_product, Finset.mem_range] at hT
    refine ⟨(x1, y2, z3, x3, y3, z2), ?_, ?_, rfl⟩
    · simp only [B6, Finset.mem_product, Finset.mem_range]
      omega
    · rw [ycTermg_eq_Gcg]
      exact hG
  · rintro ⟨ma, mb, mc, md, me, mf⟩ - -
    exact ycTermg_eq_Gcg a b c d e f φ _

theorem Yg_eq_Ycphi (a b c d e f : ℕ) (h0 : G2Num.SixJ.triad a b c) (h1 : G2Num.SixJ.triad a e f)
    (h2 : G2Num.SixJ.triad d b f) (φ : ℕ → ℕ → ℕ → ℚ) : Yg a b c d e f φ = (Ycphi a b c d e f φ : ℂ) := by
  rw [Yg_eq_sum_Gcg a b c d e f h0 h1 h2 φ, sum_Gcg_eq_Ycphi]

/-! ### The fixed linear forms -/

/-- the coefficients of (-z1)^d (y0)^e (x0+x1)^c -/
def phiXi (d e c : ℕ) : ℕ → ℕ → ℕ → ℚ := fun md me mc => if md = d ∧ me = 0 then (-1) ^ d * (c.choose mc : ℚ) else 0

/-- the three test spinors -/
def xiT : Fin 3 → Fin 2 → ℂ := ![![0, -1], ![1, 0], ![1, 1]]

theorem Lf_xiT (d e c : ℕ) (z3 z4 z2 : Fin 2 → ℂ) :
    Lf (xiT 0) z3 one4 ^ d * Lf (xiT 1) z4 one4 ^ e * Lf (xiT 2) z2 one4 ^ c = Phi3 d e c (phiXi d e c) z3 z4 z2 := by
  have ha : alphaQ (qOf one4) = 1 := by rw [qOf_one4]; apply Complex.ext <;> simp [alphaQ]
  have hb : betaQ (qOf one4) = 0 := by rw [qOf_one4]; apply Complex.ext <;> simp [betaQ]
  simp only [Lf, xiT, ha, hb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val]
  simp only [map_zero, map_one, map_neg, zero_mul, zero_add, one_mul, mul_zero, neg_zero, add_zero, map_zero, mul_one]
  rw [Phi3, box3, Finset.sum_product, Finset.sum_eq_single d, Finset.sum_product, Finset.sum_eq_single 0]
  · simp only [phiXi, true_and, if_true, mono, Nat.sub_self, pow_zero, one_mul, Nat.sub_zero, mul_one]
    rw [add_comm (z2 0) (z2 1), add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun mc hmc => ?_
    push_cast
    rw [neg_pow]
    ring
  · intro me _ hme
    refine Finset.sum_eq_zero fun mc _ => ?_
    simp only [phiXi, hme, and_false, if_false]
    push_cast
    ring
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.succ_pos e)) h
  · intro md _ hmd
    refine Finset.sum_eq_zero fun p _ => ?_
    simp only [phiXi, hmd, false_and, if_false]
    push_cast
    ring
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) h

theorem iotaB_xiT (d e c : ℕ) : iotaB d e c (xiT 0) (xiT 1) (xiT 2) = (-1) ^ kk2 d e c := by
  simp only [iotaB, brk, xiT, kk2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val]
  simp

/-- ★ (A) in rational form -/
theorem Ycomb_invariance (a b c d e f : ℕ) (h0 : G2Num.SixJ.triad a b c) (h1 : G2Num.SixJ.triad a e f)
    (h2 : G2Num.SixJ.triad d b f) (h3 : G2Num.SixJ.triad d e c) :
    Cvert d e c * (-1) ^ kk2 d e c * Ycomb a b c d e f = Ycphi a b c d e f (phiXi d e c) := by
  have hI := Yint_invariance a b c d e f xiT
  rw [iotaB_xiT, Yint_eq_Ycomb a b c d e f h0 h1 h2 h3] at hI
  have hR : ∫ w, Y3fun a b c d e f w * (Lf (xiT 0) (spin (w 3)) one4 ^ d * Lf (xiT 1) (spin (w 4)) one4 ^ e *
      Lf (xiT 2) (spin (w 2)) one4 ^ c) ∂(Measure.pi fun _ : Fin 6 => omega 4) = Yg a b c d e f (phiXi d e c) := by
    unfold Yg
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    beta_reduce
    rw [Lf_xiT]
  rw [hR, Yg_eq_Ycphi a b c d e f h0 h1 h2] at hI
  apply Rat.cast_injective (α := ℂ)
  rw [← hI]
  push_cast
  simp [map_neg, map_one, map_pow]

end G2S4a
