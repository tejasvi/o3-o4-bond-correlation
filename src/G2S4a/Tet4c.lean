/-
G2S4a.Tet4c (Phase 3 stage C, §4): the holomorphic tetrahedron is the finite contraction Ycomb.
On triads each ι expands in monomials z₀^(l-m) z₁^m with the integer coefficients iotaC (three binomial expansions,
regrouped by the exponent triple); the product of the four expansions is a sum over twelve indices of products of six
edge functions; each edge integral is a complex moment (spin w = (α, -β̄) at the j-end, spin (rJ w) = (β, ᾱ) at the
i-end) and forces the i-end index to l - (j-end index), with weight edgeW; the twelve-index sum collapses to the
six-index Ycomb . Off the triads Yint need not vanish (Yint 1 0 0 0 0 0 = 1), so Yint_eq_Ycomb carries
the four triad hypotheses; tet4_eq_Ycomb holds for all labels (Π C_v = 0 off the triads).
-/
import G2S4a.Tet4b

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace Quaternion ComplexConjugate

namespace G2S4a

open G2Kernel

/-! ### Finite-sum helpers -/

theorem sum_mul3 {ι κ ν : Type*} (s : Finset ι) (t : Finset κ) (u : Finset ν) (A : ι → ℂ) (B : κ → ℂ) (C : ν → ℂ) :
    (∑ i ∈ s, A i) * (∑ j ∈ t, B j) * (∑ k ∈ u, C k) = ∑ i ∈ s, ∑ j ∈ t, ∑ k ∈ u, A i * B j * C k := by
  rw [Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]

theorem sum_mul4 {ι κ ν ρ : Type*} (s : Finset ι) (t : Finset κ) (u : Finset ν) (v : Finset ρ) (A : ι → ℂ)
    (B : κ → ℂ) (C : ν → ℂ) (D : ρ → ℂ) :
    (∑ i ∈ s, A i) * (∑ j ∈ t, B j) * (∑ k ∈ u, C k) * (∑ l ∈ v, D l) =
      ∑ i ∈ s, ∑ j ∈ t, ∑ k ∈ u, ∑ l ∈ v, A i * B j * C k * D l := by
  rw [sum_mul3, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]

/-! ### The monomial expansion of ι -/

/-- the monomial z₀^(l-m) z₁^m -/
def mono (l m : ℕ) (z : Fin 2 → ℂ) : ℂ := z 0 ^ (l - m) * z 1 ^ m

/-- the index box of one vertex -/
def box3 (l1 l2 l3 : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  Finset.range (l1 + 1) ×ˢ (Finset.range (l2 + 1) ×ˢ Finset.range (l3 + 1))

/-- the coefficients of ι in the monomial basis (iota_table): on triads, the sum over i_k ≤ k_k with
(m1, m2, m3) = (i3 + (k2 - i2), (k3 - i3) + i1, (k1 - i1) + i2) of (-1)^(i1+i2+i3) C(k1,i1) C(k2,i2) C(k3,i3), where
k1 = (l2+l3-l1)/2, k2 = (l1+l3-l2)/2, k3 = (l1+l2-l3)/2 (all subtractions exact since i_k ≤ k_k); 0 off triads -/
def iotaC (l1 l2 l3 m1 m2 m3 : ℕ) : ℤ :=
  if G2Num.SixJ.triad l1 l2 l3 then
    ∑ i1 ∈ Finset.range ((l2 + l3 - l1) / 2 + 1), ∑ i2 ∈ Finset.range ((l1 + l3 - l2) / 2 + 1),
      ∑ i3 ∈ Finset.range ((l1 + l2 - l3) / 2 + 1),
        if (i3 + ((l1 + l3 - l2) / 2 - i2), (l1 + l2 - l3) / 2 - i3 + i1, (l2 + l3 - l1) / 2 - i1 + i2) = (m1, m2, m3)
        then ((-1) ^ (i1 + i2 + i3) * (((l2 + l3 - l1) / 2).choose i1 * ((l1 + l3 - l2) / 2).choose i2 *
          ((l1 + l2 - l3) / 2).choose i3 : ℕ) : ℤ)
        else 0
  else 0

/-- the edge weights (-1)^m (l-m)! m! / (l+1)! -/
def edgeW (l m : ℕ) : ℚ := (-1) ^ m * ((l - m).factorial * m.factorial : ℕ) / ((l + 1).factorial : ℕ)

/-- the finite contraction (Ycomb): Σ_μ ι(a-μa, b-μb, c-μc) ι(μa, e-μe, f-μf) ι(d-μd, μb, μf)
ι(μd, μe, μc) Π_e edgeW(l_e, μ_e) -/
def Ycomb (a b c d e f : ℕ) : ℚ :=
  ∑ ma ∈ Finset.range (a + 1), ∑ mb ∈ Finset.range (b + 1), ∑ mc ∈ Finset.range (c + 1),
    ∑ md ∈ Finset.range (d + 1), ∑ me ∈ Finset.range (e + 1), ∑ mf ∈ Finset.range (f + 1),
      ((iotaC a b c (a - ma) (b - mb) (c - mc) * iotaC a e f ma (e - me) (f - mf) * iotaC d b f (d - md) mb mf *
        iotaC d e c md me mc : ℤ) : ℚ) *
      (edgeW a ma * edgeW b mb * edgeW c mc * edgeW d md * edgeW e me * edgeW f mf)

theorem brk_pow (z z' : Fin 2 → ℂ) (n : ℕ) :
    brk z z' ^ n = ∑ i ∈ Finset.range (n + 1), (-1) ^ i * (z 1 * z' 0) ^ i * (z 0 * z' 1) ^ (n - i) * (n.choose i : ℂ) := by
  rw [show brk z z' = -(z 1 * z' 0) + z 0 * z' 1 by unfold brk; ring, add_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [neg_pow]

/-- ι as the triple binomial sum, each term a monomial -/
theorem iotaB_eq_isum (l1 l2 l3 : ℕ) (h : G2Num.SixJ.triad l1 l2 l3) (z1 z2 z3 : Fin 2 → ℂ) :
    iotaB l1 l2 l3 z1 z2 z3 =
      ∑ i1 ∈ Finset.range ((l2 + l3 - l1) / 2 + 1), ∑ i2 ∈ Finset.range ((l1 + l3 - l2) / 2 + 1),
        ∑ i3 ∈ Finset.range ((l1 + l2 - l3) / 2 + 1),
          ((((-1) ^ (i1 + i2 + i3) * (((l2 + l3 - l1) / 2).choose i1 * ((l1 + l3 - l2) / 2).choose i2 *
            ((l1 + l2 - l3) / 2).choose i3 : ℕ) : ℤ) : ℂ) *
          (mono l1 (i3 + ((l1 + l3 - l2) / 2 - i2)) z1 * mono l2 ((l1 + l2 - l3) / 2 - i3 + i1) z2 *
            mono l3 ((l2 + l3 - l1) / 2 - i1 + i2) z3)) := by
  obtain ⟨hp, h1, h2, h3⟩ := h
  rw [show iotaB l1 l2 l3 z1 z2 z3 = brk z2 z3 ^ ((l2 + l3 - l1) / 2) * brk z3 z1 ^ ((l1 + l3 - l2) / 2) *
    brk z1 z2 ^ ((l1 + l2 - l3) / 2) by unfold iotaB; ring, brk_pow, brk_pow, brk_pow, sum_mul3]
  refine Finset.sum_congr rfl fun i1 hi1 => Finset.sum_congr rfl fun i2 hi2 => Finset.sum_congr rfl fun i3 hi3 => ?_
  have hi1' := Finset.mem_range.mp hi1
  have hi2' := Finset.mem_range.mp hi2
  have hi3' := Finset.mem_range.mp hi3
  have e1 : l1 - (i3 + ((l1 + l3 - l2) / 2 - i2)) = ((l1 + l2 - l3) / 2 - i3) + i2 := by omega
  have e2 : l2 - ((l1 + l2 - l3) / 2 - i3 + i1) = i3 + ((l2 + l3 - l1) / 2 - i1) := by omega
  have e3 : l3 - ((l2 + l3 - l1) / 2 - i1 + i2) = i1 + ((l1 + l3 - l2) / 2 - i2) := by omega
  simp only [mono]
  rw [e1, e2, e3]
  push_cast
  simp only [mul_pow, pow_add]
  ring

/-- ★ on triads, ι = Σ_m iotaC(m) Π_k z_k₀^(l_k-m_k) z_k₁^(m_k) -/
theorem iotaB_expand (l1 l2 l3 : ℕ) (h : G2Num.SixJ.triad l1 l2 l3) (z1 z2 z3 : Fin 2 → ℂ) :
    iotaB l1 l2 l3 z1 z2 z3 = ∑ t ∈ box3 l1 l2 l3,
      (iotaC l1 l2 l3 t.1 t.2.1 t.2.2 : ℂ) * (mono l1 t.1 z1 * mono l2 t.2.1 z2 * mono l3 t.2.2 z3) := by
  rw [iotaB_eq_isum l1 l2 l3 h]
  have h' := h
  obtain ⟨hp, h1, h2, h3⟩ := h'
  simp only [iotaC, if_pos h, Prod.mk.eta, Int.cast_sum, Int.cast_ite, Int.cast_zero, Finset.sum_mul, ite_mul,
    zero_mul]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i1 hi1 => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i2 hi2 => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i3 hi3 => ?_
  have hi1' := Finset.mem_range.mp hi1
  have hi2' := Finset.mem_range.mp hi2
  have hi3' := Finset.mem_range.mp hi3
  have hmem : (i3 + ((l1 + l3 - l2) / 2 - i2), (l1 + l2 - l3) / 2 - i3 + i1, (l2 + l3 - l1) / 2 - i1 + i2) ∈
      box3 l1 l2 l3 := by
    simp only [box3, Finset.mem_product, Finset.mem_range]
    omega
  rw [Finset.sum_ite_eq, if_pos hmem]

/-! ### The twelve-index expansion of Yfun -/

/-- the twelve indices: one triple per vertex (vertex 0 (a b c), 1 (a e f), 2 (d b f), 3 (d e c)) -/
abbrev Idx := (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)

def Bbox (a b c d e f : ℕ) : Finset Idx := box3 a b c ×ˢ (box3 a e f ×ˢ (box3 d b f ×ˢ box3 d e c))

/-- the product of the four vertex coefficients -/
def Kc (a b c d e f : ℕ) (T : Idx) : ℤ :=
  iotaC a b c T.1.1 T.1.2.1 T.1.2.2 * iotaC a e f T.2.1.1 T.2.1.2.1 T.2.1.2.2 *
    iotaC d b f T.2.2.1.1 T.2.2.1.2.1 T.2.2.1.2.2 * iotaC d e c T.2.2.2.1 T.2.2.2.2.1 T.2.2.2.2.2

/-- one edge: the monomial of the j-end (spin w) times that of the i-end (spin (rJ w)) -/
def edgeFun (l mj mi : ℕ) (x : Sph 4) : ℂ := mono l mj (spin x) * mono l mi (spin (rJ x))

/-- the six edge functions of a twelve-index term; edges a..f = coordinates 0..5 -/
def phiT (a b c d e f : ℕ) (T : Idx) : Fin 6 → Sph 4 → ℂ :=
  ![edgeFun a T.2.1.1 T.1.1, edgeFun b T.2.2.1.2.1 T.1.2.1, edgeFun c T.2.2.2.2.2 T.1.2.2,
    edgeFun d T.2.2.2.1 T.2.2.1.1, edgeFun e T.2.2.2.2.1 T.2.1.2.1, edgeFun f T.2.2.1.2.2 T.2.1.2.2]

theorem Yfun_expand (a b c d e f : ℕ) (h0 : G2Num.SixJ.triad a b c) (h1 : G2Num.SixJ.triad a e f)
    (h2 : G2Num.SixJ.triad d b f) (h3 : G2Num.SixJ.triad d e c) (w : Fin 6 → Sph 4) :
    Yfun a b c d e f w = ∑ T ∈ Bbox a b c d e f, (Kc a b c d e f T : ℂ) * ∏ i, phiT a b c d e f T i (w i) := by
  rw [Yfun, iotaB_expand a b c h0, iotaB_expand a e f h1, iotaB_expand d b f h2, iotaB_expand d e c h3, sum_mul4]
  simp only [Bbox, Finset.sum_product]
  refine Finset.sum_congr rfl fun t0 _ => Finset.sum_congr rfl fun t1 _ => Finset.sum_congr rfl fun t2 _ =>
    Finset.sum_congr rfl fun t3 _ => ?_
  simp only [Kc, phiT, edgeFun, Fin.prod_univ_six, Matrix.cons_val, Int.cast_mul]
  ring

/-! ### The edge integrals -/

theorem edgeFun_eq (l mj mi : ℕ) (x : Sph 4) :
    edgeFun l mj mi x = (-1 : ℂ) ^ mj * momF (l - mj) mi (l - mi) mj x := by
  rw [edgeFun, mono, mono, spin_rJ]
  simp only [spin, momF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val]
  rw [neg_pow]
  ring

theorem continuous_edgeFun (l mj mi : ℕ) : Continuous (edgeFun l mj mi) := by
  rw [show edgeFun l mj mi = fun x => (-1 : ℂ) ^ mj * momF (l - mj) mi (l - mi) mj x from
    funext (edgeFun_eq l mj mi)]
  exact continuous_const.mul (continuous_momF _ _ _ _)

/-- the value of one edge integral -/
def Em (l mj mi : ℕ) : ℂ := if mi = l - mj then (edgeW l mj : ℂ) else 0

theorem integral_edgeFun (l mj mi : ℕ) (hj : mj ≤ l) (hi : mi ≤ l) :
    ∫ x, edgeFun l mj mi x ∂(omega 4) = Em l mj mi := by
  simp only [edgeFun_eq]
  rw [integral_const_mul, integral_momF]
  unfold Em edgeW
  by_cases h : mi = l - mj
  · rw [if_pos ⟨by omega, by omega⟩, if_pos h]
    subst h
    rw [show l - (l - mj) = mj by omega, show l - mj + mj + 1 = l + 1 by omega]
    push_cast
    ring
  · rw [if_neg (fun h' => h (by omega)), if_neg h, mul_zero]

theorem continuous_phiT (a b c d e f : ℕ) (T : Idx) (i : Fin 6) : Continuous (phiT a b c d e f T i) := by
  fin_cases i <;> exact continuous_edgeFun _ _ _

theorem Yint_expand (a b c d e f : ℕ) (h0 : G2Num.SixJ.triad a b c) (h1 : G2Num.SixJ.triad a e f)
    (h2 : G2Num.SixJ.triad d b f) (h3 : G2Num.SixJ.triad d e c) :
    Yint a b c d e f = ∑ T ∈ Bbox a b c d e f, (Kc a b c d e f T : ℂ) * ∏ i, ∫ x, phiT a b c d e f T i x ∂(omega 4) := by
  have h4 := omega_isProbabilityMeasure 4 (by norm_num)
  rw [Yint, show (∫ w, Yfun a b c d e f w ∂(Measure.pi fun _ : Fin 6 => omega 4)) =
      ∫ w, ∑ T ∈ Bbox a b c d e f, (Kc a b c d e f T : ℂ) * ∏ i, phiT a b c d e f T i (w i)
        ∂(Measure.pi fun _ : Fin 6 => omega 4) from
      integral_congr_ae (Eventually.of_forall fun w => Yfun_expand a b c d e f h0 h1 h2 h3 w)]
  rw [integral_finsetSum
    (f := fun (T : Idx) (w : Fin 6 → Sph 4) => (Kc a b c d e f T : ℂ) * ∏ i, phiT a b c d e f T i (w i)) _
    (fun T _ => integrable_of_continuous_compactC _ (continuous_const.mul
      (continuous_finsetProd _ fun i _ => (continuous_phiT a b c d e f T i).comp' (continuous_apply i))))]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [integral_const_mul, integral_fintype_prod_eq_prod (ι := Fin 6) (E := fun _ => Sph 4)
    (μ := fun _ : Fin 6 => omega 4) (phiT a b c d e f T)]

/-- a twelve-index term after the edge integrals -/
def Gc (a b c d e f : ℕ) (T : Idx) : ℂ :=
  (Kc a b c d e f T : ℂ) * (Em a T.2.1.1 T.1.1 * Em b T.2.2.1.2.1 T.1.2.1 * Em c T.2.2.2.2.2 T.1.2.2 *
    Em d T.2.2.2.1 T.2.2.1.1 * Em e T.2.2.2.2.1 T.2.1.2.1 * Em f T.2.2.1.2.2 T.2.1.2.2)

theorem prod_int_phiT (a b c d e f : ℕ) (T : Idx) (hT : T ∈ Bbox a b c d e f) :
    ∏ i, ∫ x, phiT a b c d e f T i x ∂(omega 4) =
      Em a T.2.1.1 T.1.1 * Em b T.2.2.1.2.1 T.1.2.1 * Em c T.2.2.2.2.2 T.1.2.2 * Em d T.2.2.2.1 T.2.2.1.1 *
        Em e T.2.2.2.2.1 T.2.1.2.1 * Em f T.2.2.1.2.2 T.2.1.2.2 := by
  obtain ⟨⟨x0, y0, z0⟩, ⟨x1, y1, z1⟩, ⟨x2, y2, z2⟩, ⟨x3, y3, z3⟩⟩ := T
  simp only [Bbox, box3, Finset.mem_product, Finset.mem_range] at hT
  simp only [Fin.prod_univ_six, phiT, Matrix.cons_val]
  rw [integral_edgeFun a x1 x0 (by omega) (by omega), integral_edgeFun b y2 y0 (by omega) (by omega),
    integral_edgeFun c z3 z0 (by omega) (by omega), integral_edgeFun d x3 x2 (by omega) (by omega),
    integral_edgeFun e y3 y1 (by omega) (by omega), integral_edgeFun f z2 z1 (by omega) (by omega)]

theorem Yint_eq_sum_Gc (a b c d e f : ℕ) (h0 : G2Num.SixJ.triad a b c) (h1 : G2Num.SixJ.triad a e f)
    (h2 : G2Num.SixJ.triad d b f) (h3 : G2Num.SixJ.triad d e c) :
    Yint a b c d e f = ∑ T ∈ Bbox a b c d e f, Gc a b c d e f T := by
  rw [Yint_expand a b c d e f h0 h1 h2 h3]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [prod_int_phiT a b c d e f T hT, Gc]

/-! ### The collapse to six indices -/

def B6 (a b c d e f : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  Finset.range (a + 1) ×ˢ (Finset.range (b + 1) ×ˢ (Finset.range (c + 1) ×ˢ (Finset.range (d + 1) ×ˢ
    (Finset.range (e + 1) ×ˢ Finset.range (f + 1)))))

def ycTerm (a b c d e f : ℕ) (μ : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℚ :=
  ((iotaC a b c (a - μ.1) (b - μ.2.1) (c - μ.2.2.1) * iotaC a e f μ.1 (e - μ.2.2.2.2.1) (f - μ.2.2.2.2.2) *
    iotaC d b f (d - μ.2.2.2.1) μ.2.1 μ.2.2.2.2.2 * iotaC d e c μ.2.2.2.1 μ.2.2.2.2.1 μ.2.2.1 : ℤ) : ℚ) *
  (edgeW a μ.1 * edgeW b μ.2.1 * edgeW c μ.2.2.1 * edgeW d μ.2.2.2.1 * edgeW e μ.2.2.2.2.1 * edgeW f μ.2.2.2.2.2)

theorem Ycomb_eq_sum (a b c d e f : ℕ) : Ycomb a b c d e f = ∑ μ ∈ B6 a b c d e f, ycTerm a b c d e f μ := by
  simp only [Ycomb, B6, Finset.sum_product, ycTerm]

/-- the twelve indices of a six-index term: i-end index = l - (j-end index) -/
def psi (a b c d e f : ℕ) (μ : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : Idx :=
  ((a - μ.1, b - μ.2.1, c - μ.2.2.1), (μ.1, e - μ.2.2.2.2.1, f - μ.2.2.2.2.2), (d - μ.2.2.2.1, μ.2.1, μ.2.2.2.2.2),
    (μ.2.2.2.1, μ.2.2.2.2.1, μ.2.2.1))

theorem Em_cond {l mj mi : ℕ} (h : Em l mj mi ≠ 0) : mi = l - mj := by
  by_contra hc
  unfold Em at h
  exact h (if_neg hc)

theorem ycTerm_eq_Gc (a b c d e f : ℕ) (μ : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :
    ((ycTerm a b c d e f μ : ℚ) : ℂ) = Gc a b c d e f (psi a b c d e f μ) := by
  obtain ⟨ma, mb, mc, md, me, mf⟩ := μ
  simp only [ycTerm, Gc, Kc, psi, Em, eq_self_iff_true, ↓reduceIte]
  push_cast
  ring

theorem sum_Gc_eq_Ycomb (a b c d e f : ℕ) :
    ∑ T ∈ Bbox a b c d e f, Gc a b c d e f T = (Ycomb a b c d e f : ℂ) := by
  rw [Ycomb_eq_sum, Rat.cast_sum]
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
    simp only [Gc, mul_ne_zero_iff] at hG'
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
    · rw [ycTerm_eq_Gc]
      exact hG
  · rintro ⟨ma, mb, mc, md, me, mf⟩ - -
    exact ycTerm_eq_Gc a b c d e f _

/-- ★ on triads, the holomorphic tetrahedron is the finite contraction -/
theorem Yint_eq_Ycomb (a b c d e f : ℕ) (h0 : G2Num.SixJ.triad a b c) (h1 : G2Num.SixJ.triad a e f)
    (h2 : G2Num.SixJ.triad d b f) (h3 : G2Num.SixJ.triad d e c) : Yint a b c d e f = (Ycomb a b c d e f : ℂ) := by
  rw [Yint_eq_sum_Gc a b c d e f h0 h1 h2 h3, sum_Gc_eq_Ycomb]

theorem Cvert_eq_zero {l1 l2 l3 : ℕ} (h : ¬ G2Num.SixJ.triad l1 l2 l3) : Cvert l1 l2 l3 = 0 := by
  unfold Cvert
  rw [if_neg h]

/-- ★ tet 4 = Π_e (l_e+1)³ Π_v C_v Ycomb², all labels -/
theorem tet4_eq_Ycomb (a b c d e f : ℕ) :
    tet 4 a b c d e f = ((a : ℝ) + 1) ^ 3 * ((b : ℝ) + 1) ^ 3 * ((c : ℝ) + 1) ^ 3 * ((d : ℝ) + 1) ^ 3 *
      ((e : ℝ) + 1) ^ 3 * ((f : ℝ) + 1) ^ 3 *
      ((Cvert a b c * Cvert a e f * Cvert d b f * Cvert d e c * Ycomb a b c d e f ^ 2 : ℚ) : ℝ) := by
  apply Complex.ofReal_injective
  rw [tet4_eq_Yint]
  by_cases h : G2Num.SixJ.triad a b c ∧ G2Num.SixJ.triad a e f ∧ G2Num.SixJ.triad d b f ∧ G2Num.SixJ.triad d e c
  · rw [Yint_eq_Ycomb a b c d e f h.1 h.2.1 h.2.2.1 h.2.2.2, map_ratCast, ← sq]
    push_cast
    ac_rfl
  · have hC : Cvert a b c * Cvert a e f * Cvert d b f * Cvert d e c = 0 := by
      rcases not_and_or.mp h with h' | h'
      · rw [Cvert_eq_zero h']
        ring
      · rcases not_and_or.mp h' with h'' | h''
        · rw [Cvert_eq_zero h'']
          ring
        · rcases not_and_or.mp h'' with h''' | h'''
          · rw [Cvert_eq_zero h''']
            ring
          · rw [Cvert_eq_zero h''']
            ring
    rw [hC]
    simp

end G2S4a
