/-
G2S4a.StripEdges: the edges of P_3 × P_n (`strip n`) are the horizontal edges (τ, c)(τ, c+1) and the vertical edges
(u, j)(u+1, j); the Gibbs weight e^{J Σ_e s_e} of uniform coupling J is the chain integrand of G2S4a.Chain with column
weight e^{J(X+Y)} and bond kernel ∏_τ e^{J σ_τ·σ'_τ} (Section 6.3, the transfer operator).
-/
import G2S4a.Chain
import G2Kernel.NamedStrip

noncomputable section
open MeasureTheory Filter Topology

namespace G2S4a

open G2Kernel

/-! ### The edges -/

/-- the horizontal edge of row τ between columns c and c+1 (a loop, not an edge, if c is the last column) -/
def horE (n : ℕ) (τ : Fin 3) (c : Fin n) : Sym2 (Fin 3 × Fin n) :=
  if h : c.val + 1 < n then s((τ, c), (τ, ⟨c.val + 1, h⟩)) else s((τ, c), (τ, c))

/-- the vertical edge of column j between rows u and u+1 (u = 0: top–middle, u = 1: middle–bottom) -/
def verE (n : ℕ) (u : Fin 2) (j : Fin n) : Sym2 (Fin 3 × Fin n) := s((u.castSucc, j), (u.succ, j))

theorem verE_zero (n : ℕ) (j : Fin n) : verE n 0 j = vUp j := rfl
theorem verE_one (n : ℕ) (j : Fin n) : verE n 1 j = vDown j := rfl

/-- the cuts: columns c with c + 1 < n -/
def horSet (n : ℕ) : Finset (Fin 3 × Fin n) := Finset.univ.filter fun p => p.2.val + 1 < n

theorem strip_adj_iff {n : ℕ} (p q : Fin 3 × Fin n) :
    (strip n).Adj p q ↔ p ≠ q ∧
      (((p.1 = q.1 ∧ p.2.val + 1 = q.2.val) ∨ (p.2 = q.2 ∧ p.1.val + 1 = q.1.val)) ∨
        ((q.1 = p.1 ∧ q.2.val + 1 = p.2.val) ∨ (q.2 = p.2 ∧ q.1.val + 1 = p.1.val))) :=
  SimpleGraph.fromRel_adj _ p q

theorem horE_mem (n : ℕ) (p : Fin 3 × Fin n) (hp : p.2.val + 1 < n) : horE n p.1 p.2 ∈ (strip n).edgeSet := by
  rw [horE, dif_pos hp, SimpleGraph.mem_edgeSet, strip_adj_iff]
  refine ⟨?_, Or.inl (Or.inl ⟨rfl, rfl⟩)⟩
  intro h
  have := congrArg (fun r : Fin 3 × Fin n => r.2.val) h
  simp at this

theorem verE_mem (n : ℕ) (q : Fin 2 × Fin n) : verE n q.1 q.2 ∈ (strip n).edgeSet := by
  rw [verE, SimpleGraph.mem_edgeSet, strip_adj_iff]
  refine ⟨?_, Or.inl (Or.inr ⟨rfl, by simp [Fin.val_succ]⟩)⟩
  intro h
  have := congrArg (fun r : Fin 3 × Fin n => r.1.val) h
  simp [Fin.val_succ] at this

theorem strip_edge_cases {n : ℕ} {e : Sym2 (Fin 3 × Fin n)} (he : e ∈ (strip n).edgeSet) :
    (∃ p ∈ horSet n, e = horE n p.1 p.2) ∨ ∃ q : Fin 2 × Fin n, e = verE n q.1 q.2 := by
  induction e using Sym2.ind with
  | h a b =>
  rw [SimpleGraph.mem_edgeSet, strip_adj_iff] at he
  obtain ⟨-, h⟩ := he
  have ha2 := a.2.isLt
  have hb2 := b.2.isLt
  have ha1 := a.1.isLt
  have hb1 := b.1.isLt
  rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · left
    have hlt : a.2.val + 1 < n := by omega
    refine ⟨a, by simp [horSet, hlt], ?_⟩
    rw [horE, dif_pos hlt]
    exact Sym2.eq_iff.mpr (Or.inl ⟨rfl, Prod.ext h1.symm (Fin.ext h2.symm)⟩)
  · right
    have hu : a.1.val < 2 := by omega
    refine ⟨(⟨a.1.val, hu⟩, a.2), ?_⟩
    rw [verE]
    refine Sym2.eq_iff.mpr (Or.inl ⟨Prod.ext (Fin.ext (by simp)) rfl, Prod.ext (Fin.ext ?_) h1.symm⟩)
    simp [Fin.val_succ]
    omega
  · left
    have hlt : b.2.val + 1 < n := by omega
    refine ⟨b, by simp [horSet, hlt], ?_⟩
    rw [horE, dif_pos hlt]
    exact Sym2.eq_iff.mpr (Or.inr ⟨Prod.ext h1.symm (Fin.ext h2.symm), rfl⟩)
  · right
    have hu : b.1.val < 2 := by omega
    refine ⟨(⟨b.1.val, hu⟩, b.2), ?_⟩
    rw [verE]
    refine Sym2.eq_iff.mpr (Or.inr ⟨Prod.ext (Fin.ext ?_) h1.symm, Prod.ext (Fin.ext (by simp)) rfl⟩)
    simp [Fin.val_succ]
    omega

theorem horE_injOn (n : ℕ) : Set.InjOn (fun p : Fin 3 × Fin n => horE n p.1 p.2) (horSet n) := by
  intro p hp q hq hpq
  simp only [horSet, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hp hq
  simp only [horE, dif_pos hp, dif_pos hq] at hpq
  rcases Sym2.eq_iff.mp hpq with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact h1
  · exfalso
    have a := congrArg (fun r : Fin 3 × Fin n => r.2.val) h1
    have b := congrArg (fun r : Fin 3 × Fin n => r.2.val) h2
    simp at a b
    omega

theorem verE_injective (n : ℕ) : Function.Injective (fun q : Fin 2 × Fin n => verE n q.1 q.2) := by
  intro p q hpq
  simp only [verE] at hpq
  rcases Sym2.eq_iff.mp hpq with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact Prod.ext (Fin.castSucc_injective 2 (congrArg (fun r : Fin 3 × Fin n => r.1) h1))
      (congrArg (fun r : Fin 3 × Fin n => r.2) h1)
  · exfalso
    have a := congrArg (fun r : Fin 3 × Fin n => r.1.val) h1
    have b := congrArg (fun r : Fin 3 × Fin n => r.1.val) h2
    simp [Fin.val_succ] at a b
    omega

theorem horE_ne_verE {n : ℕ} (p : Fin 3 × Fin n) (hp : p.2.val + 1 < n) (q : Fin 2 × Fin n) :
    horE n p.1 p.2 ≠ verE n q.1 q.2 := by
  rw [horE, dif_pos hp, verE]
  intro h
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have a := congrArg (fun r : Fin 3 × Fin n => r.1.val) h1
    have b := congrArg (fun r : Fin 3 × Fin n => r.1.val) h2
    simp [Fin.val_succ] at a b
    omega
  · have a := congrArg (fun r : Fin 3 × Fin n => r.1.val) h1
    have b := congrArg (fun r : Fin 3 × Fin n => r.1.val) h2
    simp [Fin.val_succ] at a b
    omega

theorem strip_edgeFinset (n : ℕ) :
    (strip n).edgeFinset = (horSet n).image (fun p => horE n p.1 p.2) ∪
      (Finset.univ : Finset (Fin 2 × Fin n)).image (fun q => verE n q.1 q.2) := by
  ext e
  simp only [SimpleGraph.mem_edgeFinset, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro he
    rcases strip_edge_cases he with ⟨p, hp, rfl⟩ | ⟨q, rfl⟩
    · exact Or.inl ⟨p, hp, rfl⟩
    · exact Or.inr ⟨q, rfl⟩
  · rintro (⟨p, hp, rfl⟩ | ⟨q, rfl⟩)
    · exact horE_mem n p (by simpa [horSet] using hp)
    · exact verE_mem n q

theorem sum_edgeFinset_strip {n : ℕ} (f : Sym2 (Fin 3 × Fin n) → ℝ) :
    ∑ e ∈ (strip n).edgeFinset, f e =
      ∑ p ∈ horSet n, f (horE n p.1 p.2) + ∑ q : Fin 2 × Fin n, f (verE n q.1 q.2) := by
  rw [strip_edgeFinset, Finset.sum_union, Finset.sum_image (horE_injOn n), Finset.sum_image]
  · intro p _ q _ h
    exact verE_injective n h
  · rw [Finset.disjoint_left]
    intro e he he'
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at he he'
    obtain ⟨p, hp, rfl⟩ := he
    obtain ⟨q, hq⟩ := he'
    exact horE_ne_verE p (by simpa [horSet] using hp) q hq.symm

/-! ### The Gibbs weight as a chain integrand -/

theorem continuous_dot2 {N : ℕ} : Continuous fun p : Sph N × Sph N => dot p.1 p.2 := by
  unfold dot
  exact (continuous_subtype_val.comp continuous_fst).inner (continuous_subtype_val.comp continuous_snd)

/-- X = σ_T · σ_M -/
def Xf {N : ℕ} (x : Col N) : ℝ := dot (x 0) (x 1)
/-- Y = σ_M · σ_B -/
def Yf {N : ℕ} (x : Col N) : ℝ := dot (x 1) (x 2)

theorem continuous_Xf {N : ℕ} : Continuous (Xf : Col N → ℝ) := by
  unfold Xf dot
  exact (continuous_subtype_val.comp (continuous_apply 0)).inner (continuous_subtype_val.comp (continuous_apply 1))
theorem continuous_Yf {N : ℕ} : Continuous (Yf : Col N → ℝ) := by
  unfold Yf dot
  exact (continuous_subtype_val.comp (continuous_apply 1)).inner (continuous_subtype_val.comp (continuous_apply 2))

/-- the column weight e^{J(X+Y)} -/
def vJ (N : ℕ) (J : ℝ) : C(Col N, ℝ) :=
  ⟨fun x => Real.exp (J * (Xf x + Yf x)),
    Real.continuous_exp.comp (continuous_const.mul (continuous_Xf.add continuous_Yf))⟩

/-- the row factor e^{J σ·σ'} of a horizontal bond -/
def rowExp {N : ℕ} (J : ℝ) (τ : Fin 3) (p : Col N × Col N) : ℝ := Real.exp (J * dot (p.1 τ) (p.2 τ))

theorem continuous_rowDot {N : ℕ} (τ : Fin 3) : Continuous fun p : Col N × Col N => dot (p.1 τ) (p.2 τ) := by
  unfold dot
  exact (continuous_subtype_val.comp ((continuous_apply τ).comp continuous_fst)).inner
    (continuous_subtype_val.comp ((continuous_apply τ).comp continuous_snd))

/-- the bond kernel K(x, y) = ∏_τ e^{J x_τ · y_τ} of the three horizontal bonds between two columns -/
def κJ (N : ℕ) (J : ℝ) : C(Col N × Col N, ℝ) :=
  ⟨fun p => ∏ τ : Fin 3, rowExp J τ p, continuous_finset_prod _ fun τ _ =>
    Real.continuous_exp.comp (continuous_const.mul (continuous_rowDot τ))⟩

theorem bond_horE {N n : ℕ} (σ : Config N (Fin 3 × Fin n)) (τ : Fin 3) (c : Fin n) (h : c.val + 1 < n) :
    bond (horE n τ c) σ = dot (σ (τ, c)) (σ (τ, ⟨c.val + 1, h⟩)) := by
  rw [horE, dif_pos h]
  rfl

theorem bond_verE0 {N n : ℕ} (σ : Config N (Fin 3 × Fin n)) (j : Fin n) : bond (verE n 0 j) σ = Xf (colOf σ j) := rfl
theorem bond_verE1 {N n : ℕ} (σ : Config N (Fin 3 × Fin n)) (j : Fin n) : bond (verE n 1 j) σ = Yf (colOf σ j) := rfl

theorem sum_horSet {n : ℕ} (f : Fin 3 × Fin n → ℝ) :
    ∑ p ∈ horSet n, f p = ∑ c : Fin n, if c.val + 1 < n then ∑ τ : Fin 3, f (τ, c) else 0 := by
  rw [horSet, Finset.sum_filter, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs with h <;> simp [h]

/-- **the Gibbs weight of uniform coupling J on P_3 × P_n is the chain integrand** -/
theorem exp_energy_eq_chainF {N n : ℕ} (J : ℝ) (σ : Config N (Fin 3 × Fin n)) :
    Real.exp (energy (strip n) (uniform J) σ) = chainF (fun _ => vJ N J) (fun _ => κJ N J) σ := by
  have hV : Real.exp (∑ q : Fin 2 × Fin n, J * bond (verE n q.1 q.2) σ) = ∏ c : Fin n, vJ N J (colOf σ c) := by
    rw [Fintype.sum_prod_type_right, Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Fin.sum_univ_two]
    show Real.exp (J * bond (verE n 0 j) σ + J * bond (verE n 1 j) σ) = Real.exp (J * (Xf (colOf σ j) + Yf (colOf σ j)))
    rw [bond_verE0, bond_verE1]
    ring_nf
  have hH : Real.exp (∑ p ∈ horSet n, J * bond (horE n p.1 p.2) σ) =
      ∏ c : Fin n, bondF (fun _ => κJ N J) σ c := by
    rw [sum_horSet, Real.exp_sum]
    refine Finset.prod_congr rfl fun c _ => ?_
    unfold bondF
    by_cases h : c.val + 1 < n
    · rw [if_pos h, dif_pos h]
      show Real.exp (∑ τ : Fin 3, J * bond (horE n τ c) σ) =
        ∏ τ : Fin 3, rowExp J τ (colOf σ c, colOf σ ⟨c.val + 1, h⟩)
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun τ _ => ?_
      rw [bond_horE σ τ c h]
      rfl
    · rw [if_neg h, dif_neg h, Real.exp_zero]
  unfold energy uniform
  rw [sum_edgeFinset_strip, Real.exp_add, hH, hV]
  unfold chainF
  show _ = (∏ c : Fin n, vJ N J (colOf σ c)) * ∏ c : Fin n, bondF (fun _ => κJ N J) σ c
  ring

/-! ### Insertions -/

theorem chainF_update_w {N n : ℕ} (w : ℕ → C(Col N, ℝ)) (κ : ℕ → C(Col N × Col N, ℝ))
    (σ : Config N (Fin 3 × Fin n)) (j : Fin n) (m : C(Col N, ℝ)) :
    chainF (Function.update w j.val (w j.val * m)) κ σ = chainF w κ σ * m (colOf σ j) := by
  unfold chainF
  have h : ∏ c : Fin n, (Function.update w j.val (w j.val * m)) c (colOf σ c) =
      (∏ c : Fin n, w c (colOf σ c)) * m (colOf σ j) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase Finset.univ (fun c : Fin n => w c (colOf σ c)) (Finset.mem_univ j)]
    rw [Function.update_self, ContinuousMap.mul_apply]
    have h2 : ∏ c ∈ Finset.univ.erase j, (Function.update w j.val (w j.val * m)) c (colOf σ c) =
        ∏ c ∈ Finset.univ.erase j, w c (colOf σ c) := by
      refine Finset.prod_congr rfl fun c hc => ?_
      have hcj : (c : ℕ) ≠ j := fun h => (Finset.ne_of_mem_erase hc) (Fin.ext h)
      rw [Function.update_of_ne hcj]
    rw [h2]
    ring
  rw [h]
  ring

theorem chainF_update_κ {N n : ℕ} (w : ℕ → C(Col N, ℝ)) (κ : ℕ → C(Col N × Col N, ℝ))
    (σ : Config N (Fin 3 × Fin n)) (c : Fin n) (hc : c.val + 1 < n) (q : C(Col N × Col N, ℝ)) :
    chainF w (Function.update κ c.val (κ c.val * q)) σ =
      chainF w κ σ * q (colOf σ c, colOf σ ⟨c.val + 1, hc⟩) := by
  unfold chainF
  have h : ∏ d : Fin n, bondF (Function.update κ c.val (κ c.val * q)) σ d =
      (∏ d : Fin n, bondF κ σ d) * q (colOf σ c, colOf σ ⟨c.val + 1, hc⟩) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ c),
      ← Finset.mul_prod_erase Finset.univ (fun d : Fin n => bondF κ σ d) (Finset.mem_univ c)]
    have h1 : bondF (Function.update κ c.val (κ c.val * q)) σ c =
        bondF κ σ c * q (colOf σ c, colOf σ ⟨c.val + 1, hc⟩) := by
      unfold bondF
      rw [dif_pos hc, dif_pos hc, Function.update_self, ContinuousMap.mul_apply]
    have h2 : ∏ d ∈ Finset.univ.erase c, bondF (Function.update κ c.val (κ c.val * q)) σ d =
        ∏ d ∈ Finset.univ.erase c, bondF κ σ d := by
      refine Finset.prod_congr rfl fun d hd => ?_
      have hdc : (d : ℕ) ≠ c := fun h => (Finset.ne_of_mem_erase hd) (Fin.ext h)
      unfold bondF
      split_ifs <;> simp [Function.update_of_ne hdc]
    rw [h1, h2]
    ring
  rw [h]
  ring

end G2S4a
