/-
G2S4a.Chain: the column structure of P_3 × P_n and the chain integral (the transfer-matrix bridge of Section 6.3).
A configuration of P_3 × P_n is split column by column. For column weights w c and bond kernels κ c (continuous),
  ∫ ∏_{c ≤ n} w_c(col_c σ) ∏_{c < n} κ_c(col_c σ, col_{c+1} σ) g(col_n σ) d(ω^{⊗3(n+1)}) = ∫ ℓ_n g dω^{⊗3},
with ℓ_0 = w_0 and ℓ_{c+1}(y) = w_{c+1}(y) ∫ ℓ_c(x) κ_c(x, y) dω^{⊗3}(x).
-/
import G2S4a.Jentzsch
import G2Kernel.Proofs.LabelCovProof

noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace G2S4a

open G2Kernel

/-- ω is a finite measure for every N (a probability measure for N ≥ 1, zero for N = 0) -/
instance omega_isFinite (N : ℕ) : IsFiniteMeasure (omega N) := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h
    rw [omega_zero]
    infer_instance
  · haveI := omega_isProbabilityMeasure N h
    infer_instance

/-- a column (σ_T, σ_M, σ_B): index 0 = top row, 1 = middle, 2 = bottom -/
abbrev Col (N : ℕ) := Fin 3 → Sph N

/-- ω^{⊗3} -/
abbrev mu3 (N : ℕ) : Measure (Col N) := freeMeasure N (Fin 3)

instance freeMeasure_isFinite (N : ℕ) (V : Type*) [Fintype V] : IsFiniteMeasure (freeMeasure N V) := by
  unfold freeMeasure
  infer_instance

instance mu3_isFinite (N : ℕ) : IsFiniteMeasure (mu3 N) := freeMeasure_isFinite N (Fin 3)

/-- the column c of a configuration of P_3 × P_n -/
def colOf {N n : ℕ} (σ : Config N (Fin 3 × Fin n)) (c : Fin n) : Col N := fun τ => σ (τ, c)

/-- the bond factor between columns c and c+1 (1 at the last column) -/
def bondF {N n : ℕ} (κ : ℕ → C(Col N × Col N, ℝ)) (σ : Config N (Fin 3 × Fin n)) (c : Fin n) : ℝ :=
  if h : c.val + 1 < n then κ c (colOf σ c, colOf σ ⟨c.val + 1, h⟩) else 1

/-- the chain integrand ∏_c w_c(col_c σ) ∏_c κ_c(col_c σ, col_{c+1} σ) -/
def chainF {N n : ℕ} (w : ℕ → C(Col N, ℝ)) (κ : ℕ → C(Col N × Col N, ℝ)) (σ : Config N (Fin 3 × Fin n)) : ℝ :=
  (∏ c : Fin n, w c (colOf σ c)) * ∏ c : Fin n, bondF κ σ c

/-- the left vectors: ℓ_0 = w_0, ℓ_{c+1} = w_{c+1} · ∫ ℓ_c(x) κ_c(x, ·) dω^{⊗3}(x) -/
def lvec {N : ℕ} (w : ℕ → C(Col N, ℝ)) (κ : ℕ → C(Col N × Col N, ℝ)) : ℕ → C(Col N, ℝ)
  | 0 => w 0
  | c + 1 => w (c + 1) * kint (mu3 N) (kswap (κ c)) (toL2 (mu3 N) (lvec w κ c))

theorem lvec_succ_apply {N : ℕ} (w : ℕ → C(Col N, ℝ)) (κ : ℕ → C(Col N × Col N, ℝ)) (c : ℕ) (y : Col N) :
    lvec w κ (c + 1) y = w (c + 1) y * ∫ x, lvec w κ c x * κ c (x, y) ∂(mu3 N) := by
  show w (c + 1) y * kint (mu3 N) (kswap (κ c)) (toL2 (mu3 N) (lvec w κ c)) y = _
  rw [kint_apply]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [toL2_ae (mu3 N) (lvec w κ c)] with x hx
  rw [hx, kswap_apply]
  ring

/-! ### Splitting off the last column -/

/-- (Fin 3 × Fin n) ⊕ Fin 3 ≃ Fin 3 × Fin (n+1): the last column is the summand Fin 3 -/
def lastSplit (n : ℕ) : (Fin 3 × Fin n) ⊕ Fin 3 ≃ Fin 3 × Fin (n + 1) where
  toFun := Sum.elim (fun p => (p.1, p.2.castSucc)) (fun τ => (τ, Fin.last n))
  invFun p := if h : p.2.val < n then Sum.inl (p.1, ⟨p.2.val, h⟩) else Sum.inr p.1
  left_inv := by
    rintro (⟨τ, c⟩ | τ)
    · simp [c.isLt]
    · simp
  right_inv := by
    rintro ⟨τ, c⟩
    by_cases h : c.val < n
    · simp [h]
    · have hc : c = Fin.last n := Fin.ext (by have := c.isLt; simp; omega)
      simp [h, hc]

/-- the measurable equivalence Config (n+1 columns) ≃ Config (n columns) × Col -/
def splitEquiv (N n : ℕ) : Config N (Fin 3 × Fin (n + 1)) ≃ᵐ Config N (Fin 3 × Fin n) × Col N :=
  (MeasurableEquiv.piCongrLeft (fun _ => Sph N) (lastSplit n)).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ => Sph N))

theorem splitEquiv_symm_apply_lt {N n : ℕ} (σ' : Config N (Fin 3 × Fin n)) (y : Col N) (τ : Fin 3) (c : Fin n) :
    (splitEquiv N n).symm (σ', y) (τ, c.castSucc) = σ' (τ, c) := by
  show (MeasurableEquiv.piCongrLeft (fun _ => Sph N) (lastSplit n))
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ => Sph N)).symm (σ', y)) ((lastSplit n) (Sum.inl (τ, c))) = _
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

theorem splitEquiv_symm_apply_last {N n : ℕ} (σ' : Config N (Fin 3 × Fin n)) (y : Col N) (τ : Fin 3) :
    (splitEquiv N n).symm (σ', y) (τ, Fin.last n) = y τ := by
  show (MeasurableEquiv.piCongrLeft (fun _ => Sph N) (lastSplit n))
      ((MeasurableEquiv.sumPiEquivProdPi (fun _ => Sph N)).symm (σ', y)) ((lastSplit n) (Sum.inr τ)) = _
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

theorem measurePreserving_splitEquiv_symm (N n : ℕ) :
    MeasurePreserving (splitEquiv N n).symm ((freeMeasure N (Fin 3 × Fin n)).prod (mu3 N))
      (freeMeasure N (Fin 3 × Fin (n + 1))) := by
  have h1 := measurePreserving_sumPiEquivProdPi_symm (μ := fun _ : (Fin 3 × Fin n) ⊕ Fin 3 => omega N)
  have h2 := measurePreserving_piCongrLeft (fun _ : Fin 3 × Fin (n + 1) => omega N) (lastSplit n)
  exact h2.comp h1

/-! ### The chain integral -/

theorem continuous_colOf {N n : ℕ} (c : Fin n) : Continuous fun σ : Config N (Fin 3 × Fin n) => colOf σ c :=
  continuous_pi fun τ => continuous_apply (τ, c)

theorem continuous_chainF {N n : ℕ} (w : ℕ → C(Col N, ℝ)) (κ : ℕ → C(Col N × Col N, ℝ)) :
    Continuous fun σ : Config N (Fin 3 × Fin n) => chainF w κ σ := by
  unfold chainF
  refine Continuous.mul (continuous_finset_prod _ fun c _ => (w c).continuous.comp (continuous_colOf c))
    (continuous_finset_prod _ fun c _ => ?_)
  unfold bondF
  by_cases h : c.val + 1 < n
  · simp only [dif_pos h]
    exact (κ c).continuous.comp ((continuous_colOf c).prodMk (continuous_colOf ⟨c.val + 1, h⟩))
  · simp only [dif_neg h]
    exact continuous_const

theorem integrable_of_continuous_compact {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] (ν : Measure Y) [IsFiniteMeasure ν] {f : Y → ℝ} (hf : Continuous f) :
    Integrable f ν :=
  hf.integrable_of_hasCompactSupport (isCompact_univ.of_isClosed_subset (isClosed_tsupport f) (Set.subset_univ _))

theorem colOf_split_lt {N n : ℕ} (σ' : Config N (Fin 3 × Fin n)) (y : Col N) (c : Fin n) :
    colOf ((splitEquiv N n).symm (σ', y)) c.castSucc = colOf σ' c := by
  funext τ
  exact splitEquiv_symm_apply_lt σ' y τ c

theorem colOf_split_last {N n : ℕ} (σ' : Config N (Fin 3 × Fin n)) (y : Col N) :
    colOf ((splitEquiv N n).symm (σ', y)) (Fin.last n) = y := by
  funext τ
  exact splitEquiv_symm_apply_last σ' y τ

theorem chainF_split {N : ℕ} (w : ℕ → C(Col N, ℝ)) (κ : ℕ → C(Col N × Col N, ℝ)) (n : ℕ)
    (σ' : Config N (Fin 3 × Fin (n + 1))) (y : Col N) :
    chainF w κ ((splitEquiv N (n + 1)).symm (σ', y)) =
      chainF w κ σ' * κ n (colOf σ' (Fin.last n), y) * w (n + 1) y := by
  set σ := (splitEquiv N (n + 1)).symm (σ', y)
  unfold chainF
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc (fun c => bondF κ σ c)]
  have hw : ∀ c : Fin (n + 1), w c.castSucc (colOf σ c.castSucc) = w c (colOf σ' c) := by
    intro c
    rw [colOf_split_lt]
    rfl
  have hlast : colOf σ (Fin.last (n + 1)) = y := colOf_split_last σ' y
  have hbl : bondF κ σ (Fin.last (n + 1)) = 1 := by
    unfold bondF
    rw [dif_neg (by simp)]
  -- the bonds: those inside the first n+1 columns, and the bond from column n to the new column
  have hb : ∏ c : Fin (n + 1), bondF κ σ c.castSucc =
      (∏ c : Fin (n + 1), bondF κ σ' c) * κ n (colOf σ' (Fin.last n), y) := by
    rw [Fin.prod_univ_castSucc (fun c => bondF κ σ c.castSucc), Fin.prod_univ_castSucc (fun c => bondF κ σ' c)]
    have h1 : ∀ c : Fin n, bondF κ σ c.castSucc.castSucc = bondF κ σ' c.castSucc := by
      intro c
      unfold bondF
      have hc1 : (c.castSucc.castSucc : Fin (n + 2)).val + 1 < n + 2 := by
        have := c.isLt; simp only [Fin.coe_castSucc]; omega
      have hc2 : (c.castSucc : Fin (n + 1)).val + 1 < n + 1 := by simp
      rw [dif_pos hc1, dif_pos hc2, colOf_split_lt]
      congr 2
      have : (⟨(c.castSucc.castSucc : Fin (n + 2)).val + 1, hc1⟩ : Fin (n + 2)) =
          (⟨(c.castSucc : Fin (n + 1)).val + 1, hc2⟩ : Fin (n + 1)).castSucc := Fin.ext (by simp)
      rw [this, colOf_split_lt]
    have h2 : bondF κ σ (Fin.last n).castSucc = κ n (colOf σ' (Fin.last n), y) := by
      unfold bondF
      have hc : ((Fin.last n).castSucc : Fin (n + 2)).val + 1 < n + 2 := by simp
      rw [dif_pos hc, colOf_split_lt]
      have : (⟨((Fin.last n).castSucc : Fin (n + 2)).val + 1, hc⟩ : Fin (n + 2)) = Fin.last (n + 1) :=
        Fin.ext (by simp)
      rw [this, hlast]
      rfl
    have h3 : bondF κ σ' (Fin.last n) = 1 := by
      unfold bondF
      rw [dif_neg (by simp)]
    simp only [h1, h2, h3, mul_one]
  rw [hb, hbl, hlast]
  simp only [hw, mul_one]
  have : ((Fin.last (n + 1) : Fin (n + 2)) : ℕ) = n + 1 := by simp
  rw [this]
  ring

theorem chainF_split' {N : ℕ} (w : ℕ → C(Col N, ℝ)) (κ : ℕ → C(Col N × Col N, ℝ)) (n : ℕ)
    (p : Config N (Fin 3 × Fin (n + 1)) × Col N) :
    chainF w κ ((splitEquiv N (n + 1)).symm p) =
      chainF w κ p.1 * κ n (colOf p.1 (Fin.last n), p.2) * w (n + 1) p.2 := by
  obtain ⟨σ', y⟩ := p
  exact chainF_split w κ n σ' y

theorem colOf_split_last' {N n : ℕ} (p : Config N (Fin 3 × Fin n) × Col N) :
    colOf ((splitEquiv N n).symm p) (Fin.last n) = p.2 := by
  obtain ⟨σ', y⟩ := p
  exact colOf_split_last σ' y

theorem freeMeasure_empty_eq (N : ℕ) : freeMeasure N (Fin 3 × Fin 0) = Measure.dirac default := by
  unfold freeMeasure
  exact Measure.pi_of_empty _ _

/-- **the chain integral** -/
theorem chain_integral {N : ℕ} (w : ℕ → C(Col N, ℝ)) (κ : ℕ → C(Col N × Col N, ℝ)) :
    ∀ (n : ℕ) (g : C(Col N, ℝ)),
      ∫ σ, chainF w κ σ * g (colOf σ (Fin.last n)) ∂(freeMeasure N (Fin 3 × Fin (n + 1))) =
        ∫ x, lvec w κ n x * g x ∂(mu3 N) := by
  intro n
  induction n with
  | zero =>
    intro g
    have hmp := measurePreserving_splitEquiv_symm N 0
    rw [← hmp.integral_comp (splitEquiv N 0).symm.measurableEmbedding, freeMeasure_empty_eq,
      Measure.dirac_prod]
    have hmeas : Measurable fun x : Config N (Fin 3 × Fin 0) × Col N =>
        chainF w κ ((splitEquiv N 0).symm x) * g (colOf ((splitEquiv N 0).symm x) (Fin.last 0)) :=
      ((continuous_chainF w κ).mul (g.continuous.comp (continuous_colOf _))).measurable.comp
        (splitEquiv N 0).symm.measurable
    rw [integral_map measurable_prodMk_left.aemeasurable hmeas.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have hl : colOf ((splitEquiv N 0).symm (default, y)) (Fin.last 0) = y := colOf_split_last _ y
    show chainF w κ ((splitEquiv N 0).symm (default, y)) *
        g (colOf ((splitEquiv N 0).symm (default, y)) (Fin.last 0)) = w 0 y * g y
    rw [hl]
    unfold chainF
    rw [Fin.prod_univ_one, Fin.prod_univ_one]
    have hb : bondF κ ((splitEquiv N 0).symm (default, y)) 0 = 1 := by
      unfold bondF
      rw [dif_neg (by simp)]
    rw [hb, mul_one, show (0 : Fin 1) = Fin.last 0 from rfl, hl]
    rfl
  | succ n ih =>
    intro g
    have hmp := measurePreserving_splitEquiv_symm N (n + 1)
    rw [← hmp.integral_comp (splitEquiv N (n + 1)).symm.measurableEmbedding]
    simp only [chainF_split', colOf_split_last']
    -- Fubini on Config × Col
    have hint : Integrable (fun p : Config N (Fin 3 × Fin (n + 1)) × Col N =>
        chainF w κ p.1 * κ n (colOf p.1 (Fin.last n), p.2) * w (n + 1) p.2 * g p.2)
        ((freeMeasure N (Fin 3 × Fin (n + 1))).prod (mu3 N)) := by
      refine integrable_of_continuous_compact _ ?_
      refine (((continuous_chainF w κ).comp continuous_fst).mul ?_).mul ?_ |>.mul ?_
      · exact (κ n).continuous.comp (((continuous_colOf _).comp continuous_fst).prodMk continuous_snd)
      · exact (w (n + 1)).continuous.comp continuous_snd
      · exact g.continuous.comp continuous_snd
    rw [integral_prod _ hint]
    -- the inner integral is G(col_n σ')
    let G : C(Col N, ℝ) := kint (mu3 N) (κ n) (toL2 (mu3 N) (w (n + 1) * g))
    have hG : ∀ x, G x = ∫ y, κ n (x, y) * w (n + 1) y * g y ∂(mu3 N) := by
      intro x
      show kint (mu3 N) (κ n) (toL2 (mu3 N) (w (n + 1) * g)) x = _
      rw [kint_apply]
      refine integral_congr_ae ?_
      filter_upwards [toL2_ae (mu3 N) (w (n + 1) * g)] with y hy
      rw [hy, ContinuousMap.mul_apply]
      ring
    have e1 : ∀ σ' : Config N (Fin 3 × Fin (n + 1)),
        ∫ y, chainF w κ σ' * κ n (colOf σ' (Fin.last n), y) * w (n + 1) y * g y ∂(mu3 N) =
          chainF w κ σ' * G (colOf σ' (Fin.last n)) := by
      intro σ'
      rw [hG, ← integral_const_mul]
      congr 1
      funext y
      ring
    simp only [e1]
    rw [ih G]
    -- Fubini on Col × Col
    have hint2 : Integrable (fun p : Col N × Col N => lvec w κ n p.1 * (κ n (p.1, p.2) * w (n + 1) p.2 * g p.2))
        ((mu3 N).prod (mu3 N)) := by
      refine integrable_of_continuous_compact _ ?_
      exact ((lvec w κ n).continuous.comp continuous_fst).mul
        (((κ n).continuous.mul ((w (n + 1)).continuous.comp continuous_snd)).mul (g.continuous.comp continuous_snd))
    have e2 : ∫ x, lvec w κ n x * G x ∂(mu3 N) =
        ∫ x, ∫ y, lvec w κ n x * (κ n (x, y) * w (n + 1) y * g y) ∂(mu3 N) ∂(mu3 N) := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only
      rw [hG, ← integral_const_mul]
    rw [e2, integral_integral_swap hint2]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [lvec_succ_apply]
    rw [show (w (n + 1) y * ∫ x, lvec w κ n x * κ n (x, y) ∂(mu3 N)) * g y =
        (∫ x, lvec w κ n x * κ n (x, y) ∂(mu3 N)) * (w (n + 1) y * g y) by ring, ← integral_mul_const]
    congr 1
    funext x
    ring

end G2S4a
