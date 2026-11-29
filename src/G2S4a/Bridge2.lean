/-
G2S4a.Bridge2: edge types, distances and pairs (tex l.1766-1805), and the strip integrands as chain integrands.
A pair d = (tyL, iL, tyR, iR, m) lives in `strip n` with n = pos(tyL, iL) + m + pos(tyR, iR) + 2 columns; its left edge
is at column/cut pos(tyL, iL) from the left, its right edge at column/cut n - 2 - iR (pos = i for horizontal types,
i + 1 for vertical types). The Gibbs weight times the bond energies of the pair is the chain integrand with the
column weight multiplied by X or Y (vertical edges) and the bond kernel multiplied by σ_τ · σ'_τ (horizontal edges).
-/
import G2S4a.Bridge1

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace

namespace G2S4a

open G2Kernel

variable {N : ℕ}

/-- the edge types of Section 6.3: horizontal in the top (t), middle (h), bottom (bb) row; vertical top–middle (a),
middle–bottom (b) -/
inductive EType | t | h | bb | a | b
  deriving DecidableEq

namespace EType

/-- horizontal types -/
def isHor : EType → Bool
  | t => true | h => true | bb => true | a => false | b => false

/-- top types t, a -/
def isTop : EType → Prop
  | t => True | a => True | _ => False

/-- bottom types bb, b -/
def isBot : EType → Prop
  | bb => True | b => True | _ => False

end EType

/-- the column (vertical types) or cut (horizontal types) of an edge at distance i from its end, counted as columns -/
def pos (ty : EType) (i : ℕ) : ℕ := if ty.isHor then i else i + 1

/-- the edge of type ty at column/cut c of `strip n` -/
def edgeAt (n : ℕ) (ty : EType) (c : ℕ) (hc : c < n) : Sym2 (Fin 3 × Fin n) :=
  match ty with
  | .t => horE n 0 ⟨c, hc⟩
  | .h => horE n 1 ⟨c, hc⟩
  | .bb => horE n 2 ⟨c, hc⟩
  | .a => verE n 0 ⟨c, hc⟩
  | .b => verE n 1 ⟨c, hc⟩

/-- a pair: left edge (type, distance from the left end), right edge (type, distance from the right end), and m free
transfer steps between them -/
structure PairD where
  tyL : EType
  iL : ℕ
  tyR : EType
  iR : ℕ
  m : ℕ

/-- the number of columns of the strip in which the pair lives -/
def PairD.ncol (d : PairD) : ℕ := pos d.tyL d.iL + d.m + pos d.tyR d.iR + 2

/-- **the decomposition of a pair of edges of `strip n`**: e is the left edge, f the right edge of d -/
def RegDecomp (n : ℕ) (e f : Sym2 (Fin 3 × Fin n)) (d : PairD) : Prop :=
  ∃ h : d.ncol = n, e = edgeAt n d.tyL (pos d.tyL d.iL) (by unfold PairD.ncol at h; omega) ∧
    f = edgeAt n d.tyR (n - 2 - d.iR) (by unfold PairD.ncol at h; omega)

/-! ### Column and bond insertions -/

/-- X and Y as continuous functions -/
def XC (N : ℕ) : C(Col N, ℝ) := ⟨Xf, continuous_Xf⟩
def YC (N : ℕ) : C(Col N, ℝ) := ⟨Yf, continuous_Yf⟩

/-- the column factor of an edge type (X for a, Y for b, 1 for horizontal types) -/
def colIns (N : ℕ) : EType → C(Col N, ℝ)
  | .a => XC N | .b => YC N | _ => 1

/-- the bond factor of an edge type (σ_τ · σ'_τ for horizontal types, 1 for vertical types) -/
def bondIns (N : ℕ) : EType → C(Col N × Col N, ℝ)
  | .t => rowDotC N 0 | .h => rowDotC N 1 | .bb => rowDotC N 2 | _ => 1

/-- the column weights of a pair chain with n + 1 columns: insertion flags eL, eR -/
def pairW (N : ℕ) (J : ℝ) (d : PairD) (eL eR : Bool) : ℕ → C(Col N, ℝ) := fun c =>
  vJ N J * (if eL = true ∧ c = pos d.tyL d.iL then colIns N d.tyL else 1) *
    (if eR = true ∧ c + pos d.tyR d.iR + 1 = d.ncol then colIns N d.tyR else 1)

/-- the bond kernels of a pair chain -/
def pairK (N : ℕ) (J : ℝ) (d : PairD) (eL eR : Bool) : ℕ → C(Col N × Col N, ℝ) := fun c =>
  κJ N J * (if eL = true ∧ c = pos d.tyL d.iL then bondIns N d.tyL else 1) *
    (if eR = true ∧ c + 2 + d.iR = d.ncol then bondIns N d.tyR else 1)

/-! ### The integrand -/

theorem prod_ite_single {n : ℕ} (P : ℕ) (hP : P < n) (f : Fin n → ℝ) (b : Prop) [Decidable b] :
    ∏ c : Fin n, (if b ∧ (c : ℕ) = P then f c else 1) = if b then f ⟨P, hP⟩ else 1 := by
  by_cases hb : b
  · simp only [hb, true_and, if_true]
    rw [Finset.prod_eq_single ⟨P, hP⟩]
    · simp
    · intro c _ hc
      rw [if_neg]
      intro h
      exact hc (Fin.ext h)
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp [hb]

theorem colIns_hor (ty : EType) (h : ty.isHor = true) (x : Col N) : colIns N ty x = 1 := by
  cases ty <;> simp_all [colIns, EType.isHor]

theorem bondIns_ver (ty : EType) (h : ty.isHor = false) (p : Col N × Col N) : bondIns N ty p = 1 := by
  cases ty <;> simp_all [bondIns, EType.isHor]

theorem bond_edgeAt (n : ℕ) (ty : EType) (c : ℕ) (hc : c + 1 < n) (σ : Config N (Fin 3 × Fin n)) :
    bond (edgeAt n ty c (by omega)) σ =
      colIns N ty (colOf σ ⟨c, by omega⟩) * bondIns N ty (colOf σ ⟨c, by omega⟩, colOf σ ⟨c + 1, hc⟩) := by
  cases ty with
  | t => simp only [edgeAt, colIns, bondIns, ContinuousMap.one_apply, one_mul, rowDotC, ContinuousMap.coe_mk]
         rw [bond_horE σ 0 ⟨c, _⟩ hc]; rfl
  | h => simp only [edgeAt, colIns, bondIns, ContinuousMap.one_apply, one_mul, rowDotC, ContinuousMap.coe_mk]
         rw [bond_horE σ 1 ⟨c, _⟩ hc]; rfl
  | bb => simp only [edgeAt, colIns, bondIns, ContinuousMap.one_apply, one_mul, rowDotC, ContinuousMap.coe_mk]
          rw [bond_horE σ 2 ⟨c, _⟩ hc]; rfl
  | a => simp only [edgeAt, colIns, bondIns, ContinuousMap.one_apply, mul_one, XC, ContinuousMap.coe_mk]
         rfl
  | b => simp only [edgeAt, colIns, bondIns, ContinuousMap.one_apply, mul_one, YC, ContinuousMap.coe_mk]
         rfl

/-- a chain integrand with factored data -/
theorem chainF_factor {n : ℕ} (J : ℝ) (a₁ a₂ : ℕ → C(Col N, ℝ)) (b₁ b₂ : ℕ → C(Col N × Col N, ℝ))
    (σ : Config N (Fin 3 × Fin n)) :
    chainF (fun c => vJ N J * a₁ c * a₂ c) (fun c => κJ N J * b₁ c * b₂ c) σ =
      chainF (fun _ => vJ N J) (fun _ => κJ N J) σ * (∏ c : Fin n, a₁ c (colOf σ c)) * (∏ c : Fin n, a₂ c (colOf σ c)) *
        (∏ c : Fin n, bondF b₁ σ c) * (∏ c : Fin n, bondF b₂ σ c) := by
  unfold chainF
  have h1 : ∏ c : Fin n, (vJ N J * a₁ c * a₂ c) (colOf σ c) =
      (∏ c : Fin n, vJ N J (colOf σ c)) * (∏ c : Fin n, a₁ c (colOf σ c)) * ∏ c : Fin n, a₂ c (colOf σ c) := by
    simp only [ContinuousMap.mul_apply, Finset.prod_mul_distrib]
  have h2 : ∏ c : Fin n, bondF (fun c => κJ N J * b₁ c * b₂ c) σ c =
      (∏ c : Fin n, bondF (fun _ => κJ N J) σ c) * (∏ c : Fin n, bondF b₁ σ c) * ∏ c : Fin n, bondF b₂ σ c := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun c _ => ?_
    unfold bondF
    split_ifs <;> simp [ContinuousMap.mul_apply]
  rw [h1, h2]
  ring

theorem prod_bondF_single {n : ℕ} (P : ℕ) (hP : P + 1 < n) (g : C(Col N × Col N, ℝ)) (b : Prop) [Decidable b]
    (σ : Config N (Fin 3 × Fin n)) :
    ∏ c : Fin n, bondF (fun c => if b ∧ c = P then g else 1) σ c =
      if b then g (colOf σ ⟨P, by omega⟩, colOf σ ⟨P + 1, hP⟩) else 1 := by
  by_cases hb : b
  · rw [if_pos hb, Finset.prod_eq_single (⟨P, by omega⟩ : Fin n)]
    · unfold bondF
      rw [dif_pos hP]
      simp only [hb, true_and, if_true]
    · intro c _ hc
      unfold bondF
      split_ifs with h1
      · by_cases h2 : b ∧ (c : ℕ) = P
        · exact absurd (Fin.ext h2.2) hc
        · simp only [if_neg h2, ContinuousMap.one_apply]
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hb]
    refine Finset.prod_eq_one fun c _ => ?_
    unfold bondF
    split_ifs with h1
    · have h2 : ¬ (b ∧ (c : ℕ) = P) := fun h => hb h.1
      simp only [if_neg h2, ContinuousMap.one_apply]
    · rfl

theorem prod_col_single {n : ℕ} (P : ℕ) (hP : P < n) (g : C(Col N, ℝ)) (b : Prop) [Decidable b]
    (σ : Config N (Fin 3 × Fin n)) :
    ∏ c : Fin n, (if b ∧ (c : ℕ) = P then g else 1) (colOf σ c) = if b then g (colOf σ ⟨P, hP⟩) else 1 := by
  have h := prod_ite_single P hP (fun c => g (colOf σ c)) b
  rw [← h]
  refine Finset.prod_congr rfl fun c _ => ?_
  split_ifs <;> rfl

/-- **the strip integrand of a pair as a chain integrand** (strip with n + 1 columns) -/
theorem exp_energy_pair (J : ℝ) (d : PairD) (n : ℕ) (hn : d.ncol = n + 1) (eL eR : Bool)
    (σ : Config N (Fin 3 × Fin (n + 1))) :
    Real.exp (energy (strip (n + 1)) (uniform J) σ) *
        (if eL then bond (edgeAt (n + 1) d.tyL (pos d.tyL d.iL) (by unfold PairD.ncol at hn; omega)) σ else 1) *
        (if eR then bond (edgeAt (n + 1) d.tyR (n + 1 - 2 - d.iR) (by unfold PairD.ncol at hn; omega)) σ else 1) =
      chainF (pairW N J d eL eR) (pairK N J d eL eR) σ := by
  have hP : pos d.tyL d.iL + 1 < n + 1 := by unfold PairD.ncol at hn; omega
  have hQ : n + 1 - 2 - d.iR + 1 < n + 1 := by unfold PairD.ncol at hn; omega
  have hposR : d.iR ≤ pos d.tyR d.iR := by unfold pos; split_ifs <;> omega
  have hiR : pos d.tyR d.iR + 1 ≤ n := by unfold PairD.ncol at hn; omega
  rw [exp_energy_eq_chainF]
  unfold pairW pairK
  rw [chainF_factor]
  -- the column factor of the right edge sits at column n - 1 - iR (vertical) and is 1 (horizontal)
  have hcolR : ∏ c : Fin (n + 1), (if eR = true ∧ (c : ℕ) + pos d.tyR d.iR + 1 = d.ncol then colIns N d.tyR else 1)
      (colOf σ c) = if eR = true then colIns N d.tyR (colOf σ ⟨n + 1 - 2 - d.iR, by omega⟩) else 1 := by
    by_cases hh : d.tyR.isHor = true
    · rw [Finset.prod_eq_one]
      · split_ifs <;> simp [colIns_hor _ hh]
      · intro c _
        split_ifs <;> simp [colIns_hor _ hh]
    · have hp : pos d.tyR d.iR = d.iR + 1 := by simp [pos, hh]
      rw [← prod_col_single (n + 1 - 2 - d.iR) (by omega) (colIns N d.tyR) (eR = true) σ]
      refine Finset.prod_congr rfl fun c _ => ?_
      have e : ((c : ℕ) + pos d.tyR d.iR + 1 = d.ncol) ↔ ((c : ℕ) = n + 1 - 2 - d.iR) := by
        rw [hn]; rw [hp] at hiR ⊢; omega
      simp only [e]
  have hbondR : ∏ c : Fin (n + 1), bondF (fun c => if eR = true ∧ c + 2 + d.iR = d.ncol then bondIns N d.tyR else 1) σ c
      = if eR = true then bondIns N d.tyR (colOf σ ⟨n + 1 - 2 - d.iR, by omega⟩,
          colOf σ ⟨n + 1 - 2 - d.iR + 1, hQ⟩) else 1 := by
    rw [← prod_bondF_single (n + 1 - 2 - d.iR) hQ (bondIns N d.tyR) (eR = true) σ]
    refine Finset.prod_congr rfl fun c _ => ?_
    unfold bondF
    have e : ∀ c' : ℕ, (c' + 2 + d.iR = d.ncol) ↔ (c' = n + 1 - 2 - d.iR) := by intro c'; rw [hn]; omega
    simp only [e]
  rw [prod_col_single (pos d.tyL d.iL) (by omega), prod_bondF_single (pos d.tyL d.iL) hP, hcolR, hbondR]
  rw [bond_edgeAt (n + 1) d.tyL (pos d.tyL d.iL) hP, bond_edgeAt (n + 1) d.tyR (n + 1 - 2 - d.iR) hQ]
  cases eL <;> cases eR <;> simp <;> ring

end G2S4a
