/-
G2S4a.Final: H10 (Lemma 6.3) as a theorem for the concrete mode data `mdConc`; Theorem 6.4's hypotheses (C1)-(C7) in
the paper's form for the eigen-data of T on H (`Crit`); Theorem 6.6 as the certificate statement `hThm66`, which implies
H11 (hStripCert for `mdConc`) and H12 (hStripSpecial); Theorem 1.4(ii) (T3) with H10, H11, H12 removed.
-/
import G2S4a.Column
import G2Kernel.Proofs.AssemblyProof

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace

namespace G2S4a

open G2Kernel

variable {N : ℕ}

/-! ### The concrete mode data and H10 -/

open Classical in
/-- **the mode data of the transfer operator** for every strip, coupling and pair of edges: a decomposition of the pair
(left edge, right edge, free steps) is chosen; junk for pairs that are not regular -/
def mdConc (N : ℕ) : StripModes := fun n J e f =>
  if h : ∃ d : PairD, d.valid ∧ RegDecomp n e f d then
    modeData N J (Classical.choose h) (gibbsCov N (strip n) (uniform J) (bond e) (bond f))
  else if h' : ∃ d : PairD, d.valid ∧ RegDecomp n f e d then
    modeData N J (Classical.choose h') (gibbsCov N (strip n) (uniform J) (bond e) (bond f))
  else modeData N J ⟨EType.t, 0, EType.t, 0, 0⟩ 0

/-- Cov Z² = det and Z > 0 for a decomposed pair -/
theorem decomp_facts (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (n : ℕ) (e f : Sym2 (Fin 3 × Fin n)) (d : PairD)
    (hv : d.valid) (hd : RegDecomp n e f d) :
    0 < ⟪L1 N J d.tyL d.iL, (Top N J ^ d.m) (L1 N J d.tyR d.iR)⟫_ℝ ∧
    gibbsCov N (strip n) (uniform J) (bond e) (bond f) *
      ⟪L1 N J d.tyL d.iL, (Top N J ^ d.m) (L1 N J d.tyR d.iR)⟫_ℝ ^ 2 = pDet N J d := by
  obtain ⟨hn, rfl, rfl⟩ := hd
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by unfold PairD.ncol at hn; omega⟩
  have hZ := partition_pos (N := N) (by omega) (strip (n' + 1)) (uniform J)
  rw [partition_eq hN hJ d hv n' hn] at hZ
  refine ⟨hZ, ?_⟩
  rw [← partition_eq hN hJ d hv n' hn]
  exact cov_mul_sq_eq hN hJ d hv n' hn

/-- **H10 (Lemma 6.3) for the concrete mode data** -/
theorem hStripIdentity_conc (N : ℕ) (hN : 2 ≤ N) : hStripIdentity N (mdConc N) := by
  intro n hn J hJ1 _ e he f hf hef hreg
  have hJ : 0 < J := by linarith
  obtain ⟨d0, hd0v, hd0⟩ := regular_decomp n hn e f he hf hef hreg
  unfold mdConc
  by_cases h : ∃ d : PairD, d.valid ∧ RegDecomp n e f d
  · rw [dif_pos h]
    obtain ⟨hv, hd⟩ := Classical.choose_spec h
    obtain ⟨hZ, hcov⟩ := decomp_facts hN hJ n e f _ hv hd
    exact ⟨rfl, modeData_identity hN hJ _ _ hZ hcov⟩
  · have h' : ∃ d : PairD, d.valid ∧ RegDecomp n f e d := by
      rcases hd0 with hd0 | hd0
      · exact absurd ⟨d0, hd0v, hd0⟩ h
      · exact ⟨d0, hd0v, hd0⟩
    rw [dif_neg h, dif_pos h']
    obtain ⟨hv, hd⟩ := Classical.choose_spec h'
    obtain ⟨hZ, hcov⟩ := decomp_facts hN hJ n f e _ hv hd
    rw [gibbsCov_comm] at hcov
    exact ⟨rfl, modeData_identity hN hJ _ _ hZ hcov⟩

/-! ### Theorem 6.4's hypotheses (C1)-(C7) for the eigen-data of T on H -/

/-- (C1): λ_1 > λ_2 > λ_3 > λ_4 > λ_5, and φ_3 is odd under the top-bottom reflection -/
def C1 (N : ℕ) (J : ℝ) : Prop :=
  lam N J 2 < lam N J 1 ∧ lam N J 3 < lam N J 2 ∧ lam N J 4 < lam N J 3 ∧ lam N J 5 < lam N J 4 ∧
    flipL N (phi N J 3) = - phi N J 3

/-- (C2): λ_2 + λ_4 - 2 λ_3 > 0 -/
def C2 (N : ℕ) (J : ℝ) : Prop := 0 < lam N J 2 + lam N J 4 - 2 * lam N J 3

/-- (C3): with suitable signs of φ_2, φ_3, φ_4, for every type and distance: â_2 > 0, â_4 > 0; â_3 > 0 for top types,
â_3 < 0 for bottom types, â_3 = 0 for h -/
def C3 (N : ℕ) (J : ℝ) : Prop :=
  ∃ s2 s3 s4 : ℝ, (s2 = 1 ∨ s2 = -1) ∧ (s3 = 1 ∨ s3 = -1) ∧ (s4 = 1 ∨ s4 = -1) ∧
    ∀ (ty : EType) (i : ℕ), 0 < s2 * ahat N J ty i 2 ∧ 0 < s4 * ahat N J ty i 4 ∧
      (ty.isTop → 0 < s3 * ahat N J ty i 3) ∧ (ty.isBot → s3 * ahat N J ty i 3 < 0) ∧
      (ty = EType.h → ahat N J ty i 3 = 0)

/-- p_l = â_l b̂_l -/
def pl (N : ℕ) (J : ℝ) (d : PairD) (l : ℕ) : ℝ := ahat N J d.tyL d.iL l * ahat N J d.tyR d.iR l

/-- a top-bottom pair -/
def PairD.topBottom (d : PairD) : Prop := (d.tyL.isTop ∧ d.tyR.isBot) ∨ (d.tyL.isBot ∧ d.tyR.isTop)

/-- (C4): for every top-bottom pair, p_2 ≥ p_4 and F(0) = p_2 + p_4 - d > 0 (d = -p_3) -/
def C4 (N : ℕ) (J : ℝ) : Prop :=
  ∀ d : PairD, d.topBottom → pl N J d 4 ≤ pl N J d 2 ∧ 0 < pl N J d 2 + pl N J d 4 + pl N J d 3

/-- the right side of (C5) -/
def tailB (N : ℕ) (J : ℝ) (d : PairD) : ℝ :=
  (lam N J 5 / lam N J 1) ^ d.m * (‖Q5 N J (uTil N J d.tyL d.iL)‖ * ‖Q5 N J (uTil N J d.tyR d.iR)‖) +
    (lam N J 2 / lam N J 1) ^ (2 * d.m) *
      (‖uTil N J d.tyL d.iL‖ * ‖epsL N J d.tyL d.iL‖ * ‖uTil N J d.tyR d.iR‖ * ‖epsL N J d.tyR d.iR‖)

open Classical in
/-- B(m) of (C5) -/
def Bm (N : ℕ) (J : ℝ) (d : PairD) : ℝ :=
  if d.topBottom then (lam N J 3 / lam N J 1) ^ d.m * (pl N J d 2 + pl N J d 4 + pl N J d 3)
  else (lam N J 4 / lam N J 1) ^ d.m * (pl N J d 2 + pl N J d 4)

/-- (C5): for every pair with m ≥ m0, B(m) > the tail -/
def C5 (N : ℕ) (J : ℝ) (m0 : ℕ) : Prop := ∀ d : PairD, d.valid → m0 ≤ d.m → tailB N J d < Bm N J d

/-- (C6): for every pair with m < m0, the determinant is positive -/
def C6 (N : ℕ) (J : ℝ) (m0 : ℕ) : Prop := ∀ d : PairD, d.valid → d.m < m0 → 0 < pDet N J d

/-- (C7): for every interior column, with L₀ = T^i b, R₀ = T^{i'} b -/
def C7 (N : ℕ) (J : ℝ) : Prop :=
  ∀ i i' : ℕ, 0 < ⟪(Top N J ^ i) (bvec N J), TXY N J ((Top N J ^ i') (bvec N J))⟫_ℝ *
      ⟪(Top N J ^ i) (bvec N J), Top N J ((Top N J ^ i') (bvec N J))⟫_ℝ -
    ⟪(Top N J ^ i) (bvec N J), TX N J ((Top N J ^ i') (bvec N J))⟫_ℝ *
      ⟪(Top N J ^ i) (bvec N J), TY N J ((Top N J ^ i') (bvec N J))⟫_ℝ

/-- **the hypotheses (C1)-(C7) of Theorem 6.4** at coupling J with threshold m0 -/
def Crit (N : ℕ) (J : ℝ) (m0 : ℕ) : Prop :=
  C1 N J ∧ C2 N J ∧ C3 N J ∧ C4 N J ∧ C5 N J m0 ∧ C6 N J m0 ∧ C7 N J

/-- **Theorem 6.6 (†), the certificate statement in the paper's form** -/
def hThm66 (N : ℕ) : Prop := ∀ J : ℝ, 99 / 10000 ≤ J → J ≤ stripTop N → ∃ m0 : ℕ, m0 ≤ 1 ∧ Crit N J m0

/-! ### Theorem 6.4 from (C1)-(C7) -/

theorem sign_sq (s : ℝ) (hs : s = 1 ∨ s = -1) : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num

theorem pl_eq_signed (s : ℝ) (hs : s = 1 ∨ s = -1) (a b : ℝ) : a * b = (s * a) * (s * b) := by
  have := sign_sq s hs
  calc a * b = (s * s) * (a * b) := by rw [this, one_mul]
    _ = (s * a) * (s * b) := by ring

theorem EType_cases_tb (ty : EType) : ty.isTop ∨ ty.isBot ∨ ty = EType.h := by
  cases ty <;> simp [EType.isTop, EType.isBot]

/-- the criterion for one decomposed pair -/
theorem crit_modeData (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (m0 : ℕ) (hC : Crit N J m0) (d : PairD) (hv : d.valid)
    (cov : ℝ) (hZ : 0 < ⟪L1 N J d.tyL d.iL, (Top N J ^ d.m) (L1 N J d.tyR d.iR)⟫_ℝ)
    (hcov : cov * ⟪L1 N J d.tyL d.iL, (Top N J ^ d.m) (L1 N J d.tyR d.iR)⟫_ℝ ^ 2 = pDet N J d) :
    (m0 ≤ (modeData N J d cov).m → (modeData N J d cov).criterion) ∧
    ((modeData N J d cov).m < m0 → (modeData N J d cov).direct) := by
  obtain ⟨hC1, hC2, ⟨s2, s3, s4, hs2, hs3, hs4, hC3⟩, hC4, hC5, hC6, -⟩ := hC
  constructor
  · intro hm
    have h5 := hC5 d hv hm
    have hp2 : 0 < pl N J d 2 := by
      rw [pl, pl_eq_signed s2 hs2]; exact mul_pos (hC3 _ _).1 (hC3 _ _).1
    have hp4 : 0 < pl N J d 4 := by
      rw [pl, pl_eq_signed s4 hs4]; exact mul_pos (hC3 _ _).2.1 (hC3 _ _).2.1
    refine ⟨hC1.1, hC1.2.1, hC1.2.2.1, hC1.2.2.2.1, hC2, ?_⟩
    by_cases htb : d.topBottom
    · right
      have h4 := hC4 d htb
      refine ⟨hp2, hp4, h4.1, ?_⟩
      simp only [Bm, if_pos htb] at h5
      exact h5
    · left
      have hp3 : 0 ≤ pl N J d 3 := by
        rw [pl, pl_eq_signed s3 hs3]
        rcases EType_cases_tb d.tyL with hL | hL | hL <;> rcases EType_cases_tb d.tyR with hR | hR | hR
        · exact (mul_pos ((hC3 _ _).2.2.1 hL) ((hC3 _ _).2.2.1 hR)).le
        · exact absurd (Or.inl ⟨hL, hR⟩) htb
        · rw [(hC3 _ _).2.2.2.2 hR]; simp
        · exact absurd (Or.inr ⟨hL, hR⟩) htb
        · exact (mul_pos_of_neg_of_neg ((hC3 _ _).2.2.2.1 hL) ((hC3 _ _).2.2.2.1 hR)).le
        · rw [(hC3 _ _).2.2.2.2 hR]; simp
        · rw [(hC3 _ _).2.2.2.2 hL]; simp
        · rw [(hC3 _ _).2.2.2.2 hL]; simp
        · rw [(hC3 _ _).2.2.2.2 hL]; simp
      refine ⟨hp2, hp4, hp3, ?_⟩
      simp only [Bm, if_neg htb] at h5
      exact h5
  · intro hm
    have h6 := hC6 d hv hm
    show 0 < cov * (⟪L1 N J d.tyL d.iL, (Top N J ^ d.m) (L1 N J d.tyR d.iR)⟫_ℝ /
      (u1 N J d.tyL d.iL * u1 N J d.tyR d.iR * lam N J 1 ^ d.m)) ^ 2
    have huv := u1_mul_pos hN hJ d.tyL d.tyR d.iL d.iR
    have hl := lam1_pos hN hJ (N := N) (J := J)
    have hden : 0 < u1 N J d.tyL d.iL * u1 N J d.tyR d.iR * lam N J 1 ^ d.m := mul_pos huv (pow_pos hl _)
    rw [div_pow, ← mul_div_assoc, hcov]
    exact div_pos h6 (pow_pos hden 2)

/-- **Theorem 6.4, regular pairs**: (C1)-(C7) give (C1)-(C5) or (C6) for the concrete mode data of every regular pair -/
theorem crit_regular (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (m0 : ℕ) (hC : Crit N J m0) (n : ℕ) (hn : 3 ≤ n)
    (e f : Sym2 (Fin 3 × Fin n)) (he : e ∈ (strip n).edgeSet) (hf : f ∈ (strip n).edgeSet) (hef : e ≠ f)
    (hreg : regularPair n e f) :
    (m0 ≤ (mdConc N n J e f).m → (mdConc N n J e f).criterion) ∧
    ((mdConc N n J e f).m < m0 → (mdConc N n J e f).direct) := by
  obtain ⟨d0, hd0v, hd0⟩ := regular_decomp n hn e f he hf hef hreg
  unfold mdConc
  by_cases h : ∃ d : PairD, d.valid ∧ RegDecomp n e f d
  · rw [dif_pos h]
    obtain ⟨hv, hd⟩ := Classical.choose_spec h
    obtain ⟨hZ, hcov⟩ := decomp_facts hN hJ n e f _ hv hd
    exact crit_modeData hN hJ m0 hC _ hv _ hZ hcov
  · have h' : ∃ d : PairD, d.valid ∧ RegDecomp n f e d := by
      rcases hd0 with hd0 | hd0
      · exact absurd ⟨d0, hd0v, hd0⟩ h
      · exact ⟨d0, hd0v, hd0⟩
    rw [dif_neg h, dif_pos h']
    obtain ⟨hv, hd⟩ := Classical.choose_spec h'
    obtain ⟨hZ, hcov⟩ := decomp_facts hN hJ n f e _ hv hd
    rw [gibbsCov_comm] at hcov
    exact crit_modeData hN hJ m0 hC _ hv _ hZ hcov

/-- **Theorem 6.4, interior columns**: (C7) gives Cov(s_a, s_b) > 0 -/
theorem crit_column (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (m0 : ℕ) (hC : Crit N J m0) (n : ℕ)
    (e f : Sym2 (Fin 3 × Fin n)) (hs : sameInteriorColumn n e f) :
    0 < gibbsCov N (strip n) (uniform J) (bond e) (bond f) := by
  obtain ⟨j, hj0, hj1, hef⟩ := hs
  have hZ := partition_pos (N := N) (by omega) (strip n) (uniform J)
  have h7 := hC.2.2.2.2.2.2 (j.val - 1) (n - 2 - j.val)
  have key : 0 < gibbsCov N (strip n) (uniform J) (bond (vUp j)) (bond (vDown j)) := by
    have h := cov_column_general hN hJ n j hj0 hj1
    rw [← h] at h7
    exact pos_of_mul_pos_left h7 (pow_pos hZ 2).le
  rcases hef with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact key
  · rw [gibbsCov_comm]; exact key

/-- **H11 from Theorem 6.6** -/
theorem hStripCert_of_hThm66 (N : ℕ) (hN : 2 ≤ N) (h66 : hThm66 N) : hStripCert N (mdConc N) := by
  classical
  refine ⟨fun J => if h : 99 / 10000 ≤ J ∧ J ≤ stripTop N then Classical.choose (h66 J h.1 h.2) else 0, ?_⟩
  intro n hn J hJ1 hJ2 e he f hf hef hreg
  have hJ : 0 < J := by linarith
  have hspec := Classical.choose_spec (h66 J hJ1 hJ2)
  simp only [dif_pos (And.intro hJ1 hJ2)]
  exact crit_regular hN hJ _ hspec.2 n hn e f he hf hef hreg

/-- **H12 from Theorem 6.6** -/
theorem hStripSpecial_of_hThm66 (N : ℕ) (hN : 2 ≤ N) (h66 : hThm66 N) : hStripSpecial N := by
  intro n hn J hJ1 hJ2 e he f hf hef hs
  have hJ : 0 < J := by linarith
  obtain ⟨m0, -, hC⟩ := h66 J hJ1 hJ2
  exact crit_column hN hJ m0 hC n e f hs

/-- **Theorem 1.4(ii) (T3) with H10, H11 and H12 removed**: the premises are hWeak (H9, Theorem 6.5),
hThm66 (Theorem 6.6) and hCornerPair (the corner pairs) -/
theorem stripD_S4a (N : ℕ) (hN : N = 3 ∨ N = 4) (hW : hWeak N) (h66 : hThm66 N) (hCP : hCornerPair N) :
    ∀ n : ℕ, 3 ≤ n → ∀ J : ℝ, 0 < J → J ≤ 20 →
      ∀ e ∈ (strip n).edgeSet, ∀ f ∈ (strip n).edgeSet, e ≠ f →
        0 < gibbsCov N (strip n) (uniform J) (bond e) (bond f) := by
  have hN2 : 2 ≤ N := by omega
  exact stripD_thm N hN (hSphereIso_holds N) hW (mdConc N) (hStripIdentity_conc N hN2)
    (hStripCert_of_hThm66 N hN2 h66) (hStripSpecial_of_hThm66 N hN2 h66) hCP

end G2S4a
