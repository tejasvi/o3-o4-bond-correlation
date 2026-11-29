/-
G2Num.LinkStmts: the statements of the replay link, recorded as propositions before their proofs,
2026-11-27; checked by the compiler against 
definitions (LinkDefs.lean 32c00511, Final.lean 3e005be1, Recoupling.lean
f0710b9c; the copies of G2Num.SixJ and G2Num.SixJCore compiled there are byte-identical to these sources).
No proofs here: each `stmt_…` is a `Prop`; the proofs come in later modules as `…_holds : stmt_…`.

- The link (core 5b, both strips on [3, 20]) and the small-J link (PilotSmallJ4, N = 4 on [1/100, 3]): a verdict `ok = true` and the
  data hypothesis give Theorem 6.4's hypotheses (C1)-(C7) with m0 ≤ 1 at every J of the interval (`G2S4a.Crit`, Final.lean).
- The data hypothesis `DataOK` (`DataOKS4`): the packed Bessel data enclose kConc at J0 - h, J0 + h, J0 (no Bessel function in Lean).
- The enumeration of the cut states (`stRep`, `stmt_stRep_isEnum`) and the N = 3 instantiation (`stmt_g3_eq_gFac`).
- The two new L6 lemmas: Weyl in Frobenius form (`stmt_eigenvalue_le_add_frobenius`) and Ostrowski for a low-rank model
  (`stmt_eigenvalues_lowrank_ostrowski`), used by the small-J λ5 bound (pointMinMax).
- The cover step (`CoverOK`, `stmt_cert_cover`): certified intervals that cover [a, b] give ∃ m0 ≤ 1, Crit N J m0 on [a, b].
The intermediate layers (L4 arithmetic, L5 data and operator families, L6 eigenvalue facts, L7 certificate logic) are listed in
 with their boundary statements.
-/
import G2Num.PilotFullCore5b
import G2Num.PilotSmallJ4
import G2Num.SixJ
import G2S4a.Final
import G2S4a.LinkDefs

noncomputable section

namespace G2Num.Link

open G2S4a G2Kernel

/-! ### Instantiations of parameters -/

/-- N = 4: the squared 6j symbol of G2Num.SixJ (doubled spins), as a real -/
def sixjSqR (a b c d e f : ℕ) : ℝ := ((G2Num.SixJ.sixjSq a b c d e f : ℚ) : ℝ)

/-- N = 3: the 6j symbol (integer spins) -/
def sixjR (a b c d e f : ℕ) : ℝ := G2Num.SixJ.sixjInt a b c d e f

/-- N = 3: the signed 3j symbol (x y z; 0 0 0) -/
def three0R (x y z : ℕ) : ℝ := (-1 : ℝ) ^ ((x + y + z) / 2) * Real.sqrt (G2Num.SixJ.three0Sq x y z : ℝ)

/-- the number of cut states at level L (admissible (t, h, bb), labels ≤ L) -/
def nAdm (L : ℕ) : ℕ := (G2Num.StripS.buildStruct L 0).nS

/-- the cut states in the order of the replay structure (lexicographic in (t, h, bb)) -/
def stRep (L : ℕ) (i : Fin (nAdm L)) : Fin 3 → ℕ :=
  ![(G2Num.StripS.buildStruct L 0).ts[i.val]!, (G2Num.StripS.buildStruct L 0).hs[i.val]!,
    (G2Num.StripS.buildStruct L 0).bs[i.val]!]

/-- the enumeration is (injective, onto admBox L) -/
def stmt_stRep_isEnum : Prop := ∀ L : ℕ, IsEnum L (stRep L)

/-- the N = 3 factor g of the authors with the signed 3j symbol is G2Num.SixJ.gFac -/
def stmt_g3_eq_gFac : Prop := ∀ x y z : ℕ, g3 three0R x y z = G2Num.SixJ.gFac x y z

/-! ### The intervals and the data hypothesis -/

/-- J0 of a core-5b interval (exact binary value) -/
def J0F (iv : G2Num.PilotF5b.IvData) : ℝ := (iv.j0Num : ℝ) / 2 ^ iv.j0Exp

/-- h of a core-5b interval -/
def hF (iv : G2Num.PilotF5b.IvData) : ℝ := (iv.hNum : ℝ) / 2 ^ iv.hExp

/-- J0 of a small-J interval -/
def J0S (iv : G2Num.PilotS4.IvData) : ℝ := (iv.j0Num : ℝ) / 2 ^ iv.j0Exp

/-- h of a small-J interval -/
def hS (iv : G2Num.PilotS4.IvData) : ℝ := (iv.hNum : ℝ) / 2 ^ iv.hExp

/-- the Bessel datum of entry i at J: N = 4, I_i(J) = (J/2) kConc 4 (i - 1) J (i ≥ 1; entry 0 is not used); N = 3, i_i(J) = kConc 3 i J -/
def besselDatum (model i : ℕ) (J : ℝ) : ℝ := if model = 3 then kConc 3 i J else J / 2 * kConc 4 (i - 1) J

/-- the packed pairs (lo_i, hi_i) of a data array enclose the Bessel data at J, at scale 2^512 -/
def PairsEncl (model : ℕ) (a : Array Int) (J : ℝ) : Prop :=
  ∀ i : ℕ, 2 * i + 1 < a.size → (model = 3 ∨ 1 ≤ i) →
    (a[2 * i]! : ℝ) / 2 ^ 512 ≤ besselDatum model i J ∧ besselDatum model i J ≤ (a[2 * i + 1]! : ℝ) / 2 ^ 512

/-- **the data hypothesis** of a core-5b interval: iLo, iHi, iMid enclose the Bessel data at J0 - h, J0 + h and J0 (to be discharged
by a kernel-only series evaluation, L5, or by producing the data in Lean) -/
def DataOK (iv : G2Num.PilotF5b.IvData) : Prop :=
  PairsEncl iv.model (G2Num.PilotF5b.unpackI iv.iLo) (J0F iv - hF iv) ∧
  PairsEncl iv.model (G2Num.PilotF5b.unpackI iv.iHi) (J0F iv + hF iv) ∧
  PairsEncl iv.model (G2Num.PilotF5b.unpackI iv.iMid) (J0F iv)

/-- the data hypothesis of a small-J interval (N = 4) -/
def DataOKS4 (iv : G2Num.PilotS4.IvData) : Prop :=
  PairsEncl 4 (G2Num.PilotS4.unpackI iv.iLo) (J0S iv - hS iv) ∧
  PairsEncl 4 (G2Num.PilotS4.unpackI iv.iHi) (J0S iv + hS iv) ∧
  PairsEncl 4 (G2Num.PilotS4.unpackI iv.iMid) (J0S iv)

/-! ### The links -/

/-- **the replay link, core 5b** (both strips on [3, 20]): a certified interval gives (C1)-(C7) with m0 ≤ 1 on the whole interval -/
def stmt_replay_link : Prop :=
  ∀ iv : G2Num.PilotF5b.IvData, (G2Num.PilotF5b.checkInterval iv).ok = true → DataOK iv →
    (iv.model = 4 → ∀ L, hRecoupling4 sixjSqR L) → (iv.model = 3 → ∀ L, hRecoupling3 sixjR three0R L) →
    ∀ J ∈ Set.Icc (J0F iv - hF iv) (J0F iv + hF iv), ∃ m0 : ℕ, m0 ≤ 1 ∧ Crit iv.model J m0

/-- **the replay link, small J** (PilotSmallJ4, N = 4 on [1/100, 3]) -/
def stmt_replay_link_smallJ : Prop :=
  ∀ iv : G2Num.PilotS4.IvData, (G2Num.PilotS4.checkInterval iv).ok = true → DataOKS4 iv → (∀ L, hRecoupling4 sixjSqR L) →
    ∀ J ∈ Set.Icc (J0S iv - hS iv) (J0S iv + hS iv), ∃ m0 : ℕ, m0 ≤ 1 ∧ Crit 4 J m0

/-! ### The cover step -/

/-- the closed intervals [c - r, c + r] of the list cover [a, b] -/
def CoverOK (ivs : List (ℝ × ℝ)) (a b : ℝ) : Prop := ∀ J ∈ Set.Icc a b, ∃ p ∈ ivs, J ∈ Set.Icc (p.1 - p.2) (p.1 + p.2)

/-- the cover step: if (C1)-(C7) with m0 ≤ 1 hold on each interval of a list that covers [a, b], they hold on [a, b] -/
def stmt_cert_cover : Prop :=
  ∀ (N : ℕ) (ivs : List (ℝ × ℝ)) (a b : ℝ), CoverOK ivs a b →
    (∀ p ∈ ivs, ∀ J ∈ Set.Icc (p.1 - p.2) (p.1 + p.2), ∃ m0 : ℕ, m0 ≤ 1 ∧ Crit N J m0) →
    ∀ J ∈ Set.Icc a b, ∃ m0 : ℕ, m0 ≤ 1 ∧ Crit N J m0

/-! ### The two new L6 lemmas (finite-dimensional, Mathlib's sorted eigenvalues of `Matrix.toEuclideanLin`, 0-based, decreasing) -/

/-- **Weyl in Frobenius form**: for symmetric real matrices S, F, |λ_k(S) - λ_k(F)| ≤ ‖S - F‖_F -/
def stmt_eigenvalue_le_add_frobenius : Prop :=
  ∀ {m : ℕ} (S F : Matrix (Fin m) (Fin m) ℝ) (hS : (Matrix.toEuclideanLin S).IsSymmetric)
    (hF : (Matrix.toEuclideanLin F).IsSymmetric) (k : ℕ) (hk : k < m),
    |hS.eigenvalues finrank_euclideanSpace_fin ⟨k, hk⟩ - hF.eigenvalues finrank_euclideanSpace_fin ⟨k, hk⟩| ≤
      Real.sqrt (∑ i, ∑ j, (S i j - F i j) ^ 2)

/-- **Ostrowski for a low-rank model**: F = Vᵀ diag(Λ) V with m positive non-increasing values Λ and ‖V Vᵀ - 1‖_F ≤ f < 1 has
λ_k(F) ∈ Λ_k [1 - f, 1 + f] for k < m and λ_k(F) = 0 for m ≤ k (< n) -/
def stmt_eigenvalues_lowrank_ostrowski : Prop :=
  ∀ {m n : ℕ} (V : Matrix (Fin m) (Fin n) ℝ) (Λ : Fin m → ℝ), (∀ i, 0 < Λ i) → Antitone Λ →
    ∀ f : ℝ, Real.sqrt (∑ i, ∑ j, ((V * V.transpose) i j - (1 : Matrix (Fin m) (Fin m) ℝ) i j) ^ 2) ≤ f → f < 1 →
    ∀ (hF : (Matrix.toEuclideanLin (V.transpose * Matrix.diagonal Λ * V)).IsSymmetric) (k : ℕ) (hk : k < n),
      (∀ hkm : k < m, Λ ⟨k, hkm⟩ * (1 - f) ≤ hF.eigenvalues finrank_euclideanSpace_fin ⟨k, hk⟩ ∧
          hF.eigenvalues finrank_euclideanSpace_fin ⟨k, hk⟩ ≤ Λ ⟨k, hkm⟩ * (1 + f)) ∧
      (m ≤ k → hF.eigenvalues finrank_euclideanSpace_fin ⟨k, hk⟩ = 0)

end G2Num.Link
