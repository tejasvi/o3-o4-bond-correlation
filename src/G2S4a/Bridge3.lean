/-
G2S4a.Bridge3: the transfer-matrix formula of Section 6.3 for a pair:
  ∫ e^{J Σ s} (s_e)^{eL} (s_f)^{eR} = ⟨Vec_{eL}(e), T^m Vec_{eR}(f)⟩,
with Vec_false = L¹ = T^{pos} b and Vec_true = Lᴱ (R_τ T^i b for horizontal types, T_X T^i b or T_Y T^i b for vertical
types). Proof: glue the chain at the left edge's cut; the left part is the "pre-vector" of e, the right part is
(VK)^{m-1} V K_f (pre-vector of f), the middle bond is K_e; then K_e = K^{1/2} G_e, K_f = G_f K^{1/2} and
T^m = K^{1/2} (VK)^{m-1} V K^{1/2}.
-/
import G2S4a.Bridge2

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace

namespace G2S4a

open G2Kernel

variable {N : ℕ}

/-! ### The operators T_X, T_Y, T_XY and the vectors L¹, Lᴱ -/

def XVop (N : ℕ) (J : ℝ) : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N) := mop (mu3 N) (vJ N J * XC N)
def YVop (N : ℕ) (J : ℝ) : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N) := mop (mu3 N) (vJ N J * YC N)
def XYVop (N : ℕ) (J : ℝ) : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N) := mop (mu3 N) (vJ N J * XC N * YC N)
/-- T_X = K^{1/2} X V K^{1/2} -/
def TX (N : ℕ) (J : ℝ) := Khalf N J ∘L XVop N J ∘L Khalf N J
/-- T_Y = K^{1/2} Y V K^{1/2} -/
def TY (N : ℕ) (J : ℝ) := Khalf N J ∘L YVop N J ∘L Khalf N J
/-- T_XY = K^{1/2} X Y V K^{1/2} -/
def TXY (N : ℕ) (J : ℝ) := Khalf N J ∘L XYVop N J ∘L Khalf N J

/-- L¹ = T^{pos} b -/
def L1 (N : ℕ) (J : ℝ) (ty : EType) (i : ℕ) : Lp ℝ 2 (mu3 N) := (Top N J ^ pos ty i) (bvec N J)

/-- Lᴱ: R_τ T^i b (horizontal, τ the row), T_X T^i b (a), T_Y T^i b (b) -/
def LE (N : ℕ) (J : ℝ) : EType → ℕ → Lp ℝ 2 (mu3 N)
  | .t, i => RKhalf N J 0 (chainVec N J i)
  | .h, i => RKhalf N J 1 (chainVec N J i)
  | .bb, i => RKhalf N J 2 (chainVec N J i)
  | .a, i => TX N J ((Top N J ^ i) (bvec N J))
  | .b, i => TY N J ((Top N J ^ i) (bvec N J))

/-- the vector of an end of a pair: Lᴱ with the insertion, L¹ without -/
def Vec (N : ℕ) (J : ℝ) (e : Bool) (ty : EType) (i : ℕ) : Lp ℝ 2 (mu3 N) := if e then LE N J ty i else L1 N J ty i

/-- the half-bond operator of an end: R_τ K^{1/2} for an inserted horizontal edge, K^{1/2} otherwise -/
def Gop (N : ℕ) (J : ℝ) (e : Bool) : EType → Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N)
  | .t => if e then RKhalf N J 0 else Khalf N J
  | .h => if e then RKhalf N J 1 else Khalf N J
  | .bb => if e then RKhalf N J 2 else Khalf N J
  | .a => Khalf N J
  | .b => Khalf N J

/-- the pre-vector of an end: the chain up to its column, with the vertical insertion -/
def pre (N : ℕ) (J : ℝ) (e : Bool) (ty : EType) (i : ℕ) : Lp ℝ 2 (mu3 N) :=
  if e = true ∧ ty.isHor = false then mop (mu3 N) (vJ N J * colIns N ty) (Kop N J (chainVec N J i))
  else chainVec N J (pos ty i)

theorem Khalf_Khalf_apply (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (x : Lp ℝ 2 (mu3 N)) :
    Khalf N J (Khalf N J x) = Kop N J x := by
  rw [← Khalf_comp_Khalf hN hJ]; rfl

theorem TX_pow (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (i : ℕ) :
    TX N J ((Top N J ^ i) (bvec N J)) = Khalf N J (XVop N J (Kop N J (chainVec N J i))) := by
  rw [← Khalf_chainVec hN hJ, TX]
  simp only [ContinuousLinearMap.comp_apply]
  rw [Khalf_Khalf_apply hN hJ]

theorem TY_pow (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (i : ℕ) :
    TY N J ((Top N J ^ i) (bvec N J)) = Khalf N J (YVop N J (Kop N J (chainVec N J i))) := by
  rw [← Khalf_chainVec hN hJ, TY]
  simp only [ContinuousLinearMap.comp_apply]
  rw [Khalf_Khalf_apply hN hJ]

theorem Vec_eq (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (e : Bool) (ty : EType) (i : ℕ) :
    Vec N J e ty i = Gop N J e ty (pre N J e ty i) := by
  cases e <;> cases ty
  case true.a =>
    show TX N J ((Top N J ^ i) (bvec N J)) = Khalf N J (mop (mu3 N) (vJ N J * XC N) (Kop N J (chainVec N J i)))
    rw [TX_pow hN hJ]; rfl
  case true.b =>
    show TY N J ((Top N J ^ i) (bvec N J)) = Khalf N J (mop (mu3 N) (vJ N J * YC N) (Kop N J (chainVec N J i)))
    rw [TY_pow hN hJ]; rfl
  all_goals simp [Vec, LE, L1, Gop, pre, EType.isHor, pos, Khalf_chainVec hN hJ]

/-- the bond kernel of an end: κ (σ_τ · σ'_τ) for an inserted horizontal edge, κ otherwise -/
theorem kop_bond_eq (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (e : Bool) (ty : EType) :
    kop (mu3 N) (κJ N J * (if e = true then bondIns N ty else 1)) = Khalf N J ∘L Gop N J e ty ∧
    kop (mu3 N) (κJ N J * (if e = true then bondIns N ty else 1)) = Gop N J e ty ∘L Khalf N J := by
  have h1 : κJ N J * (1 : C(Col N × Col N, ℝ)) = κJ N J := mul_one _
  cases e <;> cases ty <;>
    simp [Gop, bondIns, h1, Khalf_comp_Khalf hN hJ, Khalf_comp_RKhalf hN hJ, RKhalf_comp_Khalf hN hJ, Kop]

end G2S4a
