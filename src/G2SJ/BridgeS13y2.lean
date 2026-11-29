/- generated from G2SJ.BridgeS1H 704efa9d -/
/- generated (mode x2h) from BridgeS1.lean 81978168 -/
/-
G2SJ.BridgeS1 (kernel-only, the small-J core c, N = 3): stage S1 (stmt_S1_frame of G2SJ.Spec4d) from 
frozen S1 proof (G2Num.S3S1Frame, the frozen set), transported to the small-J world (G2Num.SJ4.S3S1Frame: frame_encl,
vt_norm_bound), and S0a (BS0.S0a_holds). The proof is S3S1Frame.S1_core over the record fields of G2SJ.Stage4's frameS, plus the
two exports at t = 0 that pointMinMax reads: the residual at the shift mu_k = mid(ρ_k.a0) is the c0 block of the residual model,
so its norm is at most r0_k = normUpQ(c0); and den0_k, the lower end of the a0 interval of the norm model, is at most |p_k|².
-/
import G2SJ.BridgeS03y2
import G2SJ.S3S1Frame3y

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.BS1

open G2Num.CertSJ3N G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 MeasureTheory

/-! ### the frame record -/

def SvK (iv : IvData) (k : ℕ) : VT := (vtmv (s0Of iv).c (s0Of iv).PT (s0Of iv).BL #[Kind.S] (s0Of iv).VF[k]!).1[0]!
def denK3 (iv : IvData) (k : ℕ) : TM := vdot (s0Of iv).c (s0Of iv).VF[k]! (s0Of iv).VF[k]!
def rhoK (iv : IvData) (k : ℕ) : TM := TM.mul (s0Of iv).c (vdot (s0Of iv).c (s0Of iv).VF[k]! (SvK iv k)) (TM.inv (s0Of iv).c (denK3 iv k))
def resK (iv : IvData) (k : ℕ) : VT := (SvK iv k).sub (vsmul (s0Of iv).c (TM.midTM (rhoK iv k)) (s0Of iv).VF[k]!)

theorem rho_eq (iv : IvData) (k : ℕ) (hk : k < 4) : frRho iv k = rhoK iv k := by
  unfold frRho s1Of frameS
  dsimp only
  rw [getElem!_amap _ _ (by simp; omega), M.get_range_map _ hk]
  rfl

theorem den_eq3 (iv : IvData) (k : ℕ) (hk : k < 4) : frDen iv k = denK3 iv k := by
  unfold frDen s1Of frameS
  dsimp only
  rw [getElem!_amap _ _ (by simp; omega), M.get_range_map _ hk]
  rfl

theorem rk_eq (iv : IvData) (k : ℕ) (hk : k < 4) :
    frRk iv k = normUpQ (resK iv k).c0 + umul (s0Of iv).c.h (normUpQ (resK iv k).c1) +
      umul (s0Of iv).c.H2 (normUpQ (resK iv k).c2) + umul (s0Of iv).c.H3 (normUpQ (resK iv k).R) := by
  unfold frRk s1Of frameS
  dsimp only
  rw [getElem!_amap _ _ (by simp; omega), getElem!_amap _ _ (by simp; omega), M.get_range_map _ hk]
  rfl

theorem mu_eq (iv : IvData) (k : ℕ) (hk : k < 4) : frMu iv k = TM.mid (rhoK iv k).a0 := by
  unfold frMu s1Of frameS
  dsimp only
  rw [getElem!_amap _ _ (by simp; omega), M.get_range_map _ hk]
  rfl

theorem r0_eq (iv : IvData) (k : ℕ) (hk : k < 4) : frR0 iv k = normUpQ (resK iv k).c0 := by
  unfold frR0 s1Of frameS
  dsimp only
  rw [getElem!_amap _ _ (by simp; omega), getElem!_amap _ _ (by simp; omega), M.get_range_map _ hk]
  rfl

theorem den0_eq (iv : IvData) (k : ℕ) (hk : k < 4) : frDen0 iv k = (denK3 iv k).a0.lo := by
  unfold frDen0 s1Of frameS
  dsimp only
  rw [getElem!_amap _ _ (by simp; omega), M.get_range_map _ hk]
  rfl

/-- the polynomial of midTM (the same body as S3L.midPoly_midTM, for G2SJ.Spec4d's midPoly) -/
theorem midPoly_midTM (f : TM) (t : ℝ) : midPoly (TM.midTM f) t =
    (TM.mid f.a0 : ℝ) / 2 ^ Q + (TM.mid f.a1 : ℝ) / 2 ^ Q * t + (TM.mid f.a2 : ℝ) / 2 ^ Q * t ^ 2 +
      (TM.mid f.R : ℝ) / 2 ^ Q * t ^ 3 := by
  simp only [midPoly, TM.midTM, S3L.mid_pt]

theorem margin3 (iv : IvData) (hF : frameOk iv = true) (k : ℕ) (hk : k < 4) :
    (2 : ℤ) ^ 128 ≤ (TM.range (s0Of iv).c (denK3 iv k)).lo := by
  have hF' : (s1Of iv).dens.all (TM.rangePos (s0Of iv).c) = true := hF
  rw [Array.all_eq_true] at hF'
  have hsz : k < (s1Of iv).dens.size := by
    show k < (frameS (s0Of iv)).dens.size
    simp only [frameS, Array.size_map, Array.size_range]
    omega
  have h := hF' k hsz
  rw [← getElem!_pos (s1Of iv).dens k hsz] at h
  have e : (s1Of iv).dens[k]! = denK3 iv k := den_eq3 iv k hk
  rw [e] at h
  unfold TM.rangePos at h
  have h' := of_decide_eq_true h
  simpa [MARGIN] using h'

/-! ### S1 -/

/-- **S1** for the small-J core c: the frame norms, the Rayleigh quotients, the residuals, and the point data at t = 0 -/
theorem S1_holds (hE : stmt_stRep_isEnum) (hL53 : G2Num.L5SV3.stmt_L53V3_struct) : stmt_S1_frame := by
  intro iv hH hF k hk
  have hC := BS0.hypC_of3 iv hH
  have hn := BS0.nSt_eqM iv
  have hV : VT.Encl (s0Of iv).hq ((s0Of iv).VF[k]!) (nSt iv) (S3L.vFn iv k) := by
    have h := S3L.frame_encl iv hC k hk
    rw [← hn] at h
    exact h
  have hS : VT.Encl (s0Of iv).hq (SvK iv k) (nSt iv)
      (fun t i => if h : i < nSt iv then ∑ j : Fin (nSt iv), Xtil iv .S t ⟨i, h⟩ j * S3L.vFn iv k t j.val else 0) :=
    BS0.S0a_holds hE hL53 iv hH #[Kind.S] ((s0Of iv).VF[k]!) (S3L.vFn iv k) hV 0 (by simp)
  have hh : 0 ≤ (s0Of iv).hq := M.hF_nonneg iv
  -- the denominator
  have hden := encl_vdot hV hV
  have eden : (fun t => ∑ i ∈ Finset.range (nSt iv), S3L.vFn iv k t i * S3L.vFn iv k t i) =
      fun t => dotR (vFr iv k t) (vFr iv k t) := by
    funext t
    unfold dotR
    rw [← Fin.sum_univ_eq_sum_range (fun i => S3L.vFn iv k t i * S3L.vFn iv k t i) (nSt iv)]
    rfl
  rw [eden] at hden
  -- the numerator
  have hnum := encl_vdot hV hS
  have enum : (fun t => ∑ i ∈ Finset.range (nSt iv), S3L.vFn iv k t i *
      (if h : i < nSt iv then ∑ j : Fin (nSt iv), Xtil iv .S t ⟨i, h⟩ j * S3L.vFn iv k t j.val else 0)) =
      fun t => dotR (vFr iv k t) ((Xtil iv .S t).mulVec (vFr iv k t)) := by
    funext t
    unfold dotR
    rw [← Fin.sum_univ_eq_sum_range (fun i => S3L.vFn iv k t i *
      (if h : i < nSt iv then ∑ j : Fin (nSt iv), Xtil iv .S t ⟨i, h⟩ j * S3L.vFn iv k t j.val else 0)) (nSt iv)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [dite_eq_left i.isLt]
    rfl
  rw [enum] at hnum
  -- the Rayleigh quotient
  have hinv := TM.encl_inv hh hden (Or.inl (margin3 iv hF k hk))
  have hrho := TM.encl_mul hnum hinv
  have erho : (fun t => dotR (vFr iv k t) ((Xtil iv .S t).mulVec (vFr iv k t)) *
      (1 / dotR (vFr iv k t) (vFr iv k t))) = rhoR iv k := by
    funext t
    unfold rhoR
    rw [mul_one_div]
  rw [erho] at hrho
  -- the residual model
  have hmid := TM.encl_midTM (s0Of iv).hq (rhoK iv k)
  have hsm := encl_vsmul hmid hV
  have hres := VT.encl_sub hS hsm
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [den_eq3 iv k hk]; exact hden
  · rw [rho_eq iv k hk]; exact hrho
  · intro t ht
    have hb := S3L.vt_norm_bound hres ht
    rw [rk_eq iv k hk, le_div_iff₀ hQ, rho_eq iv k hk]
    refine le_trans (le_of_eq ?_) hb
    unfold normR dotR
    congr 2
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sq]
    congr 1
    simp only [dite_eq_left i.isLt, midPoly_midTM]
    rfl
  · -- t = 0: the c0 block of the residual model
    obtain ⟨α0, α1, α2, h0, -, -, hρ⟩ := hres
    obtain ⟨ρ, -, hψ⟩ := hρ 0 (by rw [abs_zero, zero_mul]; exact_mod_cast hh)
    have hn0 := normUpQ_ge h0
    rw [r0_eq iv k hk, mu_eq iv k hk, le_div_iff₀ hQ]
    refine le_trans (le_of_eq ?_) hn0
    unfold normR dotR
    congr 2
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sq]
    congr 1
    have hi := hψ i.val i.isLt
    simp only [dite_eq_left i.isLt, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hi
    rw [← hi]
    rfl
  · -- t = 0: the a0 interval of the norm model
    obtain ⟨α0, α1, α2, h0, -, -, hρ⟩ := hden
    obtain ⟨ρ, -, hψ⟩ := hρ 0 (by rw [abs_zero, zero_mul]; exact_mod_cast hh)
    simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hψ
    rw [den0_eq iv k hk, hψ, div_le_iff₀ hQ]
    exact h0.1

end G2Num.CertSJ3Y.BS1
