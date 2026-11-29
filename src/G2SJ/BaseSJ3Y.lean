/- generated: extracts from G2Num.SJ4.L5S0a d067aeb7, G2Num.SJ4.L5S0c 64990590, G2SJ.S0bAH 9c165065, G2SJ.BridgeS1H 704efa9d, G2NumX.CertS8bStmts d4529fde, G2S4a.KindNorm2 c2e6e576 (renamed by), and three hand declarations (M.HypC, M.hyp4_of_hypC, BS0.hypC_of) -/
/-
G2SJ.BaseSJ3Y (the approval 2026-11-28): the model-independent helpers that the N = 4 T1 modules took from T3
modules (S0bAH, BridgeS0H, BridgeS1H, L5S0a, MStmt4), at N = 3, so that the N = 3 T1 modules import no T3 module. HypC and its
two lemmas are restated at the Spec level; KindNormFacts3 is the N = 3 form of G2Num.Cert5c.KindNormFacts (N = 4 only), with
proof renamed. The T3 facts themselves are named hypotheses (G2SJ.IfaceSJ3Y,.
-/
import G2SJ.IfaceSJ3Y
import G2S4a.KindNorm1
import G2Num.VTSoundS3cb
import G2Num.VTSoundS3cc
import G2Num.TMSoundS3cb
import G2Num.TMExtraS3c
import G2Num.SparseSoundS3cf
import G2Num.TransposeSoundS3c
import G2Num.ExpSoundS3c
import G2Num.SIExtraS3c

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y

open G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 MeasureTheory
open scoped InnerProductSpace

/-- the two T3 facts of G2SJ.IfaceSJ3Y as one instance argument, for the plumbing of the N = 3 stage proofs; the closed
statements take them as explicit named hypotheses and build the instance with haveI -/
class T3Iso : Prop where
  enum : stmt_stE_isEnum3
  vf : stmt_VF_encl3

namespace M

theorem get_range_map {α : Type} [Inhabited α] (F : ℕ → α) {n i : ℕ} (hi : i < n) :
    ((Array.range n).map F)[i]! = F i := by
  rw [getElem!_amap _ _ (by simp; omega), getElem!_pos (Array.range n) i (by simp; omega)]
  simp only [Array.getElem_range]

theorem hF_nonneg (iv : IvData) : 0 ≤ G2Num.L5S3.hQs3 iv := by unfold G2Num.L5S3.hQs3; positivity

/-- the hypothesis of the S0 world at N = 3, at the Spec level (setupOk of G2SJ.Spec3y; mirror is not used) -/
def HypC (iv : IvData) : Prop := iv.model = 3 ∧ DataOKS3 iv ∧ (∀ L, hRecoupling3 sixjR three0R L) ∧ setupOk iv = true

/-- the hypothesis of the L5 rows at N = 3 from HypC, with the core's configuration (s0Of iv).cf -/
theorem hyp4_of_hypC (iv : IvData) (hC : HypC iv) : G2Num.L5S3.HypS3 iv (s0Of iv).cf := by
  obtain ⟨hmod, hD, _, hset⟩ := hC
  unfold setupOk setupOkR at hset
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hset
  obtain ⟨⟨⟨_, _⟩, ⟨⟨⟨⟨⟨hA, hB⟩, hC'⟩, hj⟩, hh⟩, _⟩⟩, ⟨⟨⟨_, _⟩, _⟩, hW⟩⟩ := hset
  exact ⟨hmod, hD, hA, hB, hC', hj, hh, hW, rfl⟩

end M

namespace S0b

theorem setup_facts (iv : IvData) (h : setupOk iv = true) :
    iv.j0Exp ≤ Q ∧ iv.hExp ≤ Q ∧ (s0Of iv).hq < (s0Of iv).J0 := by
  unfold setupOk setupOkR at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨_, ⟨⟨⟨⟨⟨_, _⟩, _⟩, he⟩, hh⟩, _⟩⟩, ⟨⟨⟨_, _⟩, _⟩, hpos⟩⟩ := h
  exact ⟨he, hh, by omega⟩

theorem J0_cast (iv : IvData) (h : iv.j0Exp ≤ Q) : ((s0Of iv).J0 : ℝ) = J0S3 iv * 2 ^ Q := by
  show (((iv.j0Num : Int) * ((2 ^ (Q - iv.j0Exp) : Nat) : Int) : Int) : ℝ) = J0S3 iv * 2 ^ Q
  unfold G2Num.LinkS3c.J0S3
  push_cast
  rw [pow_sub₀ (2 : ℝ) two_ne_zero h]
  ring

theorem InI_pos (iv : IvData) (hH : HypSJ iv) {s : ℝ} (hs : InI iv s) : 0 < J0S3 iv + s := by
  obtain ⟨he, _, hlt⟩ := setup_facts iv hH.2.2.1
  have h2 : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have hJ := J0_cast iv he
  have hlt' : ((s0Of iv).hq : ℝ) < ((s0Of iv).J0 : ℝ) := by exact_mod_cast hlt
  have hs' : |s| * 2 ^ Q ≤ ((s0Of iv).hq : ℝ) := hs
  have hs1 : -(|s| * 2 ^ Q) ≤ s * 2 ^ Q := by
    have := mul_le_mul_of_nonneg_right (neg_abs_le s) h2.le
    linarith
  have hprod : 0 < (J0S3 iv + s) * 2 ^ Q := by rw [add_mul, ← hJ]; linarith
  exact (mul_pos_iff_of_pos_right h2).1 hprod

end S0b

namespace BS0

/-- HypSJ gives the S0-world hypothesis HypC -/
theorem hypC_of (iv : IvData) (hH : HypSJ iv) : M.HypC iv := by
  obtain ⟨hD, hR, hS, _⟩ := hH
  have hS' := hS
  unfold setupOk setupOkR at hS'
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hS'
  exact ⟨hS'.1.1.1, hD, hR, hS⟩

end BS0

namespace BS1

def denK (iv : IvData) (k : ℕ) : TM := vdot (s0Of iv).c (s0Of iv).VF[k]! (s0Of iv).VF[k]!

theorem den_eq (iv : IvData) (k : ℕ) (hk : k < 4) : frDen iv k = denK iv k := by
  unfold frDen s1Of frameS
  dsimp only
  rw [getElem!_amap _ _ (by simp; omega), M.get_range_map _ hk]
  rfl

theorem margin (iv : IvData) (hF : frameOk iv = true) (k : ℕ) (hk : k < 4) :
    (2 : ℤ) ^ 128 ≤ (TM.range (s0Of iv).c (denK iv k)).lo := by
  have hF' : (s1Of iv).dens.all (TM.rangePos (s0Of iv).c) = true := hF
  rw [Array.all_eq_true] at hF'
  have hsz : k < (s1Of iv).dens.size := by
    show k < (frameS (s0Of iv)).dens.size
    simp only [frameS, Array.size_map, Array.size_range]
    omega
  have h := hF' k hsz
  rw [← getElem!_pos (s1Of iv).dens k hsz] at h
  have e : (s1Of iv).dens[k]! = denK iv k := den_eq iv k hk
  rw [e] at h
  unfold TM.rangePos at h
  have h' := of_decide_eq_true h
  simpa [MARGIN] using h'

end BS1

def KindNormFacts3 : Prop :=
  ∀ J : ℝ, 0 < J → ‖Top 3 J‖ ≤ lam 3 J 1 ∧ ‖TX 3 J‖ ≤ lam 3 J 1 ∧ ‖TY 3 J‖ ≤ lam 3 J 1 ∧ ‖TXY 3 J‖ ≤ lam 3 J 1

theorem KindNormFacts3_holds : KindNormFacts3 := by
  intro J hJ
  have hN : 2 ≤ 3 := by norm_num
  have hT := norm_Top_eq_lam1 hN hJ
  refine ⟨le_of_eq hT, ?_, ?_, ?_⟩
  · rw [← hT]
    exact norm_le_of_M1 hN hJ _ (M1_TX hN hJ)
  · rw [← hT]
    exact norm_le_of_M1 hN hJ _ (M1_TY hN hJ)
  · rw [← hT]
    exact norm_le_of_M1 hN hJ _ (M1_TXY hN hJ)

end G2Num.CertSJ3Y
