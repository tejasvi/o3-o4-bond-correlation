/- patched from CertS6aH.lean 2b82e152 with (2 replacements) -/
/- generated from G2Num.SJ4.CertS6aH 5fbffd9b (N = 4 -> N = 3 renames in code; comments are the N = 4 text; tier T1) -/
/-
G2Num.SJ4.CertS6aH (S6 of the small-J cert chain, N = 4, over G2SJ.Spec4h, part 1): the frame Gram deviation.
Port of G2S4a.CertS6c (core 5c) to the staged small-J core. At a t of a certified interval,
√(Σ_{k,l<4} (⟨v̂_k, v̂_l⟩ - δ_kl)²) ≤ ef/2^Q. Entry (k, l) is held by the Taylor model g_kl of stage 6 (vdot of the frames
times the two invsqrt norms, minus 1 on the diagonal; encl_vdot, encl_invsqrt with frameOk's margin BS1.margin, the frame
enclosure S3L.frame_encl), so g_kl(t)² ≤ umul(mg_kl, mg_kl)/2^Q; ef2 is the sum of the sixteen terms and ef = ⌈√ef2⌉.
The stage-6 record enters through ef_rec at symbolic arguments.
-/
import G2Num.SJ3Y.CertS5H

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.P6

variable [T3Iso]

open G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 MeasureTheory
open scoped InnerProductSpace

/-! ### the stage-6 record (symbolic arguments) -/

/-- the magnitude bound of entry (k, l) of the Gram deviation (the lets g0, gg, mg of anglesS) -/
def mgR (r : R0) (f : R1) (k l : ℕ) : Int :=
  let g0 := TM.mul r.c (TM.mul r.c (vdot r.c r.VF[k]! r.VF[l]!) (f.dens.map (TM.invsqrt r.c))[k]!)
    (f.dens.map (TM.invsqrt r.c))[l]!
  let gg := if k == l then g0 - TM.ofSI 1 else g0
  ((max (TM.lower r.c gg).natAbs (TM.upper r.c gg).natAbs : Nat) : Int)

theorem ef_rec (r : R0) (f : R1) (g : R3) (s : R5) :
    (anglesS r f g s).ef = (SI.sqrt (SI.pt ((List.range' 0 4).foldl (fun a k => (List.range' 0 4).foldl (fun a l =>
      a + umul (mgR r f k l) (mgR r f k l)) a) 0))).hi := by
  unfold anglesS mgR
  rfl

/-- the sum ef2 of stage 6 at an interval -/
def ef2R (iv : IvData) : Int :=
  (List.range' 0 4).foldl (fun a k => (List.range' 0 4).foldl (fun a l =>
    a + umul (mgR (s0Of iv) (s1Of iv) k l) (mgR (s0Of iv) (s1Of iv) k l)) a) 0

theorem ef_eq (iv : IvData) : efOf iv = (SI.sqrt (SI.pt (ef2R iv))).hi :=
  ef_rec (s0Of iv) (s1Of iv) (s3Of iv) (s5Of iv)

theorem ef2R_sum (iv : IvData) :
    (ef2R iv : ℝ) = ∑ k ∈ Finset.range 4, ∑ l ∈ Finset.range 4,
      (umul (mgR (s0Of iv) (s1Of iv) k l) (mgR (s0Of iv) (s1Of iv) k l) : ℝ) := by
  have hr : List.range' 0 4 = [0, 1, 2, 3] := rfl
  unfold ef2R
  rw [hr]
  simp only [List.foldl_cons, List.foldl_nil, Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast
  ring

/-! ### entry (k, l) at an interval -/

def g0S (iv : IvData) (k l : ℕ) : TM :=
  TM.mul (s0Of iv).c (TM.mul (s0Of iv).c (vdot (s0Of iv).c (s0Of iv).VF[k]! (s0Of iv).VF[l]!)
    (TM.invsqrt (s0Of iv).c (BS1.denK iv k))) (TM.invsqrt (s0Of iv).c (BS1.denK iv l))
def gS (iv : IvData) (k l : ℕ) : TM := if k == l then g0S iv k l - TM.ofSI 1 else g0S iv k l
def mgS (iv : IvData) (k l : ℕ) : ℤ :=
  ((max (TM.lower (s0Of iv).c (gS iv k l)).natAbs (TM.upper (s0Of iv).c (gS iv k l)).natAbs : ℕ) : ℤ)

theorem nrm2_get (iv : IvData) {k : ℕ} (hk : k < 4) :
    ((s1Of iv).dens.map (TM.invsqrt (s0Of iv).c))[k]! = TM.invsqrt (s0Of iv).c (BS1.denK iv k) := by
  rw [getElem!_amap _ _ (by rw [P14.dens_size iv]; exact hk)]
  exact congrArg (TM.invsqrt (s0Of iv).c) (BS1.den_eq iv k hk)

theorem mgR_eq (iv : IvData) {k l : ℕ} (hk : k < 4) (hl : l < 4) : mgR (s0Of iv) (s1Of iv) k l = mgS iv k l := by
  unfold mgR mgS gS g0S
  dsimp only
  rw [nrm2_get iv hk, nrm2_get iv hl]

theorem dotR_vhat (iv : IvData) (k l : ℕ) (t : ℝ) :
    dotR (vhat iv k t) (vhat iv l t) =
      dotR (vFr iv k t) (vFr iv l t) * (1 / Real.sqrt (dotR (vFr iv k t) (vFr iv k t))) *
        (1 / Real.sqrt (dotR (vFr iv l t) (vFr iv l t))) := by
  unfold dotR vhat normR dotR
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem natAbs_cast_real (a : ℤ) : ((a.natAbs : ℕ) : ℝ) = |(a : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

/-- entry (k, l) of the Gram deviation against its magnitude bound -/
theorem gram_term (h1 : stmt_S1_frame) {iv : IvData} (hH : HypSJ iv) (hfr : frameOk iv = true) {t : ℝ}
    (ht : InI iv t) {k l : ℕ} (hk : k < 4) (hl : l < 4) :
    (dotR (vhat iv k t) (vhat iv l t) - if k = l then 1 else 0) ^ 2 ≤
      (umul (mgR (s0Of iv) (s1Of iv) k l) (mgR (s0Of iv) (s1Of iv) k l) : ℝ) / 2 ^ Q := by
  rw [mgR_eq iv hk hl]
  have hQp : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have hh : 0 ≤ (s0Of iv).hq := M.hF_nonneg iv
  have hV : ∀ j < 4, VT.Encl (s0Of iv).hq ((s0Of iv).VF[j]!) (nSt iv) (G2Num.CertSJ3Y.vFrN iv j) := fun j hj =>
    T3Iso.vf iv hH j hj
  have hv := encl_vdot (hV k hk) (hV l hl)
  have hdk : ∀ j < 4, (BS1.denK iv j).Encl (s0Of iv).hq (fun τ => dotR (vFr iv j τ) (vFr iv j τ)) := fun j hj => by
    rw [← BS1.den_eq iv j hj]
    exact (h1 iv hH hfr j hj).1
  have hnk := TM.encl_invsqrt hh (hdk k hk) (BS1.margin iv hfr k hk)
  have hnl := TM.encl_invsqrt hh (hdk l hl) (BS1.margin iv hfr l hl)
  have hg0 : (g0S iv k l).Encl (s0Of iv).hq (fun τ =>
      (∑ i ∈ Finset.range (nSt iv), G2Num.CertSJ3Y.vFrN iv k τ i * G2Num.CertSJ3Y.vFrN iv l τ i) *
        (1 / Real.sqrt (dotR (vFr iv k τ) (vFr iv k τ))) * (1 / Real.sqrt (dotR (vFr iv l τ) (vFr iv l τ)))) :=
    TM.encl_mul (TM.encl_mul hv hnk) hnl
  have hsum : ∀ τ, (∑ i ∈ Finset.range (nSt iv), G2Num.CertSJ3Y.vFrN iv k τ i * G2Num.CertSJ3Y.vFrN iv l τ i) =
      dotR (vFr iv k τ) (vFr iv l τ) := fun τ => by
    unfold dotR
    rw [← Fin.sum_univ_eq_sum_range (fun i => G2Num.CertSJ3Y.vFrN iv k τ i * G2Num.CertSJ3Y.vFrN iv l τ i)]
    rfl
  -- the enclosed value at t
  have hg : ∃ φ : ℝ → ℝ, (gS iv k l).Encl (s0Of iv).hq φ ∧
      φ t = dotR (vhat iv k t) (vhat iv l t) - if k = l then 1 else 0 := by
    by_cases hkl : k = l
    · refine ⟨fun τ => (∑ i ∈ Finset.range (nSt iv), G2Num.CertSJ3Y.vFrN iv k τ i * G2Num.CertSJ3Y.vFrN iv l τ i) *
          (1 / Real.sqrt (dotR (vFr iv k τ) (vFr iv k τ))) * (1 / Real.sqrt (dotR (vFr iv l τ) (vFr iv l τ))) - 1,
        ?_, ?_⟩
      · have e : gS iv k l = TM.sub (g0S iv k l) (TM.ofSI 1) := by
          unfold gS
          rw [if_pos (by simp [hkl])]
          rfl
        rw [e]
        exact TM.encl_sub hg0 (TM.encl_ofSI _ mem_one')
      · show _ - 1 = _
        rw [if_pos hkl, hsum, dotR_vhat]
    · refine ⟨fun τ => (∑ i ∈ Finset.range (nSt iv), G2Num.CertSJ3Y.vFrN iv k τ i * G2Num.CertSJ3Y.vFrN iv l τ i) *
          (1 / Real.sqrt (dotR (vFr iv k τ) (vFr iv k τ))) * (1 / Real.sqrt (dotR (vFr iv l τ) (vFr iv l τ))),
        ?_, ?_⟩
      · have e : gS iv k l = g0S iv k l := by
          unfold gS
          rw [if_neg (by simp [hkl])]
        rw [e]
        exact hg0
      · beta_reduce
        rw [if_neg hkl, sub_zero, hsum, dotR_vhat]
  obtain ⟨φ, hφ, hφt⟩ := hg
  have hlo : (TM.lower (s0Of iv).c (gS iv k l) : ℝ) ≤ φ t * 2 ^ Q := TM.lower_le hφ ht
  have hup : φ t * 2 ^ Q ≤ (TM.upper (s0Of iv).c (gS iv k l) : ℝ) := TM.le_upper hφ ht
  rw [← hφt]
  have hmg : |φ t| * 2 ^ Q ≤ (mgS iv k l : ℝ) := by
    unfold mgS
    rw [Int.cast_natCast, Nat.cast_max, natAbs_cast_real, natAbs_cast_real]
    rw [← abs_of_pos hQp, ← abs_mul]
    rcases abs_cases (φ t * 2 ^ Q) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
      exact le_trans (le_abs_self _) (le_trans (abs_le_abs hup (by linarith)) (le_max_right _ _))
    · rw [h]
      have : -(φ t * 2 ^ Q) ≤ |(TM.lower (s0Of iv).c (gS iv k l) : ℝ)| := by
        rw [abs_of_neg (lt_of_le_of_lt hlo (by linarith))]
        linarith
      exact le_trans this (le_max_left _ _)
  have hmg0 : (0 : ℝ) ≤ (mgS iv k l : ℝ) := le_trans (mul_nonneg (abs_nonneg _) hQp.le) hmg
  have hcd : ((mgS iv k l * mgS iv k l : ℤ) : ℝ) / 2 ^ Q ≤ (umul (mgS iv k l) (mgS iv k l) : ℝ) := le_cdQ _
  rw [Int.cast_mul] at hcd
  have hsq : φ t ^ 2 * (2 ^ Q * 2 ^ Q) ≤ (mgS iv k l : ℝ) * (mgS iv k l : ℝ) := by
    have := mul_le_mul hmg hmg (mul_nonneg (abs_nonneg _) hQp.le) hmg0
    nlinarith [sq_abs (φ t)]
  rw [le_div_iff₀ hQp]
  rw [div_le_iff₀ hQp] at hcd
  nlinarith

/-- ★ S6, conjunct 1: the frame Gram deviation -/
theorem gram_pt (h1 : stmt_S1_frame) {iv : IvData} (hH : HypSJ iv) (hfr : frameOk iv = true) {t : ℝ}
    (ht : InI iv t) :
    Real.sqrt (∑ k : Fin 4, ∑ l : Fin 4, (dotR (vhat iv k t) (vhat iv l t) - if k = l then 1 else 0) ^ 2) ≤
      (efOf iv : ℝ) / 2 ^ Q := by
  have hfin : ∑ k : Fin 4, ∑ l : Fin 4, (dotR (vhat iv k t) (vhat iv l t) - if k = l then 1 else 0) ^ 2 =
      ∑ k ∈ Finset.range 4, ∑ l ∈ Finset.range 4,
        (dotR (vhat iv k t) (vhat iv l t) - if k = l then 1 else 0) ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => ∑ l ∈ Finset.range 4,
      (dotR (vhat iv k t) (vhat iv l t) - if k = l then 1 else 0) ^ 2)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Fin.sum_univ_eq_sum_range (fun l => (dotR (vhat iv k t) (vhat iv l t) - if (k : ℕ) = l then 1 else 0) ^ 2)]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Fin.ext_iff]
  have hsum : ∑ k : Fin 4, ∑ l : Fin 4, (dotR (vhat iv k t) (vhat iv l t) - if k = l then 1 else 0) ^ 2 ≤
      (ef2R iv : ℝ) / 2 ^ Q := by
    rw [hfin, ef2R_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun k hk => ?_
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun l hl =>
      gram_term h1 hH hfr ht (Finset.mem_range.mp hk) (Finset.mem_range.mp hl)
  have hnn : 0 ≤ ∑ k : Fin 4, ∑ l : Fin 4, (dotR (vhat iv k t) (vhat iv l t) - if k = l then 1 else 0) ^ 2 :=
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg _
  have hef2 : 0 ≤ (ef2R iv : ℝ) / 2 ^ Q := le_trans hnn hsum
  rw [ef_eq]
  exact le_trans (Real.sqrt_le_sqrt hsum) (P5.divQ_le_of_mem (SI.mem_sqrt (SI.mem_pt (ef2R iv)) hef2))

end G2Num.CertSJ3Y.P6

#print axioms G2Num.CertSJ3Y.P6.gram_pt
