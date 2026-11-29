/- generated from G2SJ.S2n3 f90149a8 (re-pointed: Stage3b -> Stage3by, Spec3c -> Spec3y; namespace G2Num.CertSJ3Y) -/
/-
G2SJ.S2n3 (kernel-only; stage S2 of the small-J skeleton, N = 3): **stmt_S2_lam5** from the operator-family statements S0b
(applyK, Taylor form, symmetry) and S0c (dense columns) and the frame statement S1 (the exports at t = 0), through S2_core.
-/
import G2SJ.S2m3y

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y

open G2Num.PilotS3c

/-- the derivatives of a symmetric family are symmetric -/
theorem XD_symm (iv : IvData) (hsym : ∀ (t : ℝ) (i j : Fin (nSt iv)), Xtil iv .S t i j = Xtil iv .S t j i) (n : ℕ)
    (τ : ℝ) (i j : Fin (nSt iv)) : XD iv n τ i j = XD iv n τ j i := by
  simp only [XD]
  have : (fun s => Xtil iv .S s i j) = (fun s => Xtil iv .S s j i) := funext (fun s => hsym s i j)
  rw [this]

theorem dotR_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : dotR x (M.mulVec x) = qf M x := by
  simp only [dotR, qf, Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a _; apply Finset.sum_congr rfl; intro b _; ring

/-- **S2** -/
theorem S2_holds (h0b : stmt_S0_applyK) (h0c : stmt_S0_dense) (h1 : stmt_S1_frame) : stmt_S2_lam5 := by
  intro iv hH hfr hpt t ht
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  obtain ⟨hsym, hpt2, hbl, htay⟩ := h0b iv hH
  have hdn := h0c iv hH
  have hok : (pointSt (s0Of iv) (s1Of iv)).ok = true := hpt
  have hp := ptOk_of _ _ hok
  have hV := hp.vsh
  show eigR (Xtil iv .S t) 4 ≤ (((pointSt (s0Of iv) (s1Of iv)).lam5 : ℤ) : ℝ) / 2 ^ Q
  have hPhs : ∀ k < 4, ((pmPhv (s0Of iv))[k]!).Mem (pmN (s0Of iv)) (PhR (s0Of iv) k) := by
    intro k hk
    have hk' : k < (pmPhi (s0Of iv)).size := by rw [hp.phsz]; exact hk
    have e : (pmPhv (s0Of iv))[k]! = IVec.ofPoint (pmPhi (s0Of iv))[k]! := by
      simp only [pmPhv]; exact getElem!_amap _ _ hk'
    rw [e, ← hp.phent k hk]
    exact IVec.mem_ofPoint _
  have hact : ∀ k < pmM (s0Of iv), (((applyK (s0Of iv).PT (pmVv (s0Of iv))[k]! #[.S] #[0]).1[0]!)[0]!).Mem
      (pmN (s0Of iv)) (fun i => if h : i < pmN (s0Of iv) then ∑ j : Fin (pmN (s0Of iv)),
        XD iv 0 0 ⟨i, h⟩ j * ((((s0Of iv).Vm[k]!)[j.val]! : ℝ) / 2 ^ P) else 0) := by
    intro k hk
    have hk' : k < (s0Of iv).Vm.size := hk
    have e : (pmVv (s0Of iv))[k]! = IVec.ofPoint (s0Of iv).Vm[k]! := by
      simp only [pmVv]; exact getElem!_amap _ _ hk'
    have hm : ((pmVv (s0Of iv))[k]!).Mem (pmN (s0Of iv)) (fun i => (((s0Of iv).Vm[k]!)[i]! : ℝ) / 2 ^ P) := by
      rw [e, ← hV k hk]; exact IVec.mem_ofPoint _
    exact hpt2 _ _ hm 0 (by norm_num)
  have hBe : ∀ k < 4, ((pmB (s0Of iv))[k]!).Mem (pmN (s0Of iv)) (BR (s0Of iv) (XD iv 1 0) k) := by
    intro k hk
    have e : (pmB (s0Of iv))[k]! = ((applyK (s0Of iv).PT (pmPhv (s0Of iv))[k]! #[.S] #[1]).1[0]!)[0]! := by
      simp only [pmB]; rw [range4_get _ k hk]
    rw [e]
    exact hpt2 _ _ (hPhs k hk) 1 (by norm_num)
  have hht : |t| ≤ ((s0Of iv).c.h : ℝ) / 2 ^ Q := by rw [le_div_iff₀ hQ]; exact ht
  have hvf : ∀ k < 4, ∀ i : Fin (nSt iv), vFr iv k 0 i = PhR (s0Of iv) k i.val := by
    intro k hk i
    have hk' : k < (s0Of iv).V.size := by
      have := hp.phsz; simp only [pmPhi, Array.size_map] at this; omega
    have e : (pmPhi (s0Of iv))[k]! = ((s0Of iv).V[k]!)[0]! := by simp only [pmPhi]; exact getElem!_amap _ _ hk'
    simp only [vFr, PhR, e, mul_zero, zero_pow (two_ne_zero), add_zero]
  have hX0 : ∀ i j : Fin (nSt iv), Xtil iv .S 0 i j = XD iv 0 0 i j := by
    intro i j; simp only [XD, iteratedDeriv_zero]
  have htay2 : ∀ x : Fin (nSt iv) → ℝ, ∃ τ, InI iv τ ∧ qf (Xtil iv .S t) x = qf (XD iv 0 0) x + t * qf (XD iv 1 0) x +
      t ^ 2 / 2 * qf (XD iv 2 0) x + t ^ 3 / 6 * qf (XD iv 3 τ) x := by
    intro x
    obtain ⟨τ, hτ, he⟩ := htay t ht x
    refine ⟨τ, hτ, ?_⟩
    rw [dotR_mulVec, dotR_mulVec, dotR_mulVec, dotR_mulVec, dotR_mulVec] at he
    exact he
  apply S2_core (s0Of iv) (s1Of iv) hok (Xtil iv .S t) (XD iv 0 0) (XD iv 1 0) (XD iv 2 0) (XD iv 3)
    (hsym t) (XD_symm iv hsym 1 0) (XD_symm iv hsym 2 0) (fun τ => XD_symm iv hsym 3 τ)
    ⟨XD_symm iv hsym 0 0, fun s hs => (hdn s hs).1, hact⟩ (fun s hs => (hdn s hs).2) hBe hPhs
    (fun y hy => hpt2 _ y (box_mem _ y hy) 2 le_rfl) t hht
  · intro x
    obtain ⟨τ, hτ, he⟩ := htay2 x
    exact ⟨τ, he, fun y hy => hbl _ y (box_mem _ y hy) τ hτ⟩
  · intro k hk
    have h := (h1 iv hH hfr k hk).2.2.2.1
    have hXm : Xtil iv .S 0 = XD iv 0 0 := by ext i j; exact hX0 i j
    have hvm : vFr iv k 0 = fun i => PhR (s0Of iv) k i.val := funext (hvf k hk)
    rw [hXm, hvm] at h
    simp only [normR, dotR] at h
    have e2 : ((frR0 iv k : ℤ) : ℝ) = (((s1Of iv).r0s[k]! : ℤ) : ℝ) := rfl
    have e3 : ((frMu iv k : ℤ) : ℝ) = (((s1Of iv).mus[k]! : ℤ) : ℝ) := rfl
    rw [e2, e3] at h
    refine le_trans (le_of_eq ?_) h
    congr 1
    apply Finset.sum_congr rfl; intro i _
    simp only [Matrix.mulVec, dotProduct]
    have hS : (∑ x : Fin (nSt iv), XD iv 0 0 i x * PhR (s0Of iv) k x.val) =
        ∑ x : Fin (pmN (s0Of iv)), XD iv 0 0 i x * PhR (s0Of iv) k x.val := rfl
    rw [hS]
    ring
  · intro k hk
    have h := (h1 iv hH hfr k hk).2.2.2.2
    simp only [dotR, hvf k hk] at h
    have e2 : ((frDen0 iv k : ℤ) : ℝ) = (((s1Of iv).den0s[k]! : ℤ) : ℝ) := rfl
    rw [e2] at h
    refine le_trans h (le_of_eq ?_)
    apply Finset.sum_congr rfl; intro i _; ring
  · rfl

end G2Num.CertSJ3Y
