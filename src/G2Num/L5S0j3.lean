/-
G2Num.L5S0j3 (kernel-only; generated; S0_3.f part 2, the model-3 delta of L5S0j): stmt_S0_vtmv2_3 from
the N = 3 statements of the S0 chain (CertStmtsS0_3: ptEncl2_3, blEncl3_3, leibniz3_3) and of L5.3 (L5StmtsF3: stmt_L53_struct3,
stmt_states3_eq): per entry Taylor of order 2 with one Lagrange point (rowF3, L5S0h3), the point family's Leibniz sums at 0 (applyK
on c0, c1, c2) and the interval family's order-3 / order-0 sums for the remainder, exactly as at N = 4.
-/
import G2Num.L5S0j
import G2Num.L5S0h3

set_option autoImplicit false

noncomputable section

namespace G2Num.Cert5c

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5

theorem SOf_m3 (iv : IvData) (h : iv.model = 3) : SOf iv = structOf3 (G2Num.StripS3.buildStruct3 iv.L P) := by
  unfold SOf; rw [h]; rfl

theorem hyp3_of_hypC3 (iv : IvData) (hC : HypC3 iv) : iv.j0Exp ≤ Q ∧ iv.hExp ≤ Q ∧ 0 < J0Q iv - hQ iv := by
  obtain ⟨_, hD, _, hset⟩ := hC
  obtain ⟨⟨he, hhe, _, _⟩, _⟩ := id hD
  refine ⟨he, hhe, ?_⟩
  unfold setupOk at hset
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hset
  exact hset.2.2

theorem inI_abs3 (iv : IvData) (hC : HypC3 iv) {t : ℝ} (ht : InI iv t) : |t| ≤ G2Num.Link5c.hF iv := by
  obtain ⟨_, hhe, _⟩ := hyp3_of_hypC3 iv hC
  have hc := hQ_cast iv hhe
  have h2 : (0 : ℝ) < 2 ^ Q := by positivity
  unfold InI at ht
  rw [hc] at ht
  exact le_of_mul_le_mul_right ht h2

theorem J0hF_pos3 (iv : IvData) (hC : HypC3 iv) : 0 < J0F iv - G2Num.Link5c.hF iv := by
  obtain ⟨he, hhe, hpos⟩ := hyp3_of_hypC3 iv hC
  have hc := hQ_cast iv hhe
  have hcl := J0Q_cast iv he
  have h2 : (0 : ℝ) < 2 ^ Q := by positivity
  have : (0 : ℝ) < ((J0Q iv - hQ iv : ℤ) : ℝ) := by exact_mod_cast hpos
  push_cast at this
  rw [hc, hcl] at this
  nlinarith

theorem pos_of_abs3 (iv : IvData) (hC : HypC3 iv) {y : ℝ} (hy : |y| ≤ G2Num.Link5c.hF iv) : 0 < J0F iv + y := by
  have := J0hF_pos3 iv hC
  rw [abs_le] at hy
  linarith [hy.1]

/-- L5.3 at the interval, N = 3: the class values, L53At3 and the composition identity in S0.3's form -/
theorem l53_at3 (iv : IvData) (hC : HypC3 iv) (hL59 : iv.L ≤ 59) (hL53 : stmt_L53_struct3) (hst : stmt_states3_eq) :
    ∃ κc : ℕ → ℝ, L53At3 iv κc ∧
      ∀ (wA wB y : ℕ → ℝ) (i : ℕ), i < nSt iv →
        facAct (SOf iv).t2 (SOf iv).off2 κc wB (facAct (SOf iv).t1 (SOf iv).off1 κc wA y) i =
          ∑ j ∈ Finset.range (nSt iv), replayInner3 (G2Num.StripS3.buildStruct3 iv.L P) (2 * iv.L) wB wA i j * y j := by
  have hmod : iv.model = 3 := hC.1
  obtain ⟨_, hT1, hT2, κ, hc1, hc2, hcomp⟩ := hL53 iv.L (by omega)
  have hn : nSt iv = (G2Num.StripS3.buildStruct3 iv.L P).nS := by
    rw [(hst iv.L P).1]
    rfl
  have hh : nHub3 iv = (G2Num.StripS3.buildStruct3 iv.L P).nH := rfl
  refine ⟨κ, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [SOf_m3 iv hmod, hn, hh]; exact hT1
  · rw [SOf_m3 iv hmod, hn, hh]; exact hT2
  · rw [SOf_m3 iv hmod]; exact hc1
  · rw [SOf_m3 iv hmod]; exact hc2
  · intro wA wB y i hi
    rw [SOf_m3 iv hmod, hn]
    rw [hn] at hi
    exact hcomp wB wA y i hi

/-- the point family's Leibniz sums at t = 0 -/
def LPf3 (iv : IvData) (κc : ℕ → ℝ) (kd : Kind) (k : ℕ) (α : ℕ → ℝ) : ℕ → ℝ :=
  leibnizR (PTOf iv) (kf1 (PTOf iv) kd) (kf2 (PTOf iv) kd) k (dRe3 iv 0) (dRe3 iv 0) (aRe3 iv (SOf iv).t1 (SOf iv).off1 κc 0)
    (aRe3 iv (SOf iv).t2 (SOf iv).off2 κc 0) α

/-- the interval family's Leibniz sums at τ -/
def LBf3 (iv : IvData) (κc : ℕ → ℝ) (kd : Kind) (k : ℕ) (τ : ℝ) (α : ℕ → ℝ) : ℕ → ℝ :=
  leibnizR (BLOf iv) (kf1 (BLOf iv) kd) (kf2 (BLOf iv) kd) k (dRe3 iv τ) (dRe3 iv τ) (aRe3 iv (SOf iv).t1 (SOf iv).off1 κc τ)
    (aRe3 iv (SOf iv).t2 (SOf iv).off2 κc τ) α

theorem LBf3_eq_LPf3 (iv : IvData) (κc : ℕ → ℝ) (kd : Kind) (k : ℕ) (hk : k ≤ 2) (α : ℕ → ℝ) (r : ℕ) :
    LBf3 iv κc kd k 0 α r = LPf3 iv κc kd k α r := by
  unfold LBf3 LPf3
  have h1 : kf1 (BLOf iv) kd = kf1 (PTOf iv) kd := by unfold kf1; rw [swap_PT_BL]
  have h2 : kf2 (BLOf iv) kd = kf2 (PTOf iv) kd := by unfold kf2; rw [swap_PT_BL]
  rw [h1, h2, leibnizR_PT_BL iv _ _ k (kf_lt _ kd).1 (kf_lt _ kd).2 hk]

/-- **stmt_S0_vtmv2_3** from the N = 3 point / interval family enclosures, S0.3 at N = 3, L5.3 at N = 3 and the state equality -/
theorem vtmv2_3_of_parts (hPT : stmt_S0_ptEncl2_3) (hBL3 : stmt_S0_blEncl3_3) (hS3 : stmt_S0_leibniz3_3)
    (hL53 : stmt_L53_struct3) (hst : stmt_states3_eq) : stmt_S0_vtmv2_3 := by
  intro iv hC hL59 hcw kinds v φ hv q hq
  obtain ⟨κc, hL, hcomp⟩ := l53_at3 iv hC hL59 hL53 hst
  have hPT := hPT iv hC κc hL
  have hBL := fun (t : ℝ) (ht : InI iv t) => hBL3 iv hC hL59 κc hL t ht
  have hLb := hS3 iv hC hcw κc hL hcomp
  obtain ⟨α0, α1, α2, h0, h1, h2, hρ⟩ := hv
  have hq' : kinds[q]! = kinds[q]! := rfl
  -- the applyK enclosures
  have hA : ∀ (x : IVec) (α : ℕ → ℝ), x.Mem (nSt iv) α → ∀ k ≤ 2,
      (((applyK (PTOf iv) x kinds #[0, 1, 2]).1[q]!)[k]!).Mem (nSt iv) (LPf3 iv κc kinds[q]! k α) := by
    intro x α hx k hk
    have hm : (#[0, 1, 2] : Array ℕ).foldl max 0 = 2 := rfl
    have := applyK_holds (PTOf iv) x kinds #[0, 1, 2] (nSt iv) (nHub3 iv) α _ _ _ _ hx (by rw [hm]; exact hPT) q hq k
      (by simp; omega)
    have hko : (#[0, 1, 2] : Array ℕ)[k]! = k := by interval_cases k <;> rfl
    rw [hko] at this
    exact this
  have hB3 : ∀ (ξ : ℕ → ℝ), (vprange (ctxOf iv) v).Mem (nSt iv) ξ → ∀ τ, InI iv τ →
      (((applyK (BLOf iv) (vprange (ctxOf iv) v) kinds #[3]).1[q]!)[0]!).Mem (nSt iv) (LBf3 iv κc kinds[q]! 3 τ ξ) := by
    intro ξ hx τ hτ
    have hm : (#[3] : Array ℕ).foldl max 0 = 3 := rfl
    have := applyK_holds (BLOf iv) _ kinds #[3] (nSt iv) (nHub3 iv) ξ _ _ _ _ hx (by rw [hm]; exact hBL τ hτ) q hq 0
      (by simp)
    exact this
  have hBR : ∀ (ρ : ℕ → ℝ), v.R.Mem (nSt iv) ρ → ∀ t, InI iv t →
      (((applyK (BLOf iv) v.R kinds #[0]).1[q]!)[0]!).Mem (nSt iv) (LBf3 iv κc kinds[q]! 0 t ρ) := by
    intro ρ hx t ht
    have hm : (#[0] : Array ℕ).foldl max 0 = 0 := rfl
    have := applyK_holds (BLOf iv) _ kinds #[0] (nSt iv) (nHub3 iv) ρ _ _ _ _ hx
      (by rw [hm]; exact opEncl_mono (hBL t ht) (by omega)) q hq 0 (by simp)
    exact this
  rw [vtmv_out _ _ _ _ _ q hq]
  refine ⟨LPf3 iv κc kinds[q]! 0 α0, fun i => LPf3 iv κc kinds[q]! 0 α1 i + LPf3 iv κc kinds[q]! 1 α0 i,
    fun i => LPf3 iv κc kinds[q]! 0 α2 i + LPf3 iv κc kinds[q]! 1 α1 i + LPf3 iv κc kinds[q]! 2 α0 i / 2,
    hA _ _ h0 0 (by omega), IVec.mem_add (hA _ _ h1 0 (by omega)) (hA _ _ h0 1 (by omega)),
    IVec.mem_add (IVec.mem_add (hA _ _ h2 0 (by omega)) (hA _ _ h1 1 (by omega))) (IVec.mem_divN 2 (by omega) (hA _ _ h0 2 (by omega))),
    ?_⟩
  intro t ht
  obtain ⟨ρt, hρt, hφ⟩ := hρ t ht
  have hta := inI_abs3 iv hC ht
  -- the polynomial part at s = t
  set pt : ℕ → ℝ := fun j => α0 j + α1 j * t + α2 j * t ^ 2 with hpt
  have hvp : (vprange (ctxOf iv) v).Mem (nSt iv) pt := mem_vprange h0 h1 h2 ht
  -- Taylor per entry
  have hU : IsOpen {y : ℝ | 0 < J0F iv + y} := isOpen_lt continuous_const (continuous_const.add continuous_id)
  have hsub : Set.uIcc 0 t ⊆ {y : ℝ | 0 < J0F iv + y} := by
    intro y hy
    have hyt : |y| ≤ |t| := abs_le_of_uIcc0 hy
    exact pos_of_abs3 iv hC (le_trans hyt hta)
  have htay : ∀ i (hi : i < nSt iv), ∃ τ ∈ Set.uIcc 0 t,
      rowF3 iv kinds[q]! pt i hi t = rowF3 iv kinds[q]! pt i hi 0 + iteratedDeriv 1 (rowF3 iv kinds[q]! pt i hi) 0 * t +
        iteratedDeriv 2 (rowF3 iv kinds[q]! pt i hi) 0 / 2 * t ^ 2 + iteratedDeriv 3 (rowF3 iv kinds[q]! pt i hi) τ / 6 * t ^ 3 :=
    fun i hi => taylor3 hU (fun y hy => (rowF3_contDiffAt iv kinds[q]! pt i hi hy).contDiffWithinAt) hsub
  let τ : ℕ → ℝ := fun i => if hi : i < nSt iv then Classical.choose (htay i hi) else 0
  have hτ : ∀ i (hi : i < nSt iv), τ i ∈ Set.uIcc 0 t ∧
      rowF3 iv kinds[q]! pt i hi t = rowF3 iv kinds[q]! pt i hi 0 + iteratedDeriv 1 (rowF3 iv kinds[q]! pt i hi) 0 * t +
        iteratedDeriv 2 (rowF3 iv kinds[q]! pt i hi) 0 / 2 * t ^ 2 + iteratedDeriv 3 (rowF3 iv kinds[q]! pt i hi) (τ i) / 6 * t ^ 3 := by
    intro i hi
    have := Classical.choose_spec (htay i hi)
    simp only [τ, dif_pos hi]
    exact this
  have hInIτ : ∀ i (hi : i < nSt iv), InI iv (τ i) := by
    intro i hi
    have h1 := abs_le_of_uIcc0 (hτ i hi).1
    unfold InI
    have h2 : (0 : ℝ) ≤ 2 ^ Q := by positivity
    nlinarith
  have hInI0 : InI iv 0 := by unfold InI; simp; exact_mod_cast hF_nonneg iv
  -- the derivatives at 0 and at τ_i
  have hd : ∀ k ≤ 2, ∀ i (hi : i < nSt iv), iteratedDeriv k (rowF3 iv kinds[q]! pt i hi) 0 =
      LPf3 iv κc kinds[q]! k α0 i + t * LPf3 iv κc kinds[q]! k α1 i + t ^ 2 * LPf3 iv κc kinds[q]! k α2 i := by
    intro k hk i hi
    have := hLb kinds[q]! pt k (by omega) 0 hInI0 i hi
    unfold rowF3
    rw [this]
    change LBf3 iv κc kinds[q]! k 0 pt i = _
    rw [LBf3_eq_LPf3 iv κc kinds[q]! k hk]
    exact leibnizR_poly _ _ _ _ _ _ _ _ α0 α1 α2 t i
  have hd3 : ∀ i (hi : i < nSt iv), iteratedDeriv 3 (rowF3 iv kinds[q]! pt i hi) (τ i) = LBf3 iv κc kinds[q]! 3 (τ i) pt i := by
    intro i hi
    exact hLb kinds[q]! pt 3 le_rfl (τ i) (hInIτ i hi) i hi
  -- the remainder's enclosures
  have ha3 : (((applyK (BLOf iv) (vprange (ctxOf iv) v) kinds #[3]).1[q]!)[0]!).Mem (nSt iv)
      (fun i => LBf3 iv κc kinds[q]! 3 (τ i) pt i) :=
    mem_of_pointwise _ (hB3 pt hvp 0 hInI0) (fun i hi => ⟨_, hB3 pt hvp (τ i) (hInIτ i hi), rfl⟩)
  have hR0 := IVec.mem_add (IVec.mem_add (IVec.mem_add (hA _ _ h2 1 (by omega)) (IVec.mem_divN 2 (by omega) (hA _ _ h1 2 (by omega))))
    (mem_tballP (IVec.mem_divN 2 (by omega) (hA _ _ h2 2 (by omega))) ht)) (IVec.mem_divN 6 (by omega) ha3)
  have hrow : ∀ i (hi : i < nSt iv), (∑ j : Fin (nSt iv), Xtil3 iv kinds[q]! t ⟨i, hi⟩ j * φ t j.val) =
      rowF3 iv kinds[q]! pt i hi t + rowF3 iv kinds[q]! ρt i hi t * t ^ 3 := by
    intro i hi
    unfold rowF3
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [hφ j.val j.isLt]
    simp only [pt]
    ring
  by_cases hRz : v.R.isZero = true
  · -- no remainder vector: ρt vanishes on the cut states
    have hz := IVec.isZero_mem hRz hρt
    simp only [hRz, Bool.not_true, Bool.false_eq_true, if_false]
    refine ⟨_, hR0, fun i hi => ?_⟩
    rw [dif_pos hi, hrow i hi]
    have h0r : rowF3 iv kinds[q]! ρt i hi t = 0 := by
      unfold rowF3
      apply Finset.sum_eq_zero
      intro j _
      rw [hz j.val j.isLt, mul_zero]
    obtain ⟨_, hT⟩ := hτ i hi
    rw [h0r, hT, hd 1 (by omega) i hi, hd 2 (by omega) i hi, hd3 i hi]
    have e0 : rowF3 iv kinds[q]! pt i hi 0 = LPf3 iv κc kinds[q]! 0 α0 i + t * LPf3 iv κc kinds[q]! 0 α1 i +
        t ^ 2 * LPf3 iv κc kinds[q]! 0 α2 i := by
      have := hd 0 (by omega) i hi
      simpa using this
    rw [e0]
    ring
  · have hRz' : v.R.isZero = false := by simpa using hRz
    simp only [hRz', Bool.not_false, if_true]
    refine ⟨_, IVec.mem_add hR0 (hBR ρt hρt t ht), fun i hi => ?_⟩
    rw [dif_pos hi, hrow i hi]
    have hrr : rowF3 iv kinds[q]! ρt i hi t = LBf3 iv κc kinds[q]! 0 t ρt i := by
      have := hLb kinds[q]! ρt 0 (by omega) t ht i hi
      rw [iteratedDeriv_zero] at this
      unfold rowF3 LBf3
      exact this
    obtain ⟨_, hT⟩ := hτ i hi
    rw [hrr, hT, hd 1 (by omega) i hi, hd 2 (by omega) i hi, hd3 i hi]
    have e0 : rowF3 iv kinds[q]! pt i hi 0 = LPf3 iv κc kinds[q]! 0 α0 i + t * LPf3 iv κc kinds[q]! 0 α1 i +
        t ^ 2 * LPf3 iv κc kinds[q]! 0 α2 i := by
      have := hd 0 (by omega) i hi
      simpa using this
    rw [e0]
    ring

end G2Num.Cert5c

#print axioms G2Num.Cert5c.vtmv2_3_of_parts
