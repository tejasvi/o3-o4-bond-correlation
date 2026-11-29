/-
G2NumX.S4cTailsB (L5.4 op mode for the small-J core c, third part): `epsVS_holds`, `dTXS_holds`, `dTXYS_holds`.
The ok flag of truncConstsOp gives the two geometric-ratio checks of the vertical tails (peel8: the first two of its eight
conjuncts); with G2NumX.S4cTails the core's tail and tail1 enclose numbers T ≥ τ and T1 ≥ τ' at every J of the interval, and the
three constants are the core's products, monotone in k_0, e^J, τ and τ'.
-/
import G2NumX.S4cTails

set_option autoImplicit false
set_option exponentiation.threshold 1024

noncomputable section

namespace G2Num.L5S

open G2S4a G2Kernel G2Num.PilotS4c

theorem peel8 {o1 o2 o3 o4 o5 o6 d1 d2 : Bool} (h : (o1 && o2 && o3 && o4 && o5 && o6 && d1 && d2) = true) :
    o1 = true ∧ o2 = true := by
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2⟩

theorem tc_okS_tails (cf : Cfg) (ks : Array SI) (BI : BTab) (Ja Jl : SI) (h : (truncConstsOp cf ks BI Ja Jl).ok = true) :
    (m2S cf * m2S cf * krS cf Ja).hi < SQ ∧ (m2S cf * m2S cf * krS cf Ja * rq1S cf).hi < SQ := by
  obtain ⟨h1, h2⟩ := peel8 h
  exact ⟨of_decide_eq_true h1, of_decide_eq_true h2⟩

/-- the enclosures of the core's tails and the bounds they give for τ and τ' -/
theorem tails_common {iv : IvData} {cf : Cfg} (hH : HypS iv cf) (hok : (tcOfS iv cf).ok = true) {J : ℝ}
    (hJ : J ∈ IvlS iv) :
    ∃ T T1 : ℝ, (tailS cf (ksOfS iv cf) (SI.pt (J0Qs iv + hQs iv))).1.Mem T ∧ ktail 4 J iv.L ≤ T ∧
      (tail1S cf (ksOfS iv cf) (SI.pt (J0Qs iv + hQs iv)) (SI.pt (J0Qs iv - hQs iv))).1.Mem T1 ∧
      dktail 4 J iv.L ≤ T1 := by
  have hks := ksS_holds iv cf hH
  obtain ⟨_, _, _, _, _, he, hhe, hpos, hcf⟩ := hH
  have hLL : cf.LL = iv.L := by unfold Cfg.LL; exact hcf
  have hAE : cf.AE = iv.L + 20 := by unfold Cfg.AE; omega
  have hcl := J0Qs_cast iv he
  have hch := hQs_cast iv hhe
  obtain ⟨hJl, _⟩ := endpointsS_pos he hhe hpos
  have hJ0 : 0 < J := lt_of_lt_of_le hJl hJ.1
  have hJJ : J ≤ G2Num.Link5c.J0S iv + G2Num.Link5c.hS iv := hJ.2
  have hJaM : (SI.pt (J0Qs iv + hQs iv)).Mem (G2Num.Link5c.J0S iv + G2Num.Link5c.hS iv) := by
    have := SI.mem_pt (J0Qs iv + hQs iv)
    have e : ((J0Qs iv + hQs iv : ℤ) : ℝ) / 2 ^ Q = G2Num.Link5c.J0S iv + G2Num.Link5c.hS iv := by
      push_cast; rw [hcl, hch, QS_eq]; field_simp
    rwa [e] at this
  have hJlM : (SI.pt (J0Qs iv - hQs iv)).Mem (G2Num.Link5c.J0S iv - G2Num.Link5c.hS iv) := by
    have := SI.mem_pt (J0Qs iv - hQs iv)
    have e : ((J0Qs iv - hQs iv : ℤ) : ℝ) / 2 ^ Q = G2Num.Link5c.J0S iv - G2Num.Link5c.hS iv := by
      push_cast; rw [hcl, hch, QS_eq]; field_simp
    rwa [e] at this
  unfold tcOfS at hok
  obtain ⟨hq1, hq2⟩ := tc_okS_tails _ _ _ _ _ hok
  have h2Q : (0 : ℝ) < 2 ^ Q := by positivity
  have hofpos : ∀ n : ℤ, 0 < n → 0 < (SI.ofInt n).lo := fun n hn => by
    show 0 < n * SQ; exact mul_pos hn SQ_pos
  have hAEpos : (0 : ℤ) < (cf.AE : ℤ) := by rw [hAE]; push_cast; omega
  have hm2 : (m2S cf).Mem ((((cf.AE : ℤ) + 2 : ℤ) : ℝ) / (((cf.AE : ℤ) + 1 : ℤ) : ℝ)) :=
    SI.mem_div (SI.mem_ofInt _) (SI.mem_ofInt _) (Or.inl (hofpos _ (by omega)))
  have hkr : (krS cf (SI.pt (J0Qs iv + hQs iv))).Mem
      ((G2Num.Link5c.J0S iv + G2Num.Link5c.hS iv) / ((2 * (cf.AE : ℤ) + 3 : ℤ) : ℝ)) :=
    SI.mem_div hJaM (SI.mem_ofInt _) (Or.inl (hofpos _ (by omega)))
  have hrq : (rq1S cf).Mem ((((cf.AE : ℤ) + 1 : ℤ) : ℝ) / ((cf.AE : ℤ) : ℝ)) :=
    SI.mem_div (SI.mem_ofInt _) (SI.mem_ofInt _) (Or.inl (hofpos _ hAEpos))
  set q : ℝ := ((cf.AE : ℝ) + 2) / ((cf.AE : ℝ) + 1) * (((cf.AE : ℝ) + 2) / ((cf.AE : ℝ) + 1)) *
    ((G2Num.Link5c.J0S iv + G2Num.Link5c.hS iv) / (2 * (cf.AE : ℝ) + 3)) with hq_def
  set q1 : ℝ := q * (((cf.AE : ℝ) + 1) / (cf.AE : ℝ)) with hq1_def
  have hqM : (m2S cf * m2S cf * krS cf (SI.pt (J0Qs iv + hQs iv))).Mem q := by
    have := SI.mem_mul (SI.mem_mul hm2 hm2) hkr
    push_cast at this
    exact this
  have hq1M : (m2S cf * m2S cf * krS cf (SI.pt (J0Qs iv + hQs iv)) * rq1S cf).Mem q1 := by
    have := SI.mem_mul hqM hrq
    push_cast at this
    exact this
  have hlt : ∀ (X : SI) (x : ℝ), X.Mem x → X.hi < SQ → x < 1 := fun X x hX hXq => by
    have h3 : (X.hi : ℝ) < 2 ^ Q := by rw [← SQ_cast]; exact_mod_cast hXq
    exact (mul_lt_iff_lt_one_left h2Q).mp (lt_of_le_of_lt hX.2 h3)
  have hqlt := hlt _ _ hqM hq1
  have hq1lt := hlt _ _ hq1M hq2
  have hLA : cf.LL + 1 ≤ cf.AE := by omega
  have hn : 0 < cf.AE - cf.LL := by omega
  have hidx : cf.LL + 1 + (cf.AE - cf.LL - 1) = cf.AE := by omega
  have hJlpos : 0 < (SI.pt (J0Qs iv - hQs iv)).lo := by show 0 < J0Qs iv - hQs iv; exact hpos
  have hF : ∀ i < cf.AE - cf.LL, (sqS (cf.LL + 1 + i) * (ksOfS iv cf)[cf.LL + 1 + i]!).Mem
      ((((cf.LL + 1 + i : ℕ) : ℝ) + 1) ^ 2 * kConc 4 (cf.LL + 1 + i) (G2Num.Link5c.J0S iv + G2Num.Link5c.hS iv)) :=
    fun i hi => by
      have hsq : (sqS (cf.LL + 1 + i)).Mem ((((cf.LL + 1 + i : ℕ) : ℝ) + 1) ^ 2) := by
        have h := SI.mem_ofInt ((((cf.LL + 1 + i : ℕ) : ℤ) + 1) * (((cf.LL + 1 + i : ℕ) : ℤ) + 1))
        have e : (((((cf.LL + 1 + i : ℕ) : ℤ) + 1) * (((cf.LL + 1 + i : ℕ) : ℤ) + 1) : ℤ) : ℝ) =
            (((cf.LL + 1 + i : ℕ) : ℝ) + 1) ^ 2 := by push_cast; ring
        rw [e] at h
        exact h
      exact SI.mem_mul hsq (hks _ (by omega))
  have hF1 : ∀ i < cf.AE - cf.LL, (sqS (cf.LL + 1 + i) * (ksOfS iv cf)[cf.LL + 1 + i]! *
      (SI.ofInt ((cf.LL + 1 + i : ℕ) : ℤ) / SI.pt (J0Qs iv - hQs iv) + SI.one)).Mem
      ((((cf.LL + 1 + i : ℕ) : ℝ) + 1) ^ 2 * kConc 4 (cf.LL + 1 + i) (G2Num.Link5c.J0S iv + G2Num.Link5c.hS iv) *
        (((cf.LL + 1 + i : ℕ) : ℝ) / (G2Num.Link5c.J0S iv - G2Num.Link5c.hS iv) + 1)) := fun i hi => by
    have ha := SI.mem_ofInt ((cf.LL + 1 + i : ℕ) : ℤ)
    rw [Int.cast_natCast] at ha
    exact SI.mem_mul (hF i hi) (SI.mem_add (SI.mem_div ha hJlM (Or.inl hJlpos)) mem_oneS)
  have hT := mem_gtailS hn _ _ hF hqM hq1
  have hT1 := mem_gtailS hn _ _ hF1 hq1M hq2
  have hk := ktail_le hJ0 hJJ cf.LL cf.AE hLA (qr := q) rfl hqlt
  have hdk := dktail_le hJl hJ.1 hJJ cf.LL cf.AE hLA (qr := q1) rfl hq1lt
  refine ⟨_, _, hT, ?_, hT1, ?_⟩
  · rw [← hLL]
    refine le_trans hk (le_of_eq ?_)
    rw [hidx]
  · rw [← hLL]
    refine le_trans hdk (le_of_eq ?_)
    rw [hidx]

theorem ptJa_mem {iv : IvData} {cf : Cfg} (hH : HypS iv cf) :
    (SI.pt (J0Qs iv + hQs iv)).Mem (G2Num.Link5c.J0S iv + G2Num.Link5c.hS iv) := by
  obtain ⟨_, _, _, _, _, he, hhe, _, _⟩ := hH
  have := SI.mem_pt (J0Qs iv + hQs iv)
  have e : ((J0Qs iv + hQs iv : ℤ) : ℝ) / 2 ^ Q = G2Num.Link5c.J0S iv + G2Num.Link5c.hS iv := by
    push_cast; rw [J0Qs_cast iv he, hQs_cast iv hhe, QS_eq]; field_simp
  rwa [e] at this

/-- the common enclosures of ε_V, ΔT_X, ΔT_XY: k_0³ at J0 + h, e^{J0 + h}, T ≥ τ and T1 ≥ τ' -/
theorem vert_common {iv : IvData} {cf : Cfg} (hH : HypS iv cf) (hok : (tcOfS iv cf).ok = true) {J : ℝ}
    (hJ : J ∈ IvlS iv) :
    ∃ T T1 : ℝ, (tailS cf (ksOfS iv cf) (SI.pt (J0Qs iv + hQs iv))).1.Mem T ∧
      (tail1S cf (ksOfS iv cf) (SI.pt (J0Qs iv + hQs iv)) (SI.pt (J0Qs iv - hQs iv))).1.Mem T1 ∧
      0 ≤ ktail 4 J iv.L ∧ ktail 4 J iv.L ≤ T ∧ 0 ≤ dktail 4 J iv.L ∧ dktail 4 J iv.L ≤ T1 ∧
      ((ksOfS iv cf)[0]! * (ksOfS iv cf)[0]! * (ksOfS iv cf)[0]!).Mem
        (kConc 4 0 (G2Num.Link5c.J0S iv + G2Num.Link5c.hS iv) * kConc 4 0 (G2Num.Link5c.J0S iv + G2Num.Link5c.hS iv) *
          kConc 4 0 (G2Num.Link5c.J0S iv + G2Num.Link5c.hS iv)) ∧
      kConc 4 0 J ^ 3 ≤ kConc 4 0 (G2Num.Link5c.J0S iv + G2Num.Link5c.hS iv) *
          kConc 4 0 (G2Num.Link5c.J0S iv + G2Num.Link5c.hS iv) * kConc 4 0 (G2Num.Link5c.J0S iv + G2Num.Link5c.hS iv) ∧
      0 ≤ kConc 4 0 (G2Num.Link5c.J0S iv + G2Num.Link5c.hS iv) ∧ 0 ≤ kConc 4 0 J ∧
      (expI (SI.pt (J0Qs iv + hQs iv))).Mem (Real.exp (G2Num.Link5c.J0S iv + G2Num.Link5c.hS iv)) ∧
      Real.exp J ≤ Real.exp (G2Num.Link5c.J0S iv + G2Num.Link5c.hS iv) := by
  obtain ⟨T, T1, hT, hkT, hT1, hdT1⟩ := tails_common hH hok hJ
  obtain ⟨hJh, hJ0, hJJ, _, _, hk0⟩ := truncS_common hH hJ
  have m0 := kConc_mono (N := 4) (by norm_num) 0 hJ0.le hJJ
  have p0 := kConc_nonneg' (N := 4) (by norm_num) 0 hJ0.le
  have p0h := kConc_nonneg' (N := 4) (by norm_num) 0 hJh.le
  refine ⟨T, T1, hT, hT1, ktail_nonneg (N := 4) (by norm_num) J iv.L, hkT, dktail_nonneg (N := 4) (by norm_num) J iv.L,
    hdT1, SI.mem_mul (SI.mem_mul hk0 hk0) hk0, ?_, p0h, p0, mem_expIS (ptJa_mem hH), Real.exp_le_exp.mpr hJJ⟩
  calc kConc 4 0 J ^ 3 ≤ kConc 4 0 (G2Num.Link5c.J0S iv + G2Num.Link5c.hS iv) ^ 3 := pow_le_pow_left₀ p0 m0 3
    _ = _ := by ring

theorem epsVS_holds : stmt_epsVS := by
  intro iv cf hH hok J hJ
  obtain ⟨T, _, hT, _, hτ0, hkT, _, _, hk3M, hk3, p0h, _, hE, he⟩ := vert_common hH hok hJ
  set k0 := kConc 4 0 (G2Num.Link5c.J0S iv + G2Num.Link5c.hS iv) with hk0d
  set E := Real.exp (G2Num.Link5c.J0S iv + G2Num.Link5c.hS iv) with hEd
  have hT0 : 0 ≤ T := le_trans hτ0 hkT
  have hm := le_hi_of_memS (SI.mem_mul (SI.mem_mul hk3M hT) (SI.mem_add (SI.mem_smulN 2 hE) hT))
  push_cast at hm
  unfold tcOfS
  rw [tc_epsVS]
  have hEJ := Real.exp_pos J
  have hin : ktail 4 J iv.L * (2 * Real.exp J + ktail 4 J iv.L) ≤ T * (2 * E + T) :=
    mul_le_mul hkT (by linarith) (by linarith) hT0
  calc kConc 4 0 J ^ 3 * (ktail 4 J iv.L * (2 * Real.exp J + ktail 4 J iv.L))
      ≤ (k0 * k0 * k0) * (T * (2 * E + T)) :=
        mul_le_mul hk3 hin (mul_nonneg hτ0 (by linarith)) (mul_nonneg (mul_nonneg p0h p0h) p0h)
    _ = k0 * k0 * k0 * T * (2 * E + T) := by ring
    _ ≤ _ := hm

theorem dTXS_holds : stmt_dTXS := by
  intro iv cf hH hok J hJ
  obtain ⟨T, T1, hT, hT1, hτ0, hkT, hτ'0, hdT1, hk3M, hk3, p0h, _, hE, he⟩ := vert_common hH hok hJ
  set k0 := kConc 4 0 (G2Num.Link5c.J0S iv + G2Num.Link5c.hS iv) with hk0d
  set E := Real.exp (G2Num.Link5c.J0S iv + G2Num.Link5c.hS iv) with hEd
  have hT0 : 0 ≤ T := le_trans hτ0 hkT
  have hT10 : 0 ≤ T1 := le_trans hτ'0 hdT1
  have hm := le_hi_of_memS (SI.mem_mul hk3M (SI.mem_add (SI.mem_mul hT (SI.mem_add (SI.mem_smulN 2 hE) hT))
    (SI.mem_add (SI.mem_mul hT1 (SI.mem_add hE hT)) (SI.mem_mul hE hT))))
  push_cast at hm
  unfold tcOfS
  rw [tc_dTXS]
  have hEJ := Real.exp_pos J
  have hE0 : 0 < E := Real.exp_pos _
  have h1 : dktail 4 J iv.L * (Real.exp J + ktail 4 J iv.L) ≤ T1 * (E + T) :=
    mul_le_mul hdT1 (by linarith) (by linarith) hT10
  have h2 : Real.exp J * ktail 4 J iv.L ≤ E * T := mul_le_mul he hkT hτ0 hE0.le
  have h3 : 0 ≤ T * (2 * E + T) := mul_nonneg hT0 (by linarith)
  have hin : dktail 4 J iv.L * (Real.exp J + ktail 4 J iv.L) + Real.exp J * ktail 4 J iv.L ≤
      T * (2 * E + T) + (T1 * (E + T) + E * T) := by linarith
  calc kConc 4 0 J ^ 3 * (dktail 4 J iv.L * (Real.exp J + ktail 4 J iv.L) + Real.exp J * ktail 4 J iv.L)
      ≤ (k0 * k0 * k0) * (T * (2 * E + T) + (T1 * (E + T) + E * T)) :=
        mul_le_mul hk3 hin (add_nonneg (mul_nonneg hτ'0 (by linarith)) (mul_nonneg hEJ.le hτ0))
          (mul_nonneg (mul_nonneg p0h p0h) p0h)
    _ ≤ _ := hm

theorem dTXYS_holds : stmt_dTXYS := by
  intro iv cf hH hok J hJ
  obtain ⟨T, T1, hT, hT1, hτ0, hkT, hτ'0, hdT1, hk3M, hk3, p0h, _, hE, he⟩ := vert_common hH hok hJ
  set k0 := kConc 4 0 (G2Num.Link5c.J0S iv + G2Num.Link5c.hS iv) with hk0d
  set E := Real.exp (G2Num.Link5c.J0S iv + G2Num.Link5c.hS iv) with hEd
  have hT0 : 0 ≤ T := le_trans hτ0 hkT
  have hT10 : 0 ≤ T1 := le_trans hτ'0 hdT1
  have hm := le_hi_of_memS (SI.mem_mul hk3M (SI.mem_add (SI.mem_mul hT (SI.mem_add (SI.mem_smulN 2 hE) hT))
    (SI.mem_add (SI.mem_mul hT1 (SI.mem_add hE hT1)) (SI.mem_mul hE hT1))))
  push_cast at hm
  unfold tcOfS
  rw [tc_dTXYS]
  have hEJ := Real.exp_pos J
  have hE0 : 0 < E := Real.exp_pos _
  have h1 : dktail 4 J iv.L * (Real.exp J + dktail 4 J iv.L) ≤ T1 * (E + T1) :=
    mul_le_mul hdT1 (by linarith) (by linarith) hT10
  have h2 : Real.exp J * dktail 4 J iv.L ≤ E * T1 := mul_le_mul he hdT1 hτ'0 hE0.le
  have h3 : 0 ≤ T * (2 * E + T) := mul_nonneg hT0 (by linarith)
  have hin : dktail 4 J iv.L * (2 * Real.exp J + dktail 4 J iv.L) ≤
      T * (2 * E + T) + (T1 * (E + T1) + E * T1) := by nlinarith
  calc kConc 4 0 J ^ 3 * (dktail 4 J iv.L * (2 * Real.exp J + dktail 4 J iv.L))
      ≤ (k0 * k0 * k0) * (T * (2 * E + T) + (T1 * (E + T1) + E * T1)) :=
        mul_le_mul hk3 hin (mul_nonneg hτ'0 (by linarith)) (mul_nonneg (mul_nonneg p0h p0h) p0h)
    _ ≤ _ := hm

end G2Num.L5S
