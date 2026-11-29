/-
G2Num.L5Trunc (kernel-only; L5.4 for core 5c, model 4, first part): `tauInf_holds : stmt_tauInf` and `cQ_holds : stmt_cQ`. The
truncation constants read only the k table at J0 + h (ks ∋ k_l(J0 + h), ks_holds) and e^{2(J0 + h)} (expI, ExpSound5c): over the
interval k_l(J) ≤ k_l(J0 + h) (k increasing in J), so κ_Q^tri(J) = k_{L+1} max_{a ≤ L+1} k_a k_{L+1-a} ≤ k_{L+1}(J0 + h) · kmax/2^Q
with kmax the core's running maximum of the upper ends of ks[a] ks[L+1-a].
-/
import G2Num.L5Bessel
import G2Num.ExpSound5c

noncomputable section

namespace G2Num.L5

open G2S4a G2Kernel G2Num.PilotF5c

/-- the running maximum of truncConsts (the core's loop, verbatim) -/
def kmaxOf (cf : Cfg) (ks : Array SI) : ℤ := Id.run do
  let mut kmax : Int := 0
  for a in [0:cf.LL + 2] do
    kmax := max kmax (ks[a]! * ks[cf.LL + 1 - a]!).hi
  return kmax

theorem kmaxOf_eq (cf : Cfg) (ks : Array SI) :
    kmaxOf cf ks = (List.range' 0 (cf.LL + 2)).foldl (fun m a => max m (ks[a]! * ks[cf.LL + 1 - a]!).hi) 0 := by
  simp only [kmaxOf, Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, tsub_zero,
    add_tsub_cancel_right, Nat.div_one, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure]
  rfl

/-- model 4: the tauInf of truncConsts (by evaluation: the model-3 branches fall away) -/
theorem tc_tauInf4 (cf : Cfg) (ks : Array SI) (BI : BTab) (Ja Jl : SI) :
    (truncConsts 4 cf ks BI Ja Jl).tauInf = (expI (SI.smulN 2 Ja) * (ks[cf.LL + 1]! * SI.pt (kmaxOf cf ks))).hi := rfl

theorem tc_cQ4 (cf : Cfg) (ks : Array SI) (BI : BTab) (Ja Jl : SI) :
    (truncConsts 4 cf ks BI Ja Jl).cQ =
      (expI (SI.smulN 2 Ja) * SI.sqrt (ks[0]! * ks[0]! * ks[0]! * (ks[cf.LL + 1]! * SI.pt (kmaxOf cf ks)))).hi := rfl

theorem foldl_max_ge (f : ℕ → ℤ) (l : List ℕ) : ∀ m0 : ℤ, m0 ≤ l.foldl (fun m a => max m (f a)) m0 ∧
    ∀ a ∈ l, f a ≤ l.foldl (fun m a => max m (f a)) m0 := by
  induction l with
  | nil => intro m0; exact ⟨le_rfl, fun a ha => by simp at ha⟩
  | cons b l ih =>
    intro m0
    obtain ⟨h1, h2⟩ := ih (max m0 (f b))
    simp only [List.foldl_cons]
    refine ⟨le_trans (le_max_left _ _) h1, fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact le_trans (le_max_right _ _) h1
    · exact h2 a ha'

theorem le_hi_of_mem {A : SI} {x : ℝ} (h : A.Mem x) : x ≤ (A.hi : ℝ) / 2 ^ Q := by
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  rw [le_div_iff₀ hQ]; exact h.2

/-- the common bounds: κ_Q^tri(J) ≤ k_{L+1}(Jh) kmax/2^Q, and the enclosures of e^{2 Jh} and of the kapt factor -/
theorem trunc_common {iv : IvData} {cf : Cfg} (hH : Hyp4 iv cf) {J : ℝ} (hJ : J ∈ Ivl iv) :
    let Jh := G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv
    0 < Jh ∧ 0 < J ∧ J ≤ Jh ∧
    (expI (SI.smulN 2 (SI.pt (J0Q iv + hQ iv)))).Mem (Real.exp (2 * Jh)) ∧
    ((ksOf iv cf)[cf.LL + 1]! * SI.pt (kmaxOf cf (ksOf iv cf))).Mem
      (kConc 4 (iv.L + 1) Jh * ((kmaxOf cf (ksOf iv cf) : ℝ) / 2 ^ Q)) ∧
    ((ksOf iv cf)[0]!).Mem (kConc 4 0 Jh) ∧
    kapQtri 4 J iv.L ≤ kConc 4 (iv.L + 1) Jh * ((kmaxOf cf (ksOf iv cf) : ℝ) / 2 ^ Q) ∧
    0 ≤ (kmaxOf cf (ksOf iv cf) : ℝ) := by
  intro Jh
  have hks := ks_holds iv cf hH
  obtain ⟨hmod, ⟨⟨he, hhe, _, _⟩, _, _, _⟩, _, _, hpos, hcf⟩ := hH
  have hLL : cf.LL = iv.L := by unfold Cfg.LL; exact hcf
  have hAEX : cf.AEX = iv.L + 89 := by unfold Cfg.AEX; omega
  have hcl := J0Q_cast iv he
  have hch := hQ_cast iv hhe
  have h2Q : (0 : ℝ) < 2 ^ Q := by positivity
  have hJl : 0 < G2Num.Link5c.J0F iv - G2Num.Link5c.hF iv := by
    have hq : (0 : ℝ) < ((J0Q iv - hQ iv : ℤ) : ℝ) := by exact_mod_cast hpos
    push_cast at hq
    rw [hcl, hch] at hq
    nlinarith
  have hh0 : (0 : ℝ) ≤ G2Num.Link5c.hF iv := by unfold G2Num.Link5c.hF; positivity
  have hJh : 0 < Jh := by show 0 < G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv; linarith
  have hJ0 : 0 < J := lt_of_lt_of_le hJl hJ.1
  have hJJ : J ≤ Jh := hJ.2
  -- e^{2 Jh}
  have hJa : (SI.pt (J0Q iv + hQ iv)).Mem Jh := by
    have := SI.mem_pt (J0Q iv + hQ iv)
    have e : ((J0Q iv + hQ iv : ℤ) : ℝ) / 2 ^ Q = Jh := by
      push_cast; rw [hcl, hch]; show _ = G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv; field_simp
    rwa [e] at this
  have hE : (expI (SI.smulN 2 (SI.pt (J0Q iv + hQ iv)))).Mem (Real.exp (2 * Jh)) := by
    have := mem_expI (SI.mem_smulN 2 hJa)
    push_cast at this
    exact this
  -- kmax
  obtain ⟨hk0, hkmax⟩ := foldl_max_ge (fun a => ((ksOf iv cf)[a]! * (ksOf iv cf)[cf.LL + 1 - a]!).hi)
    (List.range' 0 (cf.LL + 2)) 0
  have hkm0 : (0 : ℝ) ≤ (kmaxOf cf (ksOf iv cf) : ℝ) := by rw [kmaxOf_eq]; exact_mod_cast hk0
  have hkL := hks (iv.L + 1) (by omega)
  have hkap : ((ksOf iv cf)[cf.LL + 1]! * SI.pt (kmaxOf cf (ksOf iv cf))).Mem
      (kConc 4 (iv.L + 1) Jh * ((kmaxOf cf (ksOf iv cf) : ℝ) / 2 ^ Q)) := by
    rw [hLL]; exact SI.mem_mul hkL (SI.mem_pt _)
  -- κ_Q^tri(J) bound
  have hsup : (Finset.range (iv.L + 2)).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩
      (fun a => kConc 4 a J * kConc 4 (iv.L + 1 - a) J) ≤ (kmaxOf cf (ksOf iv cf) : ℝ) / 2 ^ Q := by
    apply Finset.sup'_le
    intro a ha
    rw [Finset.mem_range] at ha
    have ka := hks a (by omega)
    have kb := hks (iv.L + 1 - a) (by omega)
    have hm := le_hi_of_mem (SI.mem_mul ka kb)
    have hfa : ((ksOf iv cf)[a]! * (ksOf iv cf)[iv.L + 1 - a]!).hi ≤ kmaxOf cf (ksOf iv cf) := by
      have := hkmax a (by rw [List.mem_range'_1]; omega)
      rw [hLL] at this
      rw [kmaxOf_eq, hLL]; exact this
    have hfaR : (((ksOf iv cf)[a]! * (ksOf iv cf)[iv.L + 1 - a]!).hi : ℝ) / 2 ^ Q ≤ (kmaxOf cf (ksOf iv cf) : ℝ) / 2 ^ Q := by
      apply div_le_div_of_nonneg_right _ h2Q.le; exact_mod_cast hfa
    have m1 := kConc_mono (N := 4) (by norm_num) a hJ0.le hJJ
    have m2 := kConc_mono (N := 4) (by norm_num) (iv.L + 1 - a) hJ0.le hJJ
    have p1 := kConc_nonneg' (N := 4) (by norm_num) a hJ0.le
    have p2 := kConc_nonneg' (N := 4) (by norm_num) (iv.L + 1 - a) hJ0.le
    calc kConc 4 a J * kConc 4 (iv.L + 1 - a) J ≤ kConc 4 a Jh * kConc 4 (iv.L + 1 - a) Jh :=
          mul_le_mul m1 m2 p2 (le_trans p1 m1)
      _ ≤ _ := le_trans hm hfaR
  have hkapQ : kapQtri 4 J iv.L ≤ kConc 4 (iv.L + 1) Jh * ((kmaxOf cf (ksOf iv cf) : ℝ) / 2 ^ Q) := by
    unfold kapQtri
    have m := kConc_mono (N := 4) (by norm_num) (iv.L + 1) hJ0.le hJJ
    have p := kConc_nonneg' (N := 4) (by norm_num) (iv.L + 1) hJ0.le
    have ps : 0 ≤ (Finset.range (iv.L + 2)).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩
        (fun a => kConc 4 a J * kConc 4 (iv.L + 1 - a) J) :=
      le_trans (mul_nonneg (kConc_nonneg' (N := 4) (by norm_num) 0 hJ0.le) (kConc_nonneg' (N := 4) (by norm_num) _ hJ0.le))
        (Finset.le_sup' (fun a => kConc 4 a J * kConc 4 (iv.L + 1 - a) J) (Finset.mem_range.mpr (by omega : 0 < iv.L + 2)))
    exact mul_le_mul m hsup ps (le_trans p m)
  exact ⟨hJh, hJ0, hJJ, hE, hkap, hks 0 (by omega), hkapQ, hkm0⟩

theorem tauInf_holds : stmt_tauInf := by
  intro iv cf hH _ J hJ
  obtain ⟨hJh, hJ0, hJJ, hE, hkap, _, hkapQ, hkm0⟩ := trunc_common hH hJ
  have hm := le_hi_of_mem (SI.mem_mul hE hkap)
  unfold tcOf
  rw [hH.1, tc_tauInf4]
  have hexp : Real.exp (2 * J) ≤ Real.exp (2 * (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hk0 : 0 ≤ kapQtri 4 J iv.L := kapQtri_nonneg (N := 4) (by norm_num) hJ0 iv.L
  calc Real.exp (2 * J) * kapQtri 4 J iv.L
      ≤ Real.exp (2 * (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv)) *
          (kConc 4 (iv.L + 1) (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv) * ((kmaxOf cf (ksOf iv cf) : ℝ) / 2 ^ Q)) :=
        mul_le_mul hexp hkapQ hk0 (Real.exp_pos _).le
    _ ≤ _ := hm


theorem cQ_holds : stmt_cQ := by
  intro iv cf hH _ J hJ
  obtain ⟨hJh, hJ0, hJJ, hE, hkap, hk0m, hkapQ, hkm0⟩ := trunc_common hH hJ
  have h2Q : (0 : ℝ) < 2 ^ Q := by positivity
  have hJh0 := hJh.le
  have p0 := kConc_nonneg' (N := 4) (by norm_num) 0 hJh0
  have pL := kConc_nonneg' (N := 4) (by norm_num) (iv.L + 1) hJh0
  have hkq : (0 : ℝ) ≤ (kmaxOf cf (ksOf iv cf) : ℝ) / 2 ^ Q := div_nonneg hkm0 h2Q.le
  have hprod := SI.mem_mul (SI.mem_mul (SI.mem_mul hk0m hk0m) hk0m) hkap
  have hV0 : 0 ≤ kConc 4 0 (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv) * kConc 4 0 (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv) *
      kConc 4 0 (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv) * (kConc 4 (iv.L + 1) (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv) *
        ((kmaxOf cf (ksOf iv cf) : ℝ) / 2 ^ Q)) := by positivity
  have hsq := SI.mem_sqrt hprod hV0
  have hm := le_hi_of_mem (SI.mem_mul hE hsq)
  unfold tcOf
  rw [hH.1, tc_cQ4]
  have hexp : Real.exp (2 * J) ≤ Real.exp (2 * (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv)) :=
    Real.exp_le_exp.mpr (by linarith)
  have m0 := kConc_mono (N := 4) (by norm_num) 0 hJ0.le hJJ
  have q0 := kConc_nonneg' (N := 4) (by norm_num) 0 hJ0.le
  have hk3 : kConc 4 0 J ^ 3 ≤ kConc 4 0 (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv) *
      kConc 4 0 (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv) * kConc 4 0 (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv) := by
    have := pow_le_pow_left₀ q0 m0 3
    calc kConc 4 0 J ^ 3 ≤ kConc 4 0 (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv) ^ 3 := this
      _ = _ := by ring
  have hkq0 : 0 ≤ kapQtri 4 J iv.L := kapQtri_nonneg (N := 4) (by norm_num) hJ0 iv.L
  have hin : kConc 4 0 J ^ 3 * kapQtri 4 J iv.L ≤ kConc 4 0 (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv) *
      kConc 4 0 (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv) * kConc 4 0 (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv) *
      (kConc 4 (iv.L + 1) (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv) * ((kmaxOf cf (ksOf iv cf) : ℝ) / 2 ^ Q)) :=
    mul_le_mul hk3 hkapQ hkq0 (by positivity)
  calc Real.exp (2 * J) * Real.sqrt (kConc 4 0 J ^ 3 * kapQtri 4 J iv.L)
      ≤ Real.exp (2 * (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv)) *
          Real.sqrt (kConc 4 0 (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv) *
            kConc 4 0 (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv) * kConc 4 0 (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv) *
            (kConc 4 (iv.L + 1) (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv) * ((kmaxOf cf (ksOf iv cf) : ℝ) / 2 ^ Q))) :=
        mul_le_mul hexp (Real.sqrt_le_sqrt hin) (Real.sqrt_nonneg _) (Real.exp_pos _).le
    _ ≤ _ := hm

end G2Num.L5
