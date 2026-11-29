/-
G2NumX.N3Trunc (L5.4 for core 5c, model 3, tri mode): `tauInf3_holds : stmt_tauInf3`, `cQ3_holds : stmt_cQ3` and
`rQ3_holds : stmt_rQ3`. The truncation constants of the literal model 3 are stated by rfl (the model-4 branches evaluate away).
τ∞ and c read the k table at J0 + h (ks3_holds) and e^{2(J0 + h)} (mem_expI): κ_Q^tri(J) = k_{L+1} max_a k_a k_{L+1-a} with
kConc 3, k increasing in J. r_Q: the running maximum over L + 1 ≤ l ≤ AE (bessel_r3_holds, bessel_k3_holds), and for l > AE the
decrease of g_l = r_l (k_l/k_{L+1})^{1/2}: g_{l+1}²/g_l² ≤ ((J + l + 1)/l)² · J/(2l + 2) ≤ qr5 < 1 (N = 3: k_{l+1}/k_l < J/(2l + 2),
G2S2 kConc_ratio_lt), with qr5 checked by ok. Template: L5Trunc / L5TruncR (model 4).
-/
import G2Num.L5TruncR
import G2NumX.N3Rate

set_option autoImplicit false

noncomputable section

namespace G2Num.L5

open G2S4a G2Kernel G2Num.PilotF5c

/-- model 3: the tauInf, cQ and rQ of truncConsts (by evaluation: the model-4 branches fall away) -/
theorem tc_tauInf3 (cf : Cfg) (ks : Array SI) (BI : BTab) (Ja Jl : SI) :
    (truncConsts 3 cf ks BI Ja Jl).tauInf = (expI (SI.smulN 2 Ja) * (ks[cf.LL + 1]! * SI.pt (kmaxOf cf ks))).hi := rfl

theorem tc_cQ3 (cf : Cfg) (ks : Array SI) (BI : BTab) (Ja Jl : SI) :
    (truncConsts 3 cf ks BI Ja Jl).cQ =
      (expI (SI.smulN 2 Ja) * SI.sqrt (ks[0]! * ks[0]! * ks[0]! * (ks[cf.LL + 1]! * SI.pt (kmaxOf cf ks)))).hi := rfl

theorem tc_rQ3 (cf : Cfg) (ks : Array SI) (BI : BTab) (Ja Jl : SI) : (truncConsts 3 cf ks BI Ja Jl).rQ = rQOf cf BI := rfl

/-- the tail ratio of truncConsts (model 3) -/
def qr5Of3 (cf : Cfg) (Ja : SI) : SI :=
  (SI.ofInt (cf.AE + 1) + Ja) / SI.ofInt cf.AE * ((SI.ofInt (cf.AE + 1) + Ja) / SI.ofInt cf.AE) * Ja / SI.ofInt (2 * cf.AE + 2)

set_option exponentiation.threshold 1024 in
set_option maxRecDepth 16384 in
theorem tc_ok3_tail (cf : Cfg) (ks : Array SI) (BI : BTab) (Ja Jl : SI) (h : (truncConsts 3 cf ks BI Ja Jl).ok = true) :
    decide ((qr5Of3 cf Ja).hi < SQ) = true ∧ decide ((SI.pt BI.k[cf.LL + 1]!.lo).lo > 0) = true := by
  have h1 := (Bool.and_eq_true _ _).mp h
  have h2 := (Bool.and_eq_true _ _).mp h1.1
  exact ⟨h2.2, h1.2⟩

/-! ### τ∞ and c -/

/-- the common bounds (model 3): κ_Q^tri(J) ≤ k_{L+1}(Jh) kmax/2^Q, and the enclosures of e^{2 Jh} and of the kapt factor -/
theorem trunc_common3 {iv : IvData} {cf : Cfg} (hH : Hyp3 iv cf) {J : ℝ} (hJ : J ∈ Ivl iv) :
    let Jh := G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv
    0 < Jh ∧ 0 < J ∧ J ≤ Jh ∧
    (expI (SI.smulN 2 (SI.pt (J0Q iv + hQ iv)))).Mem (Real.exp (2 * Jh)) ∧
    ((ksOf iv cf)[cf.LL + 1]! * SI.pt (kmaxOf cf (ksOf iv cf))).Mem
      (kConc 3 (iv.L + 1) Jh * ((kmaxOf cf (ksOf iv cf) : ℝ) / 2 ^ Q)) ∧
    ((ksOf iv cf)[0]!).Mem (kConc 3 0 Jh) ∧
    kapQtri 3 J iv.L ≤ kConc 3 (iv.L + 1) Jh * ((kmaxOf cf (ksOf iv cf) : ℝ) / 2 ^ Q) ∧
    0 ≤ (kmaxOf cf (ksOf iv cf) : ℝ) := by
  intro Jh
  have hks := ks3_holds iv cf hH
  obtain ⟨_, ⟨⟨he, hhe, _, _⟩, _, _, _⟩, _, _, hpos, hcf⟩ := hH
  have hLL : cf.LL = iv.L := by unfold Cfg.LL; exact hcf
  have hAEX : cf.AEX = iv.L + 89 := by unfold Cfg.AEX; omega
  have hcl := J0Q_cast iv he
  have hch := hQ_cast iv hhe
  have h2Q : (0 : ℝ) < 2 ^ Q := by positivity
  obtain ⟨hJl, hJh⟩ := endpoints_pos he hhe hpos
  have hJ0 : 0 < J := lt_of_lt_of_le hJl hJ.1
  have hJJ : J ≤ Jh := hJ.2
  have hJa : (SI.pt (J0Q iv + hQ iv)).Mem Jh := by
    have := SI.mem_pt (J0Q iv + hQ iv)
    have e : ((J0Q iv + hQ iv : ℤ) : ℝ) / 2 ^ Q = Jh := by
      push_cast; rw [hcl, hch]; show _ = G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv; field_simp
    rwa [e] at this
  have hE : (expI (SI.smulN 2 (SI.pt (J0Q iv + hQ iv)))).Mem (Real.exp (2 * Jh)) := by
    have := mem_expI (SI.mem_smulN 2 hJa)
    push_cast at this
    exact this
  obtain ⟨hk0, hkmax⟩ := foldl_max_ge (fun a => ((ksOf iv cf)[a]! * (ksOf iv cf)[cf.LL + 1 - a]!).hi)
    (List.range' 0 (cf.LL + 2)) 0
  have hkm0 : (0 : ℝ) ≤ (kmaxOf cf (ksOf iv cf) : ℝ) := by rw [kmaxOf_eq]; exact_mod_cast hk0
  have hkL := hks (iv.L + 1) (by omega)
  have hkap : ((ksOf iv cf)[cf.LL + 1]! * SI.pt (kmaxOf cf (ksOf iv cf))).Mem
      (kConc 3 (iv.L + 1) Jh * ((kmaxOf cf (ksOf iv cf) : ℝ) / 2 ^ Q)) := by
    rw [hLL]; exact SI.mem_mul hkL (SI.mem_pt _)
  have hsup : (Finset.range (iv.L + 2)).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩
      (fun a => kConc 3 a J * kConc 3 (iv.L + 1 - a) J) ≤ (kmaxOf cf (ksOf iv cf) : ℝ) / 2 ^ Q := by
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
    have hfaR : (((ksOf iv cf)[a]! * (ksOf iv cf)[iv.L + 1 - a]!).hi : ℝ) / 2 ^ Q ≤
        (kmaxOf cf (ksOf iv cf) : ℝ) / 2 ^ Q := by
      apply div_le_div_of_nonneg_right _ h2Q.le; exact_mod_cast hfa
    have m1 := kConc_mono (N := 3) (by norm_num) a hJ0.le hJJ
    have m2 := kConc_mono (N := 3) (by norm_num) (iv.L + 1 - a) hJ0.le hJJ
    have p1 := kConc_nonneg' (N := 3) (by norm_num) a hJ0.le
    have p2 := kConc_nonneg' (N := 3) (by norm_num) (iv.L + 1 - a) hJ0.le
    calc kConc 3 a J * kConc 3 (iv.L + 1 - a) J ≤ kConc 3 a Jh * kConc 3 (iv.L + 1 - a) Jh :=
          mul_le_mul m1 m2 p2 (le_trans p1 m1)
      _ ≤ _ := le_trans hm hfaR
  have hkapQ : kapQtri 3 J iv.L ≤ kConc 3 (iv.L + 1) Jh * ((kmaxOf cf (ksOf iv cf) : ℝ) / 2 ^ Q) := by
    unfold kapQtri
    have m := kConc_mono (N := 3) (by norm_num) (iv.L + 1) hJ0.le hJJ
    have p := kConc_nonneg' (N := 3) (by norm_num) (iv.L + 1) hJ0.le
    have ps : 0 ≤ (Finset.range (iv.L + 2)).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩
        (fun a => kConc 3 a J * kConc 3 (iv.L + 1 - a) J) :=
      le_trans (mul_nonneg (kConc_nonneg' (N := 3) (by norm_num) 0 hJ0.le) (kConc_nonneg' (N := 3) (by norm_num) _ hJ0.le))
        (Finset.le_sup' (fun a => kConc 3 a J * kConc 3 (iv.L + 1 - a) J) (Finset.mem_range.mpr (by omega : 0 < iv.L + 2)))
    exact mul_le_mul m hsup ps (le_trans p m)
  exact ⟨hJh, hJ0, hJJ, hE, hkap, hks 0 (by omega), hkapQ, hkm0⟩

theorem tauInf3_holds : stmt_tauInf3 := by
  intro iv cf hH _ J hJ
  obtain ⟨_, hJ0, hJJ, hE, hkap, _, hkapQ, _⟩ := trunc_common3 hH hJ
  have hm := le_hi_of_mem (SI.mem_mul hE hkap)
  unfold tcOf
  rw [hH.1, tc_tauInf3]
  have hexp : Real.exp (2 * J) ≤ Real.exp (2 * (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv)) :=
    Real.exp_le_exp.mpr (by linarith)
  have hk0 : 0 ≤ kapQtri 3 J iv.L := kapQtri_nonneg (N := 3) (by norm_num) hJ0 iv.L
  calc Real.exp (2 * J) * kapQtri 3 J iv.L
      ≤ Real.exp (2 * (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv)) *
          (kConc 3 (iv.L + 1) (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv) * ((kmaxOf cf (ksOf iv cf) : ℝ) / 2 ^ Q)) :=
        mul_le_mul hexp hkapQ hk0 (Real.exp_pos _).le
    _ ≤ _ := hm

theorem cQ3_holds : stmt_cQ3 := by
  intro iv cf hH _ J hJ
  obtain ⟨hJh, hJ0, hJJ, hE, hkap, hk0m, hkapQ, hkm0⟩ := trunc_common3 hH hJ
  have h2Q : (0 : ℝ) < 2 ^ Q := by positivity
  have hJh0 := hJh.le
  have p0 := kConc_nonneg' (N := 3) (by norm_num) 0 hJh0
  have pL := kConc_nonneg' (N := 3) (by norm_num) (iv.L + 1) hJh0
  have hkq : (0 : ℝ) ≤ (kmaxOf cf (ksOf iv cf) : ℝ) / 2 ^ Q := div_nonneg hkm0 h2Q.le
  have hprod := SI.mem_mul (SI.mem_mul (SI.mem_mul hk0m hk0m) hk0m) hkap
  have hV0 : 0 ≤ kConc 3 0 (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv) * kConc 3 0 (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv) *
      kConc 3 0 (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv) * (kConc 3 (iv.L + 1) (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv) *
        ((kmaxOf cf (ksOf iv cf) : ℝ) / 2 ^ Q)) := by positivity
  have hsq := SI.mem_sqrt hprod hV0
  have hm := le_hi_of_mem (SI.mem_mul hE hsq)
  unfold tcOf
  rw [hH.1, tc_cQ3]
  have hexp : Real.exp (2 * J) ≤ Real.exp (2 * (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv)) :=
    Real.exp_le_exp.mpr (by linarith)
  have m0 := kConc_mono (N := 3) (by norm_num) 0 hJ0.le hJJ
  have q0 := kConc_nonneg' (N := 3) (by norm_num) 0 hJ0.le
  have hk3 : kConc 3 0 J ^ 3 ≤ kConc 3 0 (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv) *
      kConc 3 0 (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv) * kConc 3 0 (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv) := by
    have := pow_le_pow_left₀ q0 m0 3
    calc kConc 3 0 J ^ 3 ≤ kConc 3 0 (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv) ^ 3 := this
      _ = _ := by ring
  have hkq0 : 0 ≤ kapQtri 3 J iv.L := kapQtri_nonneg (N := 3) (by norm_num) hJ0 iv.L
  have hin : kConc 3 0 J ^ 3 * kapQtri 3 J iv.L ≤ kConc 3 0 (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv) *
      kConc 3 0 (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv) * kConc 3 0 (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv) *
      (kConc 3 (iv.L + 1) (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv) * ((kmaxOf cf (ksOf iv cf) : ℝ) / 2 ^ Q)) :=
    mul_le_mul hk3 hkapQ hkq0 (by positivity)
  calc Real.exp (2 * J) * Real.sqrt (kConc 3 0 J ^ 3 * kapQtri 3 J iv.L)
      ≤ Real.exp (2 * (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv)) *
          Real.sqrt (kConc 3 0 (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv) *
            kConc 3 0 (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv) * kConc 3 0 (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv) *
            (kConc 3 (iv.L + 1) (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv) * ((kmaxOf cf (ksOf iv cf) : ℝ) / 2 ^ Q))) :=
        mul_le_mul hexp (Real.sqrt_le_sqrt hin) (Real.sqrt_nonneg _) (Real.exp_pos _).le
    _ ≤ _ := hm

/-! ### real facts for N = 3 -/

theorem uF3_pos (l : ℕ) {J : ℝ} (hJ : 0 < J) : 0 < uF3 l J :=
  div_pos (kConc_pos (N := 3) (by norm_num) (l + 1) hJ) (kConc_pos (N := 3) (by norm_num) l hJ)

theorem rate3_ge (l : ℕ) {J : ℝ} (hJ : 0 < J) : (l : ℝ) / J ≤ rate 3 l J := by
  rw [rate3_eq l hJ, div_eq_mul_inv]; linarith [uF3_pos l hJ]

theorem rate3_pos (l : ℕ) {J : ℝ} (hJ : 0 < J) : 0 < rate 3 l J := by
  rw [rate3_eq l hJ]; have := uF3_pos l hJ; positivity

theorem rate3_lt (l : ℕ) {J : ℝ} (hJ : 0 < J) : rate 3 l J < 1 + (l : ℝ) / J := by
  unfold rate; exact kConc_logDeriv_lt 3 (by norm_num) l hJ

theorem ratio3_le (l : ℕ) {J : ℝ} (hJ : 0 < J) : kConc 3 (l + 1) J / kConc 3 l J ≤ J / (2 * (l : ℝ) + 2) := by
  have h := kConc_ratio_lt 3 (by norm_num) l hJ
  have hc : ((l : ℝ) + ((3 : ℕ) : ℝ) / 2 - 1 / 2) = (l : ℝ) + 1 := by push_cast; ring
  rw [hc] at h
  have hs : (l : ℝ) + 1 ≤ Real.sqrt (((l : ℝ) + 1) ^ 2 + J ^ 2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg J))
  have hle : J / ((l : ℝ) + 1 + Real.sqrt (((l : ℝ) + 1) ^ 2 + J ^ 2)) ≤ J / (2 * (l : ℝ) + 2) :=
    div_le_div_of_nonneg_left hJ.le (by positivity) (by linarith)
  exact le_trans h.le hle

/-- one step of the tail (N = 3): g_{l+1} ≤ g_l when ((J + l + 1)/l)² J/(2l + 2) ≤ 1 -/
theorem g3_succ_le {L l : ℕ} {J : ℝ} (hJ : 0 < J) (hl : 1 ≤ l)
    (hq : ((J + l + 1) / l) ^ 2 * (J / (2 * (l : ℝ) + 2)) ≤ 1) :
    rate 3 (l + 1) J * Real.sqrt (kConc 3 (l + 1) J / kConc 3 (L + 1) J) ≤
      rate 3 l J * Real.sqrt (kConc 3 l J / kConc 3 (L + 1) J) := by
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have k0 := kConc_pos (N := 3) (by norm_num) l hJ
  have k1 := kConc_pos (N := 3) (by norm_num) (l + 1) hJ
  have kL := kConc_pos (N := 3) (by norm_num) (L + 1) hJ
  set a := rate 3 l J with ha
  set b := rate 3 (l + 1) J with hb
  set R := kConc 3 (l + 1) J / kConc 3 l J with hR
  set K := kConc 3 l J / kConc 3 (L + 1) J with hK
  have ha0 : 0 < a := rate3_pos l hJ
  have hb0 : 0 < b := rate3_pos (l + 1) hJ
  have hR0 : 0 ≤ R := (div_pos k1 k0).le
  have hK0 : 0 ≤ K := (div_pos k0 kL).le
  have hRK : kConc 3 (l + 1) J / kConc 3 (L + 1) J = R * K := by
    rw [hR, hK]; field_simp
  rw [hRK, Real.sqrt_mul hR0 K, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg K)
  have hba : b ≤ (J + l + 1) / l * a := by
    have h1 := rate3_lt (l + 1) hJ
    have h2 := rate3_ge l hJ
    push_cast at h1
    have e : 1 + ((l : ℝ) + 1) / J = (J + l + 1) / l * ((l : ℝ) / J) := by field_simp; ring
    rw [e] at h1
    have hpos : 0 ≤ (J + l + 1) / l := by positivity
    calc b ≤ (J + l + 1) / l * ((l : ℝ) / J) := h1.le
      _ ≤ (J + l + 1) / l * a := mul_le_mul_of_nonneg_left h2 hpos
  have hRle := ratio3_le l hJ
  have hsq : (b * Real.sqrt R) ^ 2 ≤ a ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hR0]
    have hb2 : b ^ 2 ≤ ((J + l + 1) / l) ^ 2 * a ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hb0.le hba 2
    calc b ^ 2 * R ≤ ((J + l + 1) / l) ^ 2 * a ^ 2 * R := mul_le_mul_of_nonneg_right hb2 hR0
      _ ≤ ((J + l + 1) / l) ^ 2 * a ^ 2 * (J / (2 * (l : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left hRle (by positivity)
      _ = (((J + l + 1) / l) ^ 2 * (J / (2 * (l : ℝ) + 2))) * a ^ 2 := by ring
      _ ≤ 1 * a ^ 2 := mul_le_mul_of_nonneg_right hq (by positivity)
      _ = a ^ 2 := one_mul _
  have hx0 : 0 ≤ b * Real.sqrt R := mul_nonneg hb0.le (Real.sqrt_nonneg R)
  nlinarith [hsq, hx0, ha0]

/-- the tail from AE on (N = 3): g_l ≤ g_AE for every l ≥ AE -/
theorem g3_tail {L A : ℕ} {J : ℝ} (hJ : 0 < J) (hA : 1 ≤ A)
    (hq : ∀ l, A ≤ l → ((J + l + 1) / l) ^ 2 * (J / (2 * (l : ℝ) + 2)) ≤ 1) :
    ∀ n : ℕ, rate 3 (A + n) J * Real.sqrt (kConc 3 (A + n) J / kConc 3 (L + 1) J) ≤
      rate 3 A J * Real.sqrt (kConc 3 A J / kConc 3 (L + 1) J) := by
  intro n
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have := g3_succ_le (L := L) (l := A + n) hJ (by omega) (hq (A + n) (by omega))
    rw [show A + (n + 1) = A + n + 1 by omega]
    exact le_trans this ih

/-- the tail ratio bound in a clean context (N = 3) -/
theorem tail_ratio3_le {J Jh A m : ℝ} (hJ : 0 < J) (hJJ : J ≤ Jh) (hA : 0 < A) (hAm : A ≤ m) :
    ((J + m + 1) / m) ^ 2 * (J / (2 * m + 2)) ≤ (A + 1 + Jh) / A * ((A + 1 + Jh) / A) * Jh / (2 * A + 2) := by
  have hm0 : 0 < m := lt_of_lt_of_le hA hAm
  have hJh0 : 0 < Jh := lt_of_lt_of_le hJ hJJ
  have hb1 : (J + m + 1) / m ≤ (A + 1 + Jh) / A := by
    rw [div_le_div_iff₀ hm0 hA]
    have h := mul_le_mul hJJ hAm hA.le hJh0.le
    linarith
  have hb2 : J / (2 * m + 2) ≤ Jh / (2 * A + 2) := by
    calc J / (2 * m + 2) ≤ Jh / (2 * m + 2) := div_le_div_of_nonneg_right hJJ (by positivity)
      _ ≤ Jh / (2 * A + 2) := div_le_div_of_nonneg_left hJh0.le (by positivity) (by linarith)
  have hb1' : ((J + m + 1) / m) ^ 2 ≤ ((A + 1 + Jh) / A) ^ 2 := pow_le_pow_left₀ (by positivity) hb1 2
  calc ((J + m + 1) / m) ^ 2 * (J / (2 * m + 2)) ≤ ((A + 1 + Jh) / A) ^ 2 * (Jh / (2 * A + 2)) :=
        mul_le_mul hb1' hb2 (by positivity) (by positivity)
    _ = (A + 1 + Jh) / A * ((A + 1 + Jh) / A) * Jh / (2 * A + 2) := by ring

/-! ### r_Q -/

theorem rQ3_holds : stmt_rQ3 := by
  intro iv cf hH hok J hJ l hl
  have hH' := hH
  obtain ⟨hmod, ⟨⟨he, hhe, _, _⟩, _, _, _⟩, _, _, hpos, hcf⟩ := hH'
  have hLL : cf.LL = iv.L := by unfold Cfg.LL; exact hcf
  have hAE : cf.AE = iv.L + 59 := by unfold Cfg.AE; omega
  have hcl := J0Q_cast iv he
  have hch := hQ_cast iv hhe
  have h2Q : (0 : ℝ) < 2 ^ Q := by positivity
  obtain ⟨hJl, _⟩ := endpoints_pos he hhe hpos
  have hJ0 : 0 < J := lt_of_lt_of_le hJl hJ.1
  have hJJ : J ≤ G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv := hJ.2
  unfold tcOf at hok ⊢
  rw [hmod] at hok ⊢
  obtain ⟨hq5, hkl⟩ := tc_ok3_tail _ _ _ _ _ hok
  rw [tc_rQ3, rQOf_eq]
  have hr : ∀ m ≤ cf.AE, ((BIof iv cf).r[m]!).Mem (rate 3 m J) := fun m hm => (bessel_r3_holds iv cf hH m hm J hJ).1
  have hk : ∀ m ≤ cf.AE, ((BIof iv cf).k[m]!).Mem (kConc 3 m J) := fun m hm => bessel_k3_holds iv cf hH m hm J hJ
  have hkL := hk (cf.LL + 1) (by omega)
  have hc0 : 0 < ((BIof iv cf).k[cf.LL + 1]!.lo) := of_decide_eq_true hkl
  have hcpos : (0 : ℝ) < ((BIof iv cf).k[cf.LL + 1]!.lo : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hc0) h2Q
  have hck : ((BIof iv cf).k[cf.LL + 1]!.lo : ℝ) / 2 ^ Q ≤ kConc 3 (cf.LL + 1) J := by
    rw [div_le_iff₀ h2Q]; exact hkL.1
  have hpt := SI.mem_pt ((BIof iv cf).k[cf.LL + 1]!.lo)
  have hfin : ∀ m, m ≤ cf.AE → rate 3 m J * Real.sqrt (kConc 3 m J / kConc 3 (cf.LL + 1) J) ≤
      (((BIof iv cf).r[m]! * SI.sqrt ((BIof iv cf).k[m]! / SI.pt (BIof iv cf).k[cf.LL + 1]!.lo)).hi : ℝ) / 2 ^ Q := by
    intro m hm
    have hkm0 := kConc_nonneg' (N := 3) (by norm_num) m hJ0.le
    have hdiv := SI.mem_div (hk m hm) hpt (Or.inl (by show 0 < (BIof iv cf).k[cf.LL + 1]!.lo; exact hc0))
    have hsq := SI.mem_sqrt hdiv (div_nonneg hkm0 hcpos.le)
    have hle := le_hi_of_mem (SI.mem_mul (hr m hm) hsq)
    have hrate := (rate3_pos m hJ0).le
    calc rate 3 m J * Real.sqrt (kConc 3 m J / kConc 3 (cf.LL + 1) J)
        ≤ rate 3 m J * Real.sqrt (kConc 3 m J / (((BIof iv cf).k[cf.LL + 1]!.lo : ℝ) / 2 ^ Q)) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hkm0 hcpos hck)) hrate
      _ ≤ _ := hle
  obtain ⟨hinit, hmax⟩ := foldl_max_ge
    (fun m => ((BIof iv cf).r[m]! * SI.sqrt ((BIof iv cf).k[m]! / SI.pt (BIof iv cf).k[cf.LL + 1]!.lo)).hi)
    (List.range' (cf.LL + 2) (cf.AE + 1 - (cf.LL + 2))) (BIof iv cf).r[cf.LL + 1]!.hi
  have hle_rQ : ∀ m, cf.LL + 2 ≤ m → m ≤ cf.AE →
      (((BIof iv cf).r[m]! * SI.sqrt ((BIof iv cf).k[m]! / SI.pt (BIof iv cf).k[cf.LL + 1]!.lo)).hi : ℝ) / 2 ^ Q ≤
      (((List.range' (cf.LL + 2) (cf.AE + 1 - (cf.LL + 2))).foldl
        (fun m l => max m ((BIof iv cf).r[l]! * SI.sqrt ((BIof iv cf).k[l]! / SI.pt (BIof iv cf).k[cf.LL + 1]!.lo)).hi)
        (BIof iv cf).r[cf.LL + 1]!.hi : ℤ) : ℝ) / 2 ^ Q := by
    intro m hm1 hm2
    apply div_le_div_of_nonneg_right _ h2Q.le
    exact_mod_cast hmax m (by rw [List.mem_range'_1]; omega)
  have hJa : (SI.pt (J0Q iv + hQ iv)).Mem (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv) := by
    have := SI.mem_pt (J0Q iv + hQ iv)
    have e : ((J0Q iv + hQ iv : ℤ) : ℝ) / 2 ^ Q = G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv := by
      push_cast; rw [hcl, hch]; field_simp
    rwa [e] at this
  have hA0pos : (0 : ℝ) < (cf.AE : ℝ) := by rw [hAE]; positivity
  have hA1 : (SI.ofInt ((cf.AE : ℤ) + 1)).Mem ((cf.AE : ℝ) + 1) := by
    have := SI.mem_ofInt ((cf.AE : ℤ) + 1); push_cast at this; exact this
  have hA0 : (SI.ofInt (cf.AE : ℤ)).Mem (cf.AE : ℝ) := by
    have := SI.mem_ofInt (cf.AE : ℤ); push_cast at this; exact this
  have hB : (SI.ofInt (2 * (cf.AE : ℤ) + 2)).Mem (2 * (cf.AE : ℝ) + 2) := by
    have := SI.mem_ofInt (2 * (cf.AE : ℤ) + 2); push_cast at this; exact this
  have hlo0 : 0 < (SI.ofInt (cf.AE : ℤ)).lo := by
    show 0 < (cf.AE : ℤ) * SQ; exact mul_pos (by rw [hAE]; positivity) SQ_pos
  have hloB : 0 < (SI.ofInt (2 * (cf.AE : ℤ) + 2)).lo := by
    have h22 : (0 : ℤ) < 2 * (cf.AE : ℤ) + 2 := by omega
    show 0 < (2 * (cf.AE : ℤ) + 2) * SQ; exact mul_pos h22 SQ_pos
  have hv := SI.mem_div (SI.mem_add hA1 hJa) hA0 (Or.inl hlo0)
  have hq5m := SI.mem_div (SI.mem_mul (SI.mem_mul hv hv) hJa) hB (Or.inl hloB)
  have hq5lt : ((cf.AE : ℝ) + 1 + (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv)) / (cf.AE : ℝ) *
      (((cf.AE : ℝ) + 1 + (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv)) / (cf.AE : ℝ)) *
      (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv) / (2 * (cf.AE : ℝ) + 2) < 1 := by
    have h1 := hq5m.2
    have h2 : (qr5Of3 cf (SI.pt (J0Q iv + hQ iv))).hi < SQ := of_decide_eq_true hq5
    have h3 : ((qr5Of3 cf (SI.pt (J0Q iv + hQ iv))).hi : ℝ) < 2 ^ Q := by
      rw [← SQ_cast]; exact_mod_cast h2
    have h4 := lt_of_le_of_lt h1 h3
    exact (mul_lt_iff_lt_one_left h2Q).mp h4
  have hqm : ∀ m, cf.AE ≤ m → ((J + m + 1) / m) ^ 2 * (J / (2 * (m : ℝ) + 2)) ≤ 1 := by
    intro m hm
    have hmR : (cf.AE : ℝ) ≤ m := by exact_mod_cast hm
    exact le_trans (tail_ratio3_le hJ0 hJJ hA0pos hmR) hq5lt.le
  rw [hLL] at hfin hle_rQ ⊢
  rcases (show l = iv.L + 1 ∨ (iv.L + 2 ≤ l ∧ l ≤ cf.AE) ∨ cf.AE < l by omega) with h1 | h2 | h3
  · subst h1
    rw [div_self (kConc_pos (N := 3) (by norm_num) (iv.L + 1) hJ0).ne', Real.sqrt_one, mul_one]
    have := le_hi_of_mem (hr (iv.L + 1) (by omega))
    rw [hLL] at hinit
    calc rate 3 (iv.L + 1) J ≤ ((BIof iv cf).r[iv.L + 1]!.hi : ℝ) / 2 ^ Q := this
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hinit) h2Q.le
  · exact le_trans (hfin l h2.2) (hle_rQ l h2.1 h2.2)
  · have htail := g3_tail (L := iv.L) (A := cf.AE) hJ0 (by omega) hqm (l - cf.AE)
    rw [show cf.AE + (l - cf.AE) = l by omega] at htail
    exact le_trans htail (le_trans (hfin cf.AE le_rfl) (hle_rQ cf.AE (by omega) le_rfl))

end G2Num.L5
