/-
G2Num.L5TruncR (kernel-only; L5.4 for core 5c, model 4, second part): `rQ_holds : stmt_rQ`. For L + 1 ≤ l ≤ AE the core's running
maximum rQ bounds r_l(J) (k_l(J)/k_{L+1}(J))^{1/2} through the Bessel table over the interval (bessel_r_holds, bessel_k_holds) and
the positive lower end of BI.k[L+1] (checked by ok). For l > AE the sequence g_l = r_l (k_l/k_{L+1})^{1/2} decreases: g_{l+1}²/g_l²
≤ ((J + l + 1)/l)² · J/(2l + 3) ≤ qr5 < 1 (r_l < 1 + l/J and r_l ≥ l/J by G2S2 kConc_logDeriv_eq/lt, k_{l+1}/k_l < J/(2l + 3) by
G2S2 kConc_ratio_lt), with qr5 checked by ok.
-/
import G2Num.L5Trunc
import G2Num.L5BesselJ0

noncomputable section

namespace G2Num.L5

open G2S4a G2Kernel G2Num.PilotF5c

/-- the running maximum rQ of truncConsts (the core's loop, verbatim) -/
def rQOf (cf : Cfg) (BI : BTab) : ℤ := Id.run do
  let mut rQ := BI.r[cf.LL + 1]!.hi
  for l in [cf.LL + 2:cf.AE + 1] do
    rQ := max rQ (BI.r[l]! * SI.sqrt (BI.k[l]! / SI.pt BI.k[cf.LL + 1]!.lo)).hi
  return rQ

theorem rQOf_eq (cf : Cfg) (BI : BTab) : rQOf cf BI = (List.range' (cf.LL + 2) (cf.AE + 1 - (cf.LL + 2))).foldl
    (fun m l => max m (BI.r[l]! * SI.sqrt (BI.k[l]! / SI.pt BI.k[cf.LL + 1]!.lo)).hi) BI.r[cf.LL + 1]!.hi := by
  simp only [rQOf, Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    add_tsub_cancel_right, Nat.div_one, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure]
  rfl

theorem tc_rQ4 (cf : Cfg) (ks : Array SI) (BI : BTab) (Ja Jl : SI) : (truncConsts 4 cf ks BI Ja Jl).rQ = rQOf cf BI := rfl

/-- the tail ratio of truncConsts (model 4) -/
def qr5Of (cf : Cfg) (Ja : SI) : SI :=
  (SI.ofInt (cf.AE + 1) + Ja) / SI.ofInt cf.AE * ((SI.ofInt (cf.AE + 1) + Ja) / SI.ofInt cf.AE) * Ja / SI.ofInt (2 * cf.AE + 3)

set_option exponentiation.threshold 1024 in
theorem tc_ok4_tail (cf : Cfg) (ks : Array SI) (BI : BTab) (Ja Jl : SI) (h : (truncConsts 4 cf ks BI Ja Jl).ok = true) :
    decide ((qr5Of cf Ja).hi < SQ) = true ∧ decide ((SI.pt BI.k[cf.LL + 1]!.lo).lo > 0) = true := by
  have h1 := (Bool.and_eq_true _ _).mp h
  have h2 := (Bool.and_eq_true _ _).mp h1.1
  exact ⟨h2.2, h1.2⟩

/-! ### real facts -/

theorem uF_pos (l : ℕ) {J : ℝ} (hJ : 0 < J) : 0 < uF l J :=
  div_pos (kConc_pos (N := 4) (by norm_num) (l + 1) hJ) (kConc_pos (N := 4) (by norm_num) l hJ)

theorem rate_ge (l : ℕ) {J : ℝ} (hJ : 0 < J) : (l : ℝ) / J ≤ rate 4 l J := by
  rw [rate_eq l hJ, div_eq_mul_inv]; linarith [uF_pos l hJ]

theorem rate_pos' (l : ℕ) {J : ℝ} (hJ : 0 < J) : 0 < rate 4 l J := by
  rw [rate_eq l hJ]; have := uF_pos l hJ; positivity

theorem rate_lt' (l : ℕ) {J : ℝ} (hJ : 0 < J) : rate 4 l J < 1 + (l : ℝ) / J := by
  unfold rate; exact kConc_logDeriv_lt 4 (by norm_num) l hJ

theorem ratio_le (l : ℕ) {J : ℝ} (hJ : 0 < J) : kConc 4 (l + 1) J / kConc 4 l J ≤ J / (2 * (l : ℝ) + 3) := by
  have h := kConc_ratio_lt 4 (by norm_num) l hJ
  have hc : ((l : ℝ) + ((4 : ℕ) : ℝ) / 2 - 1 / 2) = (l : ℝ) + 3 / 2 := by push_cast; ring
  rw [hc] at h
  have hs : (l : ℝ) + 3 / 2 ≤ Real.sqrt (((l : ℝ) + 3 / 2) ^ 2 + J ^ 2) :=
    Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg J))
  have hle : J / ((l : ℝ) + 3 / 2 + Real.sqrt (((l : ℝ) + 3 / 2) ^ 2 + J ^ 2)) ≤ J / (2 * (l : ℝ) + 3) :=
    div_le_div_of_nonneg_left hJ.le (by positivity) (by linarith)
  exact le_trans h.le hle

/-- one step of the tail: g_{l+1} ≤ g_l when ((J + l + 1)/l)² J/(2l + 3) ≤ 1 -/
theorem g_succ_le {L l : ℕ} {J : ℝ} (hJ : 0 < J) (hl : 1 ≤ l)
    (hq : ((J + l + 1) / l) ^ 2 * (J / (2 * (l : ℝ) + 3)) ≤ 1) :
    rate 4 (l + 1) J * Real.sqrt (kConc 4 (l + 1) J / kConc 4 (L + 1) J) ≤
      rate 4 l J * Real.sqrt (kConc 4 l J / kConc 4 (L + 1) J) := by
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have k0 := kConc_pos (N := 4) (by norm_num) l hJ
  have k1 := kConc_pos (N := 4) (by norm_num) (l + 1) hJ
  have kL := kConc_pos (N := 4) (by norm_num) (L + 1) hJ
  set a := rate 4 l J with ha
  set b := rate 4 (l + 1) J with hb
  set R := kConc 4 (l + 1) J / kConc 4 l J with hR
  set K := kConc 4 l J / kConc 4 (L + 1) J with hK
  have ha0 : 0 < a := rate_pos' l hJ
  have hb0 : 0 < b := rate_pos' (l + 1) hJ
  have hR0 : 0 ≤ R := (div_pos k1 k0).le
  have hK0 : 0 ≤ K := (div_pos k0 kL).le
  have hRK : kConc 4 (l + 1) J / kConc 4 (L + 1) J = R * K := by
    rw [hR, hK]; field_simp
  rw [hRK, Real.sqrt_mul hR0 K, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg K)
  -- b √R ≤ a
  have hba : b ≤ (J + l + 1) / l * a := by
    have h1 := rate_lt' (l + 1) hJ
    have h2 := rate_ge l hJ
    push_cast at h1
    have e : 1 + ((l : ℝ) + 1) / J = (J + l + 1) / l * ((l : ℝ) / J) := by field_simp; ring
    rw [e] at h1
    have hpos : 0 ≤ (J + l + 1) / l := by positivity
    calc b ≤ (J + l + 1) / l * ((l : ℝ) / J) := h1.le
      _ ≤ (J + l + 1) / l * a := mul_le_mul_of_nonneg_left h2 hpos
  have hRle := ratio_le l hJ
  have hsq : (b * Real.sqrt R) ^ 2 ≤ a ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hR0]
    have hb2 : b ^ 2 ≤ ((J + l + 1) / l) ^ 2 * a ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hb0.le hba 2
    calc b ^ 2 * R ≤ ((J + l + 1) / l) ^ 2 * a ^ 2 * R := mul_le_mul_of_nonneg_right hb2 hR0
      _ ≤ ((J + l + 1) / l) ^ 2 * a ^ 2 * (J / (2 * (l : ℝ) + 3)) :=
          mul_le_mul_of_nonneg_left hRle (by positivity)
      _ = (((J + l + 1) / l) ^ 2 * (J / (2 * (l : ℝ) + 3))) * a ^ 2 := by ring
      _ ≤ 1 * a ^ 2 := mul_le_mul_of_nonneg_right hq (by positivity)
      _ = a ^ 2 := one_mul _
  have hx0 : 0 ≤ b * Real.sqrt R := mul_nonneg hb0.le (Real.sqrt_nonneg R)
  nlinarith [hsq, hx0, ha0]

/-- the tail from AE on: g_l ≤ g_AE for every l ≥ AE -/
theorem g_tail {L A : ℕ} {J : ℝ} (hJ : 0 < J) (hA : 1 ≤ A)
    (hq : ∀ l, A ≤ l → ((J + l + 1) / l) ^ 2 * (J / (2 * (l : ℝ) + 3)) ≤ 1) :
    ∀ n : ℕ, rate 4 (A + n) J * Real.sqrt (kConc 4 (A + n) J / kConc 4 (L + 1) J) ≤
      rate 4 A J * Real.sqrt (kConc 4 A J / kConc 4 (L + 1) J) := by
  intro n
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have := g_succ_le (L := L) (l := A + n) hJ (by omega) (hq (A + n) (by omega))
    rw [show A + (n + 1) = A + n + 1 by omega]
    exact le_trans this ih


/-- the tail ratio bound in a clean context -/
theorem tail_ratio_le {J Jh A m : ℝ} (hJ : 0 < J) (hJJ : J ≤ Jh) (hA : 0 < A) (hAm : A ≤ m) :
    ((J + m + 1) / m) ^ 2 * (J / (2 * m + 3)) ≤ (A + 1 + Jh) / A * ((A + 1 + Jh) / A) * Jh / (2 * A + 3) := by
  have hm0 : 0 < m := lt_of_lt_of_le hA hAm
  have hJh0 : 0 < Jh := lt_of_lt_of_le hJ hJJ
  have hb1 : (J + m + 1) / m ≤ (A + 1 + Jh) / A := by
    rw [div_le_div_iff₀ hm0 hA]
    have h := mul_le_mul hJJ hAm hA.le hJh0.le
    linarith
  have hb2 : J / (2 * m + 3) ≤ Jh / (2 * A + 3) := by
    calc J / (2 * m + 3) ≤ Jh / (2 * m + 3) := div_le_div_of_nonneg_right hJJ (by positivity)
      _ ≤ Jh / (2 * A + 3) := div_le_div_of_nonneg_left hJh0.le (by positivity) (by linarith)
  have hb1' : ((J + m + 1) / m) ^ 2 ≤ ((A + 1 + Jh) / A) ^ 2 := pow_le_pow_left₀ (by positivity) hb1 2
  calc ((J + m + 1) / m) ^ 2 * (J / (2 * m + 3)) ≤ ((A + 1 + Jh) / A) ^ 2 * (Jh / (2 * A + 3)) :=
        mul_le_mul hb1' hb2 (by positivity) (by positivity)
    _ = (A + 1 + Jh) / A * ((A + 1 + Jh) / A) * Jh / (2 * A + 3) := by ring

/-! ### L5.4: r_Q -/

theorem rQ_holds : stmt_rQ := by
  intro iv cf hH hok J hJ l hl
  have hH' := hH
  obtain ⟨hmod, ⟨⟨he, hhe, _, _⟩, _, _, _⟩, _, _, hpos, hcf⟩ := hH'
  have hLL : cf.LL = iv.L := by unfold Cfg.LL; exact hcf
  have hAE : cf.AE = iv.L + 59 := by unfold Cfg.AE; omega
  have hcl := J0Q_cast iv he
  have hch := hQ_cast iv hhe
  have h2Q : (0 : ℝ) < 2 ^ Q := by positivity
  have hJl : 0 < G2Num.Link5c.J0F iv - G2Num.Link5c.hF iv := by
    have hq : (0 : ℝ) < ((J0Q iv - hQ iv : ℤ) : ℝ) := by exact_mod_cast hpos
    push_cast at hq
    rw [hcl, hch] at hq
    nlinarith
  have hJ0 : 0 < J := lt_of_lt_of_le hJl hJ.1
  have hJJ : J ≤ G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv := hJ.2
  have hJh0 : 0 < G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv := lt_of_lt_of_le hJ0 hJJ
  -- the ok facts and the rQ spec
  unfold tcOf at hok ⊢
  rw [hmod] at hok ⊢
  obtain ⟨hq5, hkl⟩ := tc_ok4_tail _ _ _ _ _ hok
  rw [tc_rQ4, rQOf_eq]
  -- enclosures over the interval
  have hr : ∀ m ≤ cf.AE, ((BIof iv cf).r[m]!).Mem (rate 4 m J) := fun m hm => (bessel_r_holds iv cf hH m hm J hJ).1
  have hk : ∀ m ≤ cf.AE, ((BIof iv cf).k[m]!).Mem (kConc 4 m J) := fun m hm => bessel_k_holds iv cf hH m hm J hJ
  have hkL := hk (cf.LL + 1) (by omega)
  have hc0 : 0 < ((BIof iv cf).k[cf.LL + 1]!.lo) := by
    have := of_decide_eq_true hkl
    exact this
  have hcpos : (0 : ℝ) < ((BIof iv cf).k[cf.LL + 1]!.lo : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hc0) h2Q
  have hck : ((BIof iv cf).k[cf.LL + 1]!.lo : ℝ) / 2 ^ Q ≤ kConc 4 (cf.LL + 1) J := by
    rw [div_le_iff₀ h2Q]; exact hkL.1
  have hpt := SI.mem_pt ((BIof iv cf).k[cf.LL + 1]!.lo)
  -- the finite bound
  have hfin : ∀ m, m ≤ cf.AE → rate 4 m J * Real.sqrt (kConc 4 m J / kConc 4 (cf.LL + 1) J) ≤
      (((BIof iv cf).r[m]! * SI.sqrt ((BIof iv cf).k[m]! / SI.pt (BIof iv cf).k[cf.LL + 1]!.lo)).hi : ℝ) / 2 ^ Q := by
    intro m hm
    have hkm0 := kConc_nonneg' (N := 4) (by norm_num) m hJ0.le
    have hdiv := SI.mem_div (hk m hm) hpt (Or.inl (by show 0 < (BIof iv cf).k[cf.LL + 1]!.lo; exact hc0))
    have hsq := SI.mem_sqrt hdiv (div_nonneg hkm0 hcpos.le)
    have hle := le_hi_of_mem (SI.mem_mul (hr m hm) hsq)
    have hrate := (rate_pos' m hJ0).le
    calc rate 4 m J * Real.sqrt (kConc 4 m J / kConc 4 (cf.LL + 1) J)
        ≤ rate 4 m J * Real.sqrt (kConc 4 m J / (((BIof iv cf).k[cf.LL + 1]!.lo : ℝ) / 2 ^ Q)) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hkm0 hcpos hck)) hrate
      _ ≤ _ := hle
  -- the running maximum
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
  -- the tail ratio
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
  have hB : (SI.ofInt (2 * (cf.AE : ℤ) + 3)).Mem (2 * (cf.AE : ℝ) + 3) := by
    have := SI.mem_ofInt (2 * (cf.AE : ℤ) + 3); push_cast at this; exact this
  have hlo0 : 0 < (SI.ofInt (cf.AE : ℤ)).lo := by
    show 0 < (cf.AE : ℤ) * SQ; exact mul_pos (by rw [hAE]; positivity) SQ_pos
  have hloB : 0 < (SI.ofInt (2 * (cf.AE : ℤ) + 3)).lo := by
    have h23 : (0 : ℤ) < 2 * (cf.AE : ℤ) + 3 := by omega
    show 0 < (2 * (cf.AE : ℤ) + 3) * SQ; exact mul_pos h23 SQ_pos
  have hv := SI.mem_div (SI.mem_add hA1 hJa) hA0 (Or.inl hlo0)
  have hq5m := SI.mem_div (SI.mem_mul (SI.mem_mul hv hv) hJa) hB (Or.inl hloB)
  have hq5lt : ((cf.AE : ℝ) + 1 + (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv)) / (cf.AE : ℝ) *
      (((cf.AE : ℝ) + 1 + (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv)) / (cf.AE : ℝ)) *
      (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv) / (2 * (cf.AE : ℝ) + 3) < 1 := by
    have h1 := hq5m.2
    have h2 : (qr5Of cf (SI.pt (J0Q iv + hQ iv))).hi < SQ := of_decide_eq_true hq5
    have h3 : ((qr5Of cf (SI.pt (J0Q iv + hQ iv))).hi : ℝ) < 2 ^ Q := by
      rw [← SQ_cast]; exact_mod_cast h2
    have h4 := lt_of_le_of_lt h1 h3
    have := (mul_lt_iff_lt_one_left h2Q).mp h4
    exact this
  have hqm : ∀ m, cf.AE ≤ m → ((J + m + 1) / m) ^ 2 * (J / (2 * (m : ℝ) + 3)) ≤ 1 := by
    intro m hm
    have hmR : (cf.AE : ℝ) ≤ m := by exact_mod_cast hm
    exact le_trans (tail_ratio_le hJ0 hJJ hA0pos hmR) hq5lt.le
  -- the three ranges of l
  rw [hLL] at hfin hle_rQ ⊢
  rcases (show l = iv.L + 1 ∨ (iv.L + 2 ≤ l ∧ l ≤ cf.AE) ∨ cf.AE < l by omega) with h1 | h2 | h3
  · subst h1
    rw [div_self (kConc_pos (N := 4) (by norm_num) (iv.L + 1) hJ0).ne', Real.sqrt_one, mul_one]
    have := le_hi_of_mem (hr (iv.L + 1) (by omega))
    rw [hLL] at hinit
    calc rate 4 (iv.L + 1) J ≤ ((BIof iv cf).r[iv.L + 1]!.hi : ℝ) / 2 ^ Q := this
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hinit) h2Q.le
  · exact le_trans (hfin l h2.2) (hle_rQ l h2.1 h2.2)
  · have htail := g_tail (L := iv.L) (A := cf.AE) hJ0 (by omega) hqm (l - cf.AE)
    rw [show cf.AE + (l - cf.AE) = l by omega] at htail
    exact le_trans htail (le_trans (hfin cf.AE le_rfl) (hle_rQ cf.AE (by omega) le_rfl))

end G2Num.L5
