/-
G2NumX.N3RQb (L5.4 for core 5c, model 3 = o3cert6, RQb): `RQb3_holds`. The τ-summed terms carry r_{s_τ}² ≤ rr(s_τ),
rr(l) = (l/J_lo + 1)². In the cube [0, ME]³ the weighted term is at most the core's umul(rw, b2)/2^Q (sum: s1/2^Q). Outside,
`outside_of` (outside_le for g minus its cube part) three times: τ = 0, 2 with the weight rr k³ (the core's Frx) and the middle
weight k_h (≤ k_0, and ≤ k_{ME+1} beyond ME); τ = 1 with the middle weight r_h² k_h (≤ m_all, and ≤ m_Q beyond ME): the core's
folds up to AEX, and beyond AEX the decrease of rr(l) k_l from okm, ((A+1+J)/A)² J/(2A+2) < 1 at A = AEX. The tail prints the
axioms of the four Qb theorems (AxiomsN3S prints the other 17 and the #check of all 21 targets).
-/
import G2NumX.N3QbF
import G2NumX.S4cQb

set_option autoImplicit false
set_option exponentiation.threshold 1024

noncomputable section

namespace G2Num.L5

open G2S4a G2Kernel G2Num.PilotF5c

/-! ### the core's RQb at model 3 -/

def mutilC (cf : Cfg) (ks : Array SI) (Jl : SI) : ℤ :=
  (Array.range (cf.AEX + 1)).foldl (fun a l => max a (rrxC Jl l * ks[l]!).hi) 0
def mQC (cf : Cfg) (ks : Array SI) (Jl : SI) : ℤ :=
  (Array.range (cf.AEX - cf.ME)).foldl (fun a i => max a (rrxC Jl (cf.ME + 1 + i) * ks[cf.ME + 1 + i]!).hi) 0

theorem tc_RQb3 (cf : Cfg) (ks : Array SI) (BI : BTab) (Ja Jl : SI) :
    (truncConsts 3 cf ks BI Ja Jl).RQb =
      (SI.sqrt (SI.pt (s01Of 3 cf ks Jl).2 +
        SI.smulN 2 (ks[0]! * ((FrxM 3 cf ks Ja Jl).1.2 * ((FxM 3 cf ks Ja).1.1 + (FxM 3 cf ks Ja).1.2) +
          (FrxM 3 cf ks Ja Jl).1.1 * (FxM 3 cf ks Ja).1.2)) +
        SI.pt (mutilC cf ks Jl) * (FxM 3 cf ks Ja).1.2 * (SI.smulN 2 (FxM 3 cf ks Ja).1.1 + (FxM 3 cf ks Ja).1.2) +
        SI.smulN 2 (ks[cf.ME + 1]! * (FrxM 3 cf ks Ja Jl).1.1 * (FxM 3 cf ks Ja).1.1) +
        SI.pt (mQC cf ks Jl) * (FxM 3 cf ks Ja).1.1 * (FxM 3 cf ks Ja).1.1)).hi := rfl

theorem foldmax_ge (F : ℕ → ℤ) (n : ℕ) : 0 ≤ (Array.range n).foldl (fun a i => max a (F i)) 0 ∧
    ∀ i < n, F i ≤ (Array.range n).foldl (fun a i => max a (F i)) 0 := by
  rw [← Array.foldl_toList, Array.toList_range]
  obtain ⟨h0, h1⟩ := foldl_max_ge F (List.range n) 0
  exact ⟨h0, fun i hi => h1 i (List.mem_range.mpr hi)⟩

/-! ### rates, ratios and the decrease of rr k beyond AEX -/

theorem rate_sq_le3 {J Jlr : ℝ} (hJl0 : 0 < Jlr) (hJlJ : Jlr ≤ J) (l : ℕ) : rate 3 l J ^ 2 ≤ rrR Jlr l := by
  have hJ : 0 < J := lt_of_lt_of_le hJl0 hJlJ
  have h2 : (l : ℝ) / J ≤ (l : ℝ) / Jlr := div_le_div_of_nonneg_left (Nat.cast_nonneg l) hJl0 hJlJ
  unfold rrR
  exact pow_le_pow_left₀ (rate3_pos l hJ).le (by linarith [rate3_lt l hJ]) 2

theorem k_ratio3 {A l : ℕ} {J : ℝ} (hJ : 0 < J) (hl : A ≤ l) : kConc 3 (l + 1) J ≤ krR3 A J * kConc 3 l J := by
  have hk0 := kConc_pos (N := 3) (by norm_num) l hJ
  have hAl : (A : ℝ) ≤ l := by exact_mod_cast hl
  have hr := ratio3_le l hJ
  rw [div_le_iff₀ hk0] at hr
  refine le_trans hr (mul_le_mul_of_nonneg_right ?_ hk0.le)
  unfold krR3
  exact div_le_div_of_nonneg_left hJ.le (by positivity) (by linarith)

/-- rr(l) k_l(J) decreases beyond A when ((A+1+J)/A)² J/(2A+2) < 1 -/
theorem u_dec3 {A : ℕ} {J Jlr : ℝ} (hJ : 0 < J) (hJl : 0 < Jlr) (hA : 1 ≤ A)
    (hq : ((A : ℝ) + 1 + J) / A * (((A : ℝ) + 1 + J) / A) * J / (2 * (A : ℝ) + 2) < 1) (n : ℕ) :
    rrR Jlr (A + n) * kConc 3 (A + n) J ≤ rrR Jlr A * kConc 3 A J := by
  have hA0 : (0 : ℝ) < A := by exact_mod_cast hA
  have hrq0 : 0 ≤ rqR A := by unfold rqR; positivity
  have hrq : rqR A * krR3 A J ≤ 1 := by
    have h1 : ((A : ℝ) + 1) / A ≤ ((A : ℝ) + 1 + J) / A := div_le_div_of_nonneg_right (by linarith) hA0.le
    have h10 : 0 ≤ ((A : ℝ) + 1) / A := by positivity
    unfold rqR krR3
    calc ((A : ℝ) + 1) / A * (((A : ℝ) + 1) / A) * (J / (2 * (A : ℝ) + 2))
        ≤ ((A : ℝ) + 1 + J) / A * (((A : ℝ) + 1 + J) / A) * (J / (2 * (A : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul h1 h1 h10 (le_trans h10 h1)) (div_nonneg hJ.le (by positivity))
      _ ≤ 1 := by rw [← mul_div_assoc]; exact hq.le
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have hu0 : 0 ≤ rrR Jlr (A + n) * kConc 3 (A + n) J := mul_nonneg (rrR_nonneg _ _) (kConc3_nonneg hJ.le _)
    calc rrR Jlr (A + (n + 1)) * kConc 3 (A + (n + 1)) J
        ≤ (rqR A * rrR Jlr (A + n)) * (krR3 A J * kConc 3 (A + n) J) :=
          mul_le_mul (rrR_ratio (l := A + n) hJl hA (by omega)) (k_ratio3 (l := A + n) hJ (by omega))
            (kConc_pos (N := 3) (by norm_num) _ hJ).le (mul_nonneg hrq0 (rrR_nonneg _ _))
      _ = (rqR A * krR3 A J) * (rrR Jlr (A + n) * kConc 3 (A + n) J) := by ring
      _ ≤ rrR Jlr A * kConc 3 A J := le_trans (mul_le_of_le_one_left hu0 hrq) ih

/-! ### the τ-weighted terms and the cube -/

/-- the τ-weighted boundary term of Trunc5 norm_QL_RKhalf_V_sq at N = 3 -/
def gR (J : ℝ) (L : ℕ) (τ : Fin 3) (s : Fin 3 → ℕ) : ℝ :=
  if s ∈ G2S4a.box L then 0 else rate 3 (s τ) J ^ 2 * kS 3 J s * (kConc 3 (s 0) J * kConc 3 (s 2) J) ^ 2 * Theta 3 s

theorem gR_le {J Jh : ℝ} (hJ : 0 < J) (hJJ : J ≤ Jh) (L : ℕ) (τ : Fin 3) (s : Fin 3 → ℕ) :
    0 ≤ gR J L τ s ∧
      gR J L τ s ≤ rate 3 (s τ) J ^ 2 * (kConc 3 (s 0) Jh ^ 3 * kConc 3 (s 1) J * kConc 3 (s 2) Jh ^ 3 * Theta 3 s) := by
  have hT := Theta_nonneg (N := 3) s
  have m := fun l => kConc_mono (N := 3) (by norm_num) l hJ.le hJJ
  have nJ := fun l => kConc3_nonneg hJ.le l
  have nh := fun l => kConc3_nonneg (le_trans hJ.le hJJ) l
  have hle : kConc 3 (s 0) J ^ 3 * kConc 3 (s 1) J * kConc 3 (s 2) J ^ 3 ≤
      kConc 3 (s 0) Jh ^ 3 * kConc 3 (s 1) J * kConc 3 (s 2) Jh ^ 3 :=
    mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (nJ _) (m _) 3) (nJ _)) (pow_le_pow_left₀ (nJ _) (m _) 3)
      (pow_nonneg (nJ _) 3) (mul_nonneg (pow_nonneg (nh _) 3) (nJ _))
  have h0 : 0 ≤ kConc 3 (s 0) J ^ 3 * kConc 3 (s 1) J * kConc 3 (s 2) J ^ 3 :=
    mul_nonneg (mul_nonneg (pow_nonneg (nJ _) 3) (nJ _)) (pow_nonneg (nJ _) 3)
  unfold gR
  split_ifs
  · exact ⟨le_rfl, mul_nonneg (sq_nonneg _) (mul_nonneg (le_trans h0 hle) hT)⟩
  · have e : rate 3 (s τ) J ^ 2 * kS 3 J s * (kConc 3 (s 0) J * kConc 3 (s 2) J) ^ 2 * Theta 3 s =
        rate 3 (s τ) J ^ 2 * (kConc 3 (s 0) J ^ 3 * kConc 3 (s 1) J * kConc 3 (s 2) J ^ 3 * Theta 3 s) := by
      unfold kS; rw [Fin.prod_univ_three]; ring
    rw [e]
    exact ⟨mul_nonneg (sq_nonneg _) (mul_nonneg h0 hT),
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle hT) (sq_nonneg _)⟩

def cubeRF3 (cf : Cfg) (ks : Array SI) (Jl : SI) (t h b : ℕ) : ℝ :=
  if condC cf t h b = true then ((umul (rwC cf Jl t h b) (b2C3 cf ks t h b) : ℤ) : ℝ) / 2 ^ Q else 0

theorem s1_cast3 (cf : Cfg) (ks : Array SI) (Jl : SI) :
    ((s01Of 3 cf ks Jl).2 : ℝ) / 2 ^ Q = ∑ t ∈ Finset.range (cf.ME + 1), ∑ h ∈ Finset.range (cf.ME + 1),
      ∑ b ∈ Finset.range (cf.ME + 1), cubeRF3 cf ks Jl t h b := by
  rw [s01Of_eq3]
  dsimp only
  rw [cast_range'_sum, Finset.sum_div]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [cast_range'_sum, Finset.sum_div]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  rw [cast_range'_sum, Finset.sum_div]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  unfold cubeRF3
  split_ifs <;> simp

/-- the three τ-weighted terms at a cube point are at most the core's umul(rw, b2)/2^Q -/
theorem cube_ptR3 {cf : Cfg} {ks : Array SI} {Jl : SI} {J Jh Jlr : ℝ} (hJ : 0 < J) (hJJ : J ≤ Jh) (hJl0 : 0 < Jlr)
    (hJlJ : Jlr ≤ J) (hks : ∀ l ≤ cf.ME, (ks[l]!).Mem (kConc 3 l Jh))
    (hrb : ∀ l ≤ cf.ME, (l : ℝ) / Jlr + 1 ≤ ((rbuC cf Jl)[l]! : ℝ) / 2 ^ Q) {t h b : ℕ} (ht : t ≤ cf.ME) (hh : h ≤ cf.ME)
    (hb : b ≤ cf.ME) :
    gR J cf.LL 0 ![t, h, b] + gR J cf.LL 1 ![t, h, b] + gR J cf.LL 2 ![t, h, b] ≤ cubeRF3 cf ks Jl t h b := by
  have hc := cube_term_le3 hJ.le hJJ hks ht hh hb
  have hT0 : 0 ≤ kS 3 J ![t, h, b] * (kConc 3 t J * kConc 3 b J) ^ 2 * Theta 3 ![t, h, b] :=
    mul_nonneg (mul_nonneg (kS_nonneg (by norm_num) hJ.le _) (sq_nonneg _)) (Theta_nonneg _)
  have hv : ∀ l : ℕ, 0 ≤ (l : ℝ) / Jlr + 1 := fun l => add_nonneg (div_nonneg (Nat.cast_nonneg l) hJl0.le) zero_le_one
  have hr : ∀ l ≤ cf.ME, rrR Jlr l ≤ ((umul (rbuC cf Jl)[l]! (rbuC cf Jl)[l]! : ℤ) : ℝ) / 2 ^ Q := fun l hl => by
    have := umul_le' (hrb l hl) (hrb l hl) (hv l) (hv l)
    unfold rrR; rw [sq]; exact this
  have hsum : rrR Jlr t + rrR Jlr h + rrR Jlr b ≤ ((rwC cf Jl t h b : ℤ) : ℝ) / 2 ^ Q := by
    have := add_le_add (add_le_add (hr t ht) (hr h hh)) (hr b hb)
    unfold rwC; push_cast; rw [add_div, add_div]; exact this
  have hrr0 : 0 ≤ rrR Jlr t + rrR Jlr h + rrR Jlr b :=
    add_nonneg (add_nonneg (rrR_nonneg Jlr t) (rrR_nonneg Jlr h)) (rrR_nonneg Jlr b)
  have hmain := umul_le' hsum hc hrr0 hT0
  have hcf0 : 0 ≤ cubeRF3 cf ks Jl t h b := by
    unfold cubeRF3; split_ifs
    · exact le_trans (mul_nonneg hrr0 hT0) hmain
    · exact le_rfl
  unfold gR
  by_cases hin : ![t, h, b] ∈ G2S4a.box cf.LL
  · rw [ite_eq_left hin, ite_eq_left hin, ite_eq_left hin]; linarith
  rw [ite_eq_right hin, ite_eq_right hin, ite_eq_right hin]
  by_cases hadm : adm t h b
  · have hm : ¬ (t ≤ cf.LL ∧ h ≤ cf.LL ∧ b ≤ cf.LL) := fun hc' => hin ((mem_box_iff cf.LL _).mpr hc')
    have hcond : condC cf t h b = true := by
      unfold condC
      rw [Bool.and_eq_true, admB_iff]
      refine ⟨hadm, decide_eq_true ?_⟩
      show cf.LL < max (max t h) b
      rw [lt_max_iff, lt_max_iff]; omega
    unfold cubeRF3; rw [ite_eq_left hcond]
    have hle := add_le_add (add_le_add (rate_sq_le3 hJl0 hJlJ t) (rate_sq_le3 hJl0 hJlJ h)) (rate_sq_le3 hJl0 hJlJ b)
    calc rate 3 t J ^ 2 * kS 3 J ![t, h, b] * (kConc 3 t J * kConc 3 b J) ^ 2 * Theta 3 ![t, h, b] +
          rate 3 h J ^ 2 * kS 3 J ![t, h, b] * (kConc 3 t J * kConc 3 b J) ^ 2 * Theta 3 ![t, h, b] +
          rate 3 b J ^ 2 * kS 3 J ![t, h, b] * (kConc 3 t J * kConc 3 b J) ^ 2 * Theta 3 ![t, h, b]
        = (rate 3 t J ^ 2 + rate 3 h J ^ 2 + rate 3 b J ^ 2) *
            (kS 3 J ![t, h, b] * (kConc 3 t J * kConc 3 b J) ^ 2 * Theta 3 ![t, h, b]) := by ring
      _ ≤ (rrR Jlr t + rrR Jlr h + rrR Jlr b) *
            (kS 3 J ![t, h, b] * (kConc 3 t J * kConc 3 b J) ^ 2 * Theta 3 ![t, h, b]) :=
          mul_le_mul_of_nonneg_right hle hT0
      _ ≤ _ := hmain
  · rw [Theta3_eq_zero_of_not_adm ![t, h, b] hadm]; simp only [mul_zero, add_zero]; exact hcf0

/-- outside_le for a nonnegative g minus its cube part: Σ g ≤ the cube sum + the outside bound -/
theorem outside_of {g : (Fin 3 → ℕ) → ℝ} {A : ℝ} (hg : HasSum g A) (hg0 : ∀ s, 0 ≤ g s) {ME : ℕ}
    {a w c AD CD : ℕ → ℝ} {W0 W1 AT CT : ℝ} (ha : ∀ l, 0 ≤ a l) (hc : ∀ l, 0 ≤ c l) (hW0 : 0 ≤ W0) (hW1 : 0 ≤ W1)
    (hAD : ∀ l : ℕ, (2 * (l : ℝ) + 1) * a l = AD l) (hCD : ∀ l : ℕ, (2 * (l : ℝ) + 1) * c l = CD l)
    (hpt : ∀ s : Fin 3 → ℕ, g s ≤ a (s 0) * w (s 1) * c (s 2) * Theta 3 s)
    (hw0 : ∀ h, w h ≤ W0) (hw1 : ∀ h, ME < h → w h ≤ W1) (hsa : Summable AD) (hsc : Summable CD)
    (hAT : ∑' n, AD (ME + 1 + n) ≤ AT) (hCT : ∑' n, CD (ME + 1 + n) ≤ CT) :
    A ≤ (∑ t ∈ Finset.range (ME + 1), ∑ h ∈ Finset.range (ME + 1), ∑ b ∈ Finset.range (ME + 1), g ![t, h, b]) +
      (W0 * ((lowS AD ME + AT) * (lowS CD ME + CT) - lowS AD ME * lowS CD ME) + W1 * (lowS AD ME * lowS CD ME)) := by
  have hc0 : ∀ s : Fin 3 → ℕ, 0 ≤ (if s 0 ≤ ME ∧ s 1 ≤ ME ∧ s 2 ≤ ME then g s else 0) := fun s => by
    split_ifs
    · exact hg0 s
    · exact le_rfl
  have h := outside_le (hg.sub (hasSum_cube g ME)) (ME := ME) (a := a) (w := w) (c := c)
    (fun s => show 0 ≤ g s - (if s 0 ≤ ME ∧ s 1 ≤ ME ∧ s 2 ≤ ME then g s else 0) by
      by_cases hs : s 0 ≤ ME ∧ s 1 ≤ ME ∧ s 2 ≤ ME
      · rw [ite_eq_left hs, sub_self]
      · rw [ite_eq_right hs, sub_zero]; exact hg0 s)
    ha hc hW0 hW1 hAD hCD
    (fun s h0 h1 h2 => show g s - (if s 0 ≤ ME ∧ s 1 ≤ ME ∧ s 2 ≤ ME then g s else 0) = 0 by
      rw [ite_eq_left ⟨h0, h1, h2⟩, sub_self])
    (fun s => show g s - (if s 0 ≤ ME ∧ s 1 ≤ ME ∧ s 2 ≤ ME then g s else 0) ≤ a (s 0) * w (s 1) * c (s 2) * Theta 3 s by
      linarith [hpt s, hc0 s])
    hw0 hw1 hsa hsc hAT hCT
  linarith

/-! ### L5.4, model 3: RQb -/

theorem RQb3_holds : stmt_RQb3 := by
  intro iv cf hH hok J hJ
  obtain ⟨hJh, hJa, hLL, hMEA, -, hks, hs3, hX1, X2, hX2m, hX2le⟩ := qb3_env hH hok
  obtain ⟨hmod, ⟨⟨he, hhe, _, _⟩, _, _, _⟩, _, _, hpos, hcf⟩ := hH
  obtain ⟨hJl0, _⟩ := endpoints_pos he hhe hpos
  have hJ0 : 0 < J := lt_of_lt_of_le hJl0 hJ.1
  have hJJ : J ≤ G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv := hJ.2
  have hJlJ : G2Num.Link5c.J0F iv - G2Num.Link5c.hF iv ≤ J := hJ.1
  have hA1 : 1 ≤ cf.AEX := by unfold Cfg.AEX; omega
  have hlo : 0 < (SI.pt (J0Q iv - hQ iv)).lo := hpos
  have hJlm : (SI.pt (J0Q iv - hQ iv)).Mem (G2Num.Link5c.J0F iv - G2Num.Link5c.hF iv) := by
    have := SI.mem_pt (J0Q iv - hQ iv)
    have e : ((J0Q iv - hQ iv : ℤ) : ℝ) / 2 ^ Q = G2Num.Link5c.J0F iv - G2Num.Link5c.hF iv := by
      push_cast; rw [J0Q_cast iv he, hQ_cast iv hhe]; field_simp
    rwa [e] at this
  rw [← hLL]
  unfold tcOf at hok ⊢
  rw [hmod] at hok ⊢
  obtain ⟨-, hqFr, hqm⟩ := tc_ok3_qb _ _ _ _ _ hok
  rw [tc_RQb3]
  set Jh := G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv with hJhd
  set Jlr := G2Num.Link5c.J0F iv - G2Num.Link5c.hF iv with hJlrd
  set ks := ksOf iv cf with hksd
  set Ja := SI.pt (J0Q iv + hQ iv) with hJad
  set Jl := SI.pt (J0Q iv - hQ iv) with hJld
  have nh := fun l => kConc3_nonneg hJh.le l
  have h2Q : (0 : ℝ) < 2 ^ Q := by positivity
  -- the Frx sums: rr(l) K3T(l) with the ratio rqR m2R3 krR3³
  have hrq0 : 0 ≤ rqR cf.AEX := by unfold rqR; positivity
  have hm20 : 0 ≤ m2R3 cf.AEX := by unfold m2R3; positivity
  have hkr0 : 0 ≤ krR3 cf.AEX Jh := by unfold krR3; exact div_nonneg hJh.le (by positivity)
  have hkr := mem_krx3 cf hJa
  obtain ⟨hr3, hXR1, XR2, hXR2m, hXR2le⟩ := sumsx_bound (cf := cf) (wf := fun l => rrxC Jl l * k3M 3 ks l)
    (a := fun l => rrR Jlr l * K3T Jh l) hMEA (fun l => mul_nonneg (rrR_nonneg _ _) (K3T_nonneg hJh.le l))
    (fun l hl => SI.mem_mul (mem_rrxC hJlm hlo l) (mem_k3M3 (hks l hl)))
    (SI.mem_mul (SI.mem_mul (SI.mem_mul (SI.mem_mul (mem_rqxC cf (by omega)) (mem_m2x3 cf)) hkr) hkr) hkr) hqFr
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hrq0 hm20) hkr0) hkr0) hkr0)
    (fun l hl => show rrR Jlr (l + 1) * K3T Jh (l + 1) ≤ (rqR cf.AEX * m2R3 cf.AEX * krR3 cf.AEX Jh * krR3 cf.AEX Jh *
        krR3 cf.AEX Jh) * (rrR Jlr l * K3T Jh l) by
      calc rrR Jlr (l + 1) * K3T Jh (l + 1) ≤ (rqR cf.AEX * rrR Jlr l) *
            ((m2R3 cf.AEX * krR3 cf.AEX Jh * krR3 cf.AEX Jh * krR3 cf.AEX Jh) * K3T Jh l) :=
          mul_le_mul (rrR_ratio hJl0 hA1 hl) (K3T_ratio hJh hl) (K3T_nonneg hJh.le _) (mul_nonneg hrq0 (rrR_nonneg _ _))
        _ = (rqR cf.AEX * m2R3 cf.AEX * krR3 cf.AEX Jh * krR3 cf.AEX Jh * krR3 cf.AEX Jh) * (rrR Jlr l * K3T Jh l) := by
          ring)
  have hXR1' : (FrxM 3 cf ks Ja Jl).1.1.Mem (lowS (fun l => rrR Jlr l * K3T Jh l) cf.ME) := hXR1
  -- okm: rr(l) k_l(Jh) decreases beyond AEX
  have hq : ((cf.AEX : ℝ) + 1 + Jh) / cf.AEX * (((cf.AEX : ℝ) + 1 + Jh) / cf.AEX) * Jh / (2 * (cf.AEX : ℝ) + 2) < 1 := by
    have hp : ∀ z : ℤ, 0 < z → 0 < (SI.ofInt z).lo := fun z hz => by show 0 < z * SQ; exact mul_pos hz SQ_pos
    have hvx := SI.mem_div (SI.mem_add (SI.mem_ofInt ((cf.AEX : ℤ) + 1)) hJa) (SI.mem_ofInt (cf.AEX : ℤ))
      (Or.inl (hp _ (by omega)))
    have h := lt_one_of_mem (SI.mem_div (SI.mem_mul (SI.mem_mul hvx hvx) hJa) (SI.mem_ofInt (2 * (cf.AEX : ℤ) + 2))
      (Or.inl (hp _ (by omega)))) hqm
    push_cast at h
    exact h
  have hdec : ∀ l, cf.AEX ≤ l → rrR Jlr l * kConc 3 l Jh ≤ rrR Jlr cf.AEX * kConc 3 cf.AEX Jh := fun l hl => by
    have := u_dec3 hJh hJl0 hA1 hq (l - cf.AEX)
    rwa [show cf.AEX + (l - cf.AEX) = l by omega] at this
  -- the middle weight of τ = 1: r_h² k_h ≤ W for all h ≥ lo once rr(l) k_l(Jh) ≤ W on [lo, AEX]
  have hcap : ∀ (W : ℝ) (lo : ℕ), lo ≤ cf.AEX → (∀ l, lo ≤ l → l ≤ cf.AEX → rrR Jlr l * kConc 3 l Jh ≤ W) →
      ∀ h, lo ≤ h → rate 3 h J ^ 2 * kConc 3 h J ≤ W := fun W lo hlo' hW h hh => by
    have h1 : rate 3 h J ^ 2 * kConc 3 h J ≤ rrR Jlr h * kConc 3 h Jh :=
      mul_le_mul (rate_sq_le3 hJl0 hJlJ h) (kConc_mono (N := 3) (by norm_num) h hJ0.le hJJ) (kConc3_nonneg hJ0.le h)
        (rrR_nonneg _ _)
    by_cases hA : h ≤ cf.AEX
    · exact le_trans h1 (hW h hh hA)
    · exact le_trans h1 (le_trans (hdec h (by omega)) (hW _ hlo' le_rfl))
  have hku : ∀ l ≤ cf.AEX, rrR Jlr l * kConc 3 l Jh ≤ ((rrxC Jl l * ks[l]!).hi : ℝ) / 2 ^ Q := fun l hl =>
    hi_ge_of_mem (SI.mem_mul (mem_rrxC hJlm hlo l) (hks l hl))
  obtain ⟨hmu0, hmu⟩ := foldmax_ge (fun l => (rrxC Jl l * ks[l]!).hi) (cf.AEX + 1)
  obtain ⟨hmQ0, hmQ⟩ := foldmax_ge (fun i => (rrxC Jl (cf.ME + 1 + i) * ks[cf.ME + 1 + i]!).hi) (cf.AEX - cf.ME)
  have hW0 := hcap ((mutilC cf ks Jl : ℝ) / 2 ^ Q) 0 (Nat.zero_le _) (fun l _ hl => le_trans (hku l hl)
    (div_le_div_of_nonneg_right (by exact_mod_cast (hmu l (by omega) : (rrxC Jl l * ks[l]!).hi ≤ mutilC cf ks Jl)) h2Q.le))
  have hW1 := hcap ((mQC cf ks Jl : ℝ) / 2 ^ Q) (cf.ME + 1) (by omega) (fun l hl1 hl2 => by
    have h3 := (hmQ (l - cf.ME - 1) (by omega) :
      (rrxC Jl (cf.ME + 1 + (l - cf.ME - 1)) * ks[cf.ME + 1 + (l - cf.ME - 1)]!).hi ≤ mQC cf ks Jl)
    rw [show cf.ME + 1 + (l - cf.ME - 1) = l by omega] at h3
    exact le_trans (hku l hl2) (div_le_div_of_nonneg_right (by exact_mod_cast h3) h2Q.le))
  -- the three τ-sums
  have hgR : ∀ τ : Fin 3, HasSum (gR J cf.LL τ) (‖QL 3 cf.LL (RKhalf 3 J τ (Vop 3 J (one 3)))‖ ^ 2) := fun τ =>
    norm_QL_RKhalf_V_sq (by norm_num) hJ0 cf.LL τ
  have hR : ∀ s : Fin 3 → ℕ, 0 ≤ kConc 3 (s 0) Jh ^ 3 * kConc 3 (s 1) J * kConc 3 (s 2) Jh ^ 3 * Theta 3 s := fun s =>
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (nh _) 3) (kConc3_nonneg hJ0.le _)) (pow_nonneg (nh _) 3)) (Theta_nonneg _)
  have hO0 := outside_of (hgR 0) (fun s => (gR_le hJ0 hJJ cf.LL 0 s).1) (ME := cf.ME)
    (a := fun l => rrR Jlr l * kConc 3 l Jh ^ 3) (w := fun h => kConc 3 h J) (c := fun l => kConc 3 l Jh ^ 3)
    (AD := fun l => rrR Jlr l * K3T Jh l) (CD := K3T Jh) (W0 := kConc 3 0 Jh) (W1 := kConc 3 (cf.ME + 1) Jh)
    (fun l => mul_nonneg (rrR_nonneg _ _) (pow_nonneg (nh l) 3)) (fun l => pow_nonneg (nh l) 3) (nh 0) (nh _)
    (fun l => show (2 * (l : ℝ) + 1) * (rrR Jlr l * kConc 3 l Jh ^ 3) = rrR Jlr l * K3T Jh l by unfold K3T; ring)
    (fun l => rfl)
    (fun s => show gR J cf.LL 0 s ≤ rrR Jlr (s 0) * kConc 3 (s 0) Jh ^ 3 * kConc 3 (s 1) J * kConc 3 (s 2) Jh ^ 3 *
        Theta 3 s by
      calc gR J cf.LL 0 s
          ≤ rate 3 (s 0) J ^ 2 * (kConc 3 (s 0) Jh ^ 3 * kConc 3 (s 1) J * kConc 3 (s 2) Jh ^ 3 * Theta 3 s) :=
            (gR_le hJ0 hJJ cf.LL 0 s).2
        _ ≤ rrR Jlr (s 0) * (kConc 3 (s 0) Jh ^ 3 * kConc 3 (s 1) J * kConc 3 (s 2) Jh ^ 3 * Theta 3 s) :=
            mul_le_mul_of_nonneg_right (rate_sq_le3 hJl0 hJlJ _) (hR s)
        _ = _ := by ring)
    (fun h => (kw3 hJ0 hJJ cf.ME h).1) (fun h hh => (kw3 hJ0 hJJ cf.ME h).2 hh) hr3 hs3 hXR2le hX2le
  have hO2 := outside_of (hgR 2) (fun s => (gR_le hJ0 hJJ cf.LL 2 s).1) (ME := cf.ME)
    (a := fun l => kConc 3 l Jh ^ 3) (w := fun h => kConc 3 h J) (c := fun l => rrR Jlr l * kConc 3 l Jh ^ 3)
    (AD := K3T Jh) (CD := fun l => rrR Jlr l * K3T Jh l) (W0 := kConc 3 0 Jh) (W1 := kConc 3 (cf.ME + 1) Jh)
    (fun l => pow_nonneg (nh l) 3) (fun l => mul_nonneg (rrR_nonneg _ _) (pow_nonneg (nh l) 3)) (nh 0) (nh _)
    (fun l => rfl)
    (fun l => show (2 * (l : ℝ) + 1) * (rrR Jlr l * kConc 3 l Jh ^ 3) = rrR Jlr l * K3T Jh l by unfold K3T; ring)
    (fun s => show gR J cf.LL 2 s ≤ kConc 3 (s 0) Jh ^ 3 * kConc 3 (s 1) J * (rrR Jlr (s 2) * kConc 3 (s 2) Jh ^ 3) *
        Theta 3 s by
      calc gR J cf.LL 2 s
          ≤ rate 3 (s 2) J ^ 2 * (kConc 3 (s 0) Jh ^ 3 * kConc 3 (s 1) J * kConc 3 (s 2) Jh ^ 3 * Theta 3 s) :=
            (gR_le hJ0 hJJ cf.LL 2 s).2
        _ ≤ rrR Jlr (s 2) * (kConc 3 (s 0) Jh ^ 3 * kConc 3 (s 1) J * kConc 3 (s 2) Jh ^ 3 * Theta 3 s) :=
            mul_le_mul_of_nonneg_right (rate_sq_le3 hJl0 hJlJ _) (hR s)
        _ = _ := by ring)
    (fun h => (kw3 hJ0 hJJ cf.ME h).1) (fun h hh => (kw3 hJ0 hJJ cf.ME h).2 hh) hs3 hr3 hX2le hXR2le
  have hO1 := outside_of (hgR 1) (fun s => (gR_le hJ0 hJJ cf.LL 1 s).1) (ME := cf.ME)
    (a := fun l => kConc 3 l Jh ^ 3) (w := fun h => rate 3 h J ^ 2 * kConc 3 h J) (c := fun l => kConc 3 l Jh ^ 3)
    (AD := K3T Jh) (CD := K3T Jh) (W0 := (mutilC cf ks Jl : ℝ) / 2 ^ Q) (W1 := (mQC cf ks Jl : ℝ) / 2 ^ Q)
    (fun l => pow_nonneg (nh l) 3) (fun l => pow_nonneg (nh l) 3)
    (div_nonneg (by exact_mod_cast (hmu0 : 0 ≤ mutilC cf ks Jl)) h2Q.le)
    (div_nonneg (by exact_mod_cast (hmQ0 : 0 ≤ mQC cf ks Jl)) h2Q.le) (fun l => rfl) (fun l => rfl)
    (fun s => show gR J cf.LL 1 s ≤ kConc 3 (s 0) Jh ^ 3 * (rate 3 (s 1) J ^ 2 * kConc 3 (s 1) J) *
        kConc 3 (s 2) Jh ^ 3 * Theta 3 s from le_trans (gR_le hJ0 hJJ cf.LL 1 s).2 (le_of_eq (by ring)))
    (fun h => hW0 h (Nat.zero_le h)) (fun h hh => hW1 h hh) hs3 hs3 hX2le hX2le
  -- the cube: s1
  have hrb : ∀ l ≤ cf.ME, (l : ℝ) / Jlr + 1 ≤ ((rbuC cf Jl)[l]! : ℝ) / 2 ^ Q := fun l hl => by
    rw [rbuC_get cf Jl hl]
    have h1 : (SI.ofInt (l : ℤ)).Mem (l : ℝ) := by have := SI.mem_ofInt (l : ℤ); push_cast at this; exact this
    exact hi_ge_of_mem (SI.mem_add (SI.mem_div h1 hJlm (Or.inl hlo)) mem_one')
  have hcube : (∑ t ∈ Finset.range (cf.ME + 1), ∑ h ∈ Finset.range (cf.ME + 1), ∑ b ∈ Finset.range (cf.ME + 1),
        gR J cf.LL 0 ![t, h, b]) + (∑ t ∈ Finset.range (cf.ME + 1), ∑ h ∈ Finset.range (cf.ME + 1),
        ∑ b ∈ Finset.range (cf.ME + 1), gR J cf.LL 1 ![t, h, b]) + (∑ t ∈ Finset.range (cf.ME + 1),
        ∑ h ∈ Finset.range (cf.ME + 1), ∑ b ∈ Finset.range (cf.ME + 1), gR J cf.LL 2 ![t, h, b]) ≤
      ((s01Of 3 cf ks Jl).2 : ℝ) / 2 ^ Q := by
    rw [s1_cast3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun t ht => ?_)
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun h hh => ?_)
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun b hb => ?_)
    rw [Finset.mem_range] at ht hh hb
    exact cube_ptR3 hJ0 hJJ hJl0 hJlJ (fun l hl => hks l (by omega)) hrb (by omega) (by omega) (by omega)
  -- the real bound and the SI enclosure
  have hle : ∑ τ : Fin 3, ‖QL 3 cf.LL (RKhalf 3 J τ (Vop 3 J (one 3)))‖ ^ 2 ≤ ((s01Of 3 cf ks Jl).2 : ℝ) / 2 ^ Q +
      2 * (kConc 3 0 Jh * (XR2 * (lowS (K3T Jh) cf.ME + X2) + lowS (fun l => rrR Jlr l * K3T Jh l) cf.ME * X2)) +
      (mutilC cf ks Jl : ℝ) / 2 ^ Q * X2 * (2 * lowS (K3T Jh) cf.ME + X2) +
      2 * (kConc 3 (cf.ME + 1) Jh * lowS (fun l => rrR Jlr l * K3T Jh l) cf.ME * lowS (K3T Jh) cf.ME) +
      (mQC cf ks Jl : ℝ) / 2 ^ Q * lowS (K3T Jh) cf.ME * lowS (K3T Jh) cf.ME := by
    rw [Fin.sum_univ_three]
    linarith
  have hV := SI.mem_add (SI.mem_add (SI.mem_add (SI.mem_add (SI.mem_pt (s01Of 3 cf ks Jl).2)
    (SI.mem_smulN 2 (SI.mem_mul (hks 0 (by omega)) (SI.mem_add (SI.mem_mul hXR2m (SI.mem_add hX1 hX2m))
      (SI.mem_mul hXR1' hX2m)))))
    (SI.mem_mul (SI.mem_mul (SI.mem_pt (mutilC cf ks Jl)) hX2m) (SI.mem_add (SI.mem_smulN 2 hX1) hX2m)))
    (SI.mem_smulN 2 (SI.mem_mul (SI.mem_mul (hks (cf.ME + 1) (by omega)) hXR1') hX1)))
    (SI.mem_mul (SI.mem_mul (SI.mem_pt (mQC cf ks Jl)) hX1) hX1)
  have e2 : ((2 : ℤ) : ℝ) = 2 := by norm_num
  rw [e2] at hV
  have hV0 := le_trans (Finset.sum_nonneg (fun τ _ => sq_nonneg ‖QL 3 cf.LL (RKhalf 3 J τ (Vop 3 J (one 3)))‖)) hle
  exact le_trans (Real.sqrt_le_sqrt hle) (hi_ge_of_mem (SI.mem_sqrt hV hV0))

end G2Num.L5

#print axioms G2Num.L5S.QbS_holds
#print axioms G2Num.L5S.RQbS_holds
#print axioms G2Num.L5.Qb3_holds
#print axioms G2Num.L5.RQb3_holds
