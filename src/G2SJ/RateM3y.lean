/- generated from G2SJ3.RateM c7acbaed -/
/- generated (mode M) from S3S7Rate.lean 2a736807; hand patches follow (small-J S10 port) -/
/-
G2SJ3.RateM (small-J S10 port, the rates of stage 7 for the horizontal classes; my N = 3 G2Num.S3S7Rate in M
world as G2SJ3.BvecM, with the staged bridges rt_encl_S, rmax_ge_S at the end). My S3S7Rate (S10 stage S7, part 1; core 5c, model 3): the diagonal Taylor models rtOf of the rates enclose
t ↦ rate 3 (s τ) (J0 + t) on the cut states s (DTM.Encl), and rmaxOf bounds |rate 3 l (J0 + t)| for l ≤ L on the interval.
Taylor of order 2 with the Lagrange remainder (L5S0h.taylor3): r, r', r''/2 at J0 from B0 (G2Num.L5S3.bessel_J0S3_holds), r'''/6 on the
interval from BI (G2Num.L5S3.bessel_rS3_holds). The cut states: sizes and labels from L53a (admTriples, stmt_stRep_isEnum_holds).
-/
import G2SJ.BvecM3y
import G2Num.SJ3N.L5S0h

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3N.M.S10

open G2Num.CertSJ3N G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 G2Num.CertSJ3N.L5 G2Num.CertS3y

/-! ### the cut states -/

theorem rtOf_get (iv : IvData) (τ : Fin 3) : (rtOf iv)[τ.val]! = mkDTOf iv (labA iv τ) := by
  fin_cases τ <;> rfl

theorem labA_size (iv : IvData) (hm : iv.model = 3) (τ : Fin 3) : (labA iv τ).size = nSt iv := by
  have hn : nSt iv = (G2S4a.L53.admTriples iv.L).length := by unfold nSt nAdm; exact G2S4a.L53.nS_eq iv.L 0
  fin_cases τ
  · exact stOf_size3 iv hm G2S4a.L53V.stmt_states3V_eq_holds
  · show (stOf iv).h.size = nSt iv
    rw [show (stOf iv).h = _ from stOf_h3 iv hm G2S4a.L53V.stmt_states3V_eq_holds, hn, ← Array.length_toList, G2S4a.L53.hs_toList, List.length_map]
  · show (stOf iv).b.size = nSt iv
    rw [show (stOf iv).b = _ from stOf_b3 iv hm G2S4a.L53V.stmt_states3V_eq_holds, hn, ← Array.length_toList, G2S4a.L53.bs_toList, List.length_map]

/-! ### Taylor's theorem for the rates -/

/-- the rate at J0 + t by Taylor of order 2, with the third derivative at a point J0 + τ, |τ| ≤ |t| -/
theorem rate_taylor (iv : IvData) (hC : HypC3 iv) (l : ℕ) {t : ℝ} (ht : InI iv t) :
    ∃ τ, |τ| ≤ |t| ∧ rate 3 l (J0S3 iv + t) = rate 3 l (J0S3 iv) + deriv (rate 3 l) (J0S3 iv) * t +
      deriv (deriv (rate 3 l)) (J0S3 iv) / 2 * t ^ 2 + deriv (deriv (deriv (rate 3 l))) (J0S3 iv + τ) / 6 * t ^ 3 := by
  have htF := inI_abs3 iv hC ht
  set U : Set ℝ := {s | 0 < J0S3 iv + s} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const (continuous_const.add continuous_id)
  have hf : ContDiffOn ℝ 3 (fun s => rate 3 l (J0S3 iv + s)) U :=
    (rate_contDiffOn l).comp (contDiffOn_const.add contDiffOn_id) (fun s hs => hs)
  have hsub : Set.uIcc 0 t ⊆ U := fun s hs => pos_of_abs3 iv hC (le_trans (abs_le_of_uIcc hs) htF)
  obtain ⟨τ, hτ, e⟩ := taylor3 hUo hf hsub
  refine ⟨τ, abs_le_of_uIcc hτ, ?_⟩
  rw [iteratedDeriv_comp_const_add 1 (rate 3 l) (J0S3 iv), iteratedDeriv_comp_const_add 2 (rate 3 l) (J0S3 iv),
    iteratedDeriv_comp_const_add 3 (rate 3 l) (J0S3 iv)] at e
  simp only [add_zero, iteratedDeriv_succ] at e
  exact e

/-! ### the rate diagonals rtOf -/

theorem mem_divN6 {a : SI} {x : ℝ} (ha : a.Mem x) : (a.divN 6).Mem (x / 6) := by
  have h := SI.mem_divN 6 (by norm_num) ha
  push_cast at h
  exact h

/-- the diagonal Taylor model of the rates on a label array with labels ≤ L encloses the rates at J0 + t -/
theorem mkDT_encl (iv : IvData) (hC : HypC3 iv) (lab : Array ℕ) (hsz : lab.size = nSt iv)
    (hlab : ∀ j < nSt iv, lab[j]! ≤ iv.L) :
    DTM.Encl (G2Num.L5S3.hQs3 iv) (mkDTOf iv lab) (nSt iv) (fun t j => rate 3 lab[j]! (J0S3 iv + t)) := by
  have H4 := Hyp3_of_hypC3 iv hC
  have hcfL : (cfOf iv).L = iv.L := by rw [show cfOf iv = _ from cfOf_m3 iv hC.1]
  have hLV : ∀ j < nSt iv, lab[j]! ≤ (cfOf iv).LV := fun j hj => by unfold Cfg.LV; have := hlab j hj; omega
  have hAE : ∀ j < nSt iv, lab[j]! ≤ (cfOf iv).AE := fun j hj => by unfold Cfg.AE; have := hlab j hj; omega
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hP0 : (0 : ℝ) < 2 ^ P := by positivity
  set n := nSt iv with hn
  set B0 := B0Of iv with hB0
  set BI := BIOf iv with hBI
  -- the coefficient vectors
  have hmap : ∀ (F : ℕ → SI) (j : ℕ), j < n → (lab.map F)[j]! = F lab[j]! := fun F j hj =>
    getElem!_amap F lab (by rw [hsz]; exact hj)
  have msz : ∀ F : ℕ → SI, (lab.map F).size = n := fun F => by rw [Array.size_map, hsz]
  have h0 : (ivecOfSI (lab.map (fun l => B0.r[l]!))).Mem n (fun j => rate 3 lab[j]! (J0S3 iv)) := by
    have := mem_ivecOfSI (xs := lab.map (fun l => B0.r[l]!)) (x := fun j => rate 3 lab[j]! (J0S3 iv)) (fun j hj => by
      rw [msz] at hj; rw [hmap _ j hj]; exact (G2Num.L5S3.bessel_J0S3_holds iv (cfOf iv) H4 _ (hLV j hj)).2.2.1)
    rwa [msz] at this
  have h1 : (ivecOfSI (lab.map (fun l => B0.r1[l]!))).Mem n (fun j => deriv (rate 3 lab[j]!) (J0S3 iv)) := by
    have := mem_ivecOfSI (xs := lab.map (fun l => B0.r1[l]!)) (x := fun j => deriv (rate 3 lab[j]!) (J0S3 iv))
      (fun j hj => by
        rw [msz] at hj; rw [hmap _ j hj]; exact (G2Num.L5S3.bessel_J0S3_holds iv (cfOf iv) H4 _ (hLV j hj)).2.2.2.1)
    rwa [msz] at this
  have h2 : (ivecOfSI (lab.map (fun l => B0.r2[l]!.divN 2))).Mem n
      (fun j => deriv (deriv (rate 3 lab[j]!)) (J0S3 iv) / 2) := by
    have := mem_ivecOfSI (xs := lab.map (fun l => B0.r2[l]!.divN 2))
      (x := fun j => deriv (deriv (rate 3 lab[j]!)) (J0S3 iv) / 2) (fun j hj => by
        rw [msz] at hj; rw [hmap _ j hj]; exact mem_divN2 (G2Num.L5S3.bessel_J0S3_holds iv (cfOf iv) H4 _ (hLV j hj)).2.2.2.2)
    rwa [msz] at this
  refine ⟨fun j => rate 3 lab[j]! (J0S3 iv), fun j => deriv (rate 3 lab[j]!) (J0S3 iv),
    fun j => deriv (deriv (rate 3 lab[j]!)) (J0S3 iv) / 2, h0, h1, h2, fun t ht => ⟨?_, ?_⟩⟩
  · -- the polynomial part
    obtain ⟨s0l, s0h, m0⟩ := h0
    have ha1 := IVec.absMax_size (ivecOfSI (lab.map (fun l => B0.r1[l]!)))
    have hs1 : (ivecOfSI (lab.map (fun l => B0.r1[l]!))).lo.size = n := h1.1
    have hs2 : (ivecOfSI (lab.map (fun l => B0.r2[l]!.divN 2))).lo.size = n := h2.1
    have hT2 := (TM.mem_T2 ht).2
    simp only [mkCtx] at hT2
    have hh0 : (0 : ℝ) ≤ (G2Num.L5S3.hQs3 iv : ℝ) := by exact_mod_cast hF_nonneg iv
    refine ⟨?_, ?_, fun j hj => ?_⟩
    · show (zipI _ _ _).size = n; rw [zipI_size]; exact s0l
    · show (zipI _ _ _).size = n; rw [zipI_size]; exact s0h
    · have hjl : j < (ivecOfSI (lab.map (fun l => B0.r[l]!))).lo.size := by rw [s0l]; exact hj
      have hjh : j < (ivecOfSI (lab.map (fun l => B0.r[l]!))).hi.size := by rw [s0h]; exact hj
      have hr : j < (IVec.absMax (ivecOfSI (lab.map (fun l => B0.r1[l]!)))).size := by rw [ha1, hs1]; exact hj
      show ((zipI (· - ·) _ (zipI (fun x y => cdQ (x * G2Num.L5S3.hQs3 iv + y * (mkCtx (G2Num.L5S3.hQs3 iv)).H2)) _ _))[j]! : ℝ) ≤ _ ∧
        _ ≤ ((zipI (· + ·) _ (zipI (fun x y => cdQ (x * G2Num.L5S3.hQs3 iv + y * (mkCtx (G2Num.L5S3.hQs3 iv)).H2)) _ _))[j]! : ℝ)
      rw [zipI_get _ _ _ hjl, zipI_get _ _ _ hjh, zipI_get _ _ _ hr]
      have a1 := IVec.mem_absMax h1 hj
      have a2 := IVec.mem_absMax h2 hj
      obtain ⟨l0, r0⟩ := m0 j hj
      set A1 : ℤ := (IVec.absMax (ivecOfSI (lab.map (fun l => B0.r1[l]!))))[j]!
      set A2 : ℤ := (IVec.absMax (ivecOfSI (lab.map (fun l => B0.r2[l]!.divN 2))))[j]!
      set H2 : ℤ := (mkCtx (G2Num.L5S3.hQs3 iv)).H2
      have hc := le_cdQ (A1 * G2Num.L5S3.hQs3 iv + A2 * H2)
      push_cast at hc
      have hA1 : (0 : ℝ) ≤ A1 := le_trans (by positivity) a1
      have hA2 : (0 : ℝ) ≤ A2 := le_trans (by positivity) a2
      have htq : |t| ≤ (G2Num.L5S3.hQs3 iv : ℝ) / 2 ^ Q := by rw [le_div_iff₀ hQ0]; exact ht
      have ht2 : t ^ 2 ≤ (H2 : ℝ) / 2 ^ Q := by rw [le_div_iff₀ hQ0]; exact hT2
      have key : |(deriv (rate 3 lab[j]!) (J0S3 iv) * t + deriv (deriv (rate 3 lab[j]!)) (J0S3 iv) / 2 * t ^ 2) * 2 ^ P| ≤
          ((A1 * G2Num.L5S3.hQs3 iv + A2 * H2 : ℤ) : ℝ) / 2 ^ Q := by
        push_cast
        have e1 : |deriv (rate 3 lab[j]!) (J0S3 iv) * t * 2 ^ P| = |deriv (rate 3 lab[j]!) (J0S3 iv)| * 2 ^ P * |t| := by
          rw [abs_mul, abs_mul, abs_of_pos hP0]; ring
        have e2 : |deriv (deriv (rate 3 lab[j]!)) (J0S3 iv) / 2 * t ^ 2 * 2 ^ P| =
            |deriv (deriv (rate 3 lab[j]!)) (J0S3 iv) / 2| * 2 ^ P * t ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_pos hP0, abs_of_nonneg (sq_nonneg t)]; ring
        calc _ ≤ |deriv (rate 3 lab[j]!) (J0S3 iv) * t * 2 ^ P| +
              |deriv (deriv (rate 3 lab[j]!)) (J0S3 iv) / 2 * t ^ 2 * 2 ^ P| := by
              rw [add_mul]; exact abs_add_le _ _
          _ ≤ (A1 : ℝ) * ((G2Num.L5S3.hQs3 iv : ℝ) / 2 ^ Q) + (A2 : ℝ) * ((H2 : ℝ) / 2 ^ Q) := by
              rw [e1, e2]
              exact add_le_add (mul_le_mul a1 htq (abs_nonneg t) hA1)
                (mul_le_mul a2 ht2 (sq_nonneg t) hA2)
          _ = ((A1 : ℝ) * (G2Num.L5S3.hQs3 iv : ℝ) + (A2 : ℝ) * (H2 : ℝ)) / 2 ^ Q := by ring
      rw [abs_le] at key
      push_cast at key hc ⊢
      beta_reduce at l0 r0
      constructor <;> linarith [key.1, key.2, hc]
  · -- the remainder
    have hT : ∀ j, ∃ τ : ℝ, j < n → |τ| ≤ |t| ∧ rate 3 lab[j]! (J0S3 iv + t) = rate 3 lab[j]! (J0S3 iv) +
        deriv (rate 3 lab[j]!) (J0S3 iv) * t + deriv (deriv (rate 3 lab[j]!)) (J0S3 iv) / 2 * t ^ 2 +
        deriv (deriv (deriv (rate 3 lab[j]!))) (J0S3 iv + τ) / 6 * t ^ 3 := fun j => by
      obtain ⟨τ, h1, h2⟩ := rate_taylor iv hC lab[j]! ht
      exact ⟨τ, fun _ => ⟨h1, h2⟩⟩
    choose τf hτf using hT
    refine ⟨fun j => deriv (deriv (deriv (rate 3 lab[j]!))) (J0S3 iv + τf j) / 6, ?_, fun j hj => (hτf j hj).2⟩
    have htF := inI_abs3 iv hC ht
    have := mem_ivecOfSI (xs := lab.map (fun l => BI.r3[l]!.divN 6))
      (x := fun j => deriv (deriv (deriv (rate 3 lab[j]!))) (J0S3 iv + τf j) / 6) (fun j hj => by
        rw [msz] at hj; rw [hmap _ j hj]
        exact mem_divN6 (G2Num.L5S3.bessel_rS3_holds iv (cfOf iv) H4 _ (hAE j hj) _
          (ivl_of_abs iv (le_trans (hτf j hj).1 htF))).2.2.2)
    rwa [msz] at this

/-- the rate diagonals rtOf enclose the rates of the labels of row τ -/
theorem rt_encl (iv : IvData) (hC : HypC3 iv) (τ : Fin 3) :
    DTM.Encl (G2Num.L5S3.hQs3 iv) ((rtOf iv)[τ.val]!) (nSt iv) (fun t j => rate 3 (labA iv τ)[j]! (J0S3 iv + t)) := by
  rw [rtOf_get]
  exact mkDT_encl iv hC (labA iv τ) (labA_size iv hC.1 τ)
    (fun j hj => by rw [labA_get iv hC.1 τ hj]; exact stE_le iv hj τ)

/-! ### sup |r| on the interval -/

theorem le_foldl_max (g : ℕ → ℤ) (l : List ℕ) (a : ℤ) : a ≤ l.foldl (fun a x => max a (g x)) a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons x xs ih => exact le_trans (le_max_left a (g x)) (ih (max a (g x)))

theorem mem_le_foldl_max (g : ℕ → ℤ) (l : List ℕ) (a : ℤ) {x : ℕ} (hx : x ∈ l) :
    g x ≤ l.foldl (fun a x => max a (g x)) a := by
  induction l generalizing a with
  | nil => exact absurd hx (List.not_mem_nil)
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · exact le_trans (le_max_right a (g x)) (le_foldl_max g ys _)
    · exact ih _ h

/-- rmaxOf bounds |rate 3 l (J0 + t)| for every label l ≤ L on the interval -/
theorem rmax_ge (iv : IvData) (hC : HypC3 iv) {l : ℕ} (hl : l ≤ iv.L) {t : ℝ} (ht : InI iv t) :
    |rate 3 l (J0S3 iv + t)| * 2 ^ Q ≤ (rmaxOf iv : ℝ) := by
  have H4 := Hyp3_of_hypC3 iv hC
  have hcfL : (cfOf iv).L = iv.L := by rw [show cfOf iv = _ from cfOf_m3 iv hC.1]
  have hLV : l ≤ (cfOf iv).LV := by unfold Cfg.LV; omega
  have hAE : l ≤ (cfOf iv).AE := by unfold Cfg.AE; omega
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have htF := inI_abs3 iv hC ht
  obtain ⟨τ, hτ, e⟩ := rate_taylor iv hC l ht
  have hb0 := G2Num.L5S3.bessel_J0S3_holds iv (cfOf iv) H4 l hLV
  have hb3 := (G2Num.L5S3.bessel_rS3_holds iv (cfOf iv) H4 l hAE _ (ivl_of_abs iv (le_trans hτ htF))).2.2.2
  set H : SI := SI.pt (G2Num.L5S3.hQs3 iv)
  set E : SI := SI.magI (B0Of iv).r[l]! + H * (SI.magI (B0Of iv).r1[l]! + H * (SI.magI (B0Of iv).r2[l]! +
    H * SI.magI (BIOf iv).r3[l]!))
  have hfold : E.hi ≤ rmaxOf iv := by
    unfold rmaxOf
    dsimp only
    rw [← Array.foldl_toList]
    refine mem_le_foldl_max (fun l => (SI.magI (B0Of iv).r[l]! + SI.pt (G2Num.L5S3.hQs3 iv) *
      (SI.magI (B0Of iv).r1[l]! + SI.pt (G2Num.L5S3.hQs3 iv) * (SI.magI (B0Of iv).r2[l]! +
      SI.pt (G2Num.L5S3.hQs3 iv) * SI.magI (BIOf iv).r3[l]!))).hi) _ 0 ?_
    rw [Array.toList_range, List.mem_range]
    unfold Cfg.LL; omega
  set m0 : ℝ := (SI.mag (B0Of iv).r[l]! : ℝ) / 2 ^ Q
  set m1 : ℝ := (SI.mag (B0Of iv).r1[l]! : ℝ) / 2 ^ Q
  set m2 : ℝ := (SI.mag (B0Of iv).r2[l]! : ℝ) / 2 ^ Q
  set m3 : ℝ := (SI.mag (BIOf iv).r3[l]! : ℝ) / 2 ^ Q
  set hh : ℝ := (G2Num.L5S3.hQs3 iv : ℝ) / 2 ^ Q
  have hE : E.Mem (m0 + hh * (m1 + hh * (m2 + hh * m3))) :=
    SI.mem_add (SI.mem_pt _) (SI.mem_mul (SI.mem_pt _) (SI.mem_add (SI.mem_pt _) (SI.mem_mul (SI.mem_pt _)
      (SI.mem_add (SI.mem_pt _) (SI.mem_mul (SI.mem_pt _) (SI.mem_pt _))))))
  have a0 : |rate 3 l (J0S3 iv)| ≤ m0 := abs_le_mag_div hb0.2.2.1
  have a1 : |deriv (rate 3 l) (J0S3 iv)| ≤ m1 := abs_le_mag_div hb0.2.2.2.1
  have a2 : |deriv (deriv (rate 3 l)) (J0S3 iv)| ≤ m2 := abs_le_mag_div hb0.2.2.2.2
  have a3 : |deriv (deriv (deriv (rate 3 l))) (J0S3 iv + τ)| ≤ m3 := abs_le_mag_div hb3
  have htq : |t| ≤ hh := by
    show |t| ≤ (G2Num.L5S3.hQs3 iv : ℝ) / 2 ^ Q
    rw [le_div_iff₀ hQ0]; exact ht
  have hh0 : 0 ≤ hh := le_trans (abs_nonneg t) htq
  have hm1 : 0 ≤ m1 := le_trans (abs_nonneg _) a1
  have hm2 : 0 ≤ m2 := le_trans (abs_nonneg _) a2
  have hm3 : 0 ≤ m3 := le_trans (abs_nonneg _) a3
  have key : |rate 3 l (J0S3 iv + t)| ≤ m0 + hh * (m1 + hh * (m2 + hh * m3)) := by
    rw [e]
    have t1 : |deriv (rate 3 l) (J0S3 iv) * t| ≤ m1 * hh := by
      rw [abs_mul]; exact mul_le_mul a1 htq (abs_nonneg t) hm1
    have t2 : |deriv (deriv (rate 3 l)) (J0S3 iv) / 2 * t ^ 2| ≤ m2 * (hh * hh) := by
      rw [abs_mul, abs_div, abs_two, abs_pow]
      have : |t| ^ 2 ≤ hh * hh := by rw [sq]; exact mul_le_mul htq htq (abs_nonneg t) hh0
      have h2' : |deriv (deriv (rate 3 l)) (J0S3 iv)| / 2 ≤ m2 := by linarith [abs_nonneg (deriv (deriv (rate 3 l)) (J0S3 iv))]
      exact mul_le_mul h2' this (by positivity) hm2
    have t3 : |deriv (deriv (deriv (rate 3 l))) (J0S3 iv + τ) / 6 * t ^ 3| ≤ m3 * (hh * hh * hh) := by
      rw [abs_mul, abs_div, abs_pow]
      have h6 : |(6 : ℝ)| = 6 := abs_of_pos (by norm_num)
      rw [h6]
      have : |t| ^ 3 ≤ hh * hh * hh := by
        have := pow_le_pow_left₀ (abs_nonneg t) htq 3
        nlinarith [this]
      have h3' : |deriv (deriv (deriv (rate 3 l))) (J0S3 iv + τ)| / 6 ≤ m3 := by
        linarith [abs_nonneg (deriv (deriv (deriv (rate 3 l))) (J0S3 iv + τ))]
      exact mul_le_mul h3' this (by positivity) hm3
    calc _ ≤ |rate 3 l (J0S3 iv)| + |deriv (rate 3 l) (J0S3 iv) * t| + |deriv (deriv (rate 3 l)) (J0S3 iv) / 2 * t ^ 2| +
          |deriv (deriv (deriv (rate 3 l))) (J0S3 iv + τ) / 6 * t ^ 3| := by
          have s1 := abs_add_le (rate 3 l (J0S3 iv) + deriv (rate 3 l) (J0S3 iv) * t +
            deriv (deriv (rate 3 l)) (J0S3 iv) / 2 * t ^ 2) (deriv (deriv (deriv (rate 3 l))) (J0S3 iv + τ) / 6 * t ^ 3)
          have s2 := abs_add_three (rate 3 l (J0S3 iv)) (deriv (rate 3 l) (J0S3 iv) * t)
            (deriv (deriv (rate 3 l)) (J0S3 iv) / 2 * t ^ 2)
          linarith
      _ ≤ m0 + m1 * hh + m2 * (hh * hh) + m3 * (hh * hh * hh) := by linarith
      _ = m0 + hh * (m1 + hh * (m2 + hh * m3)) := by ring
  have hEhi := hE.2
  calc |rate 3 l (J0S3 iv + t)| * 2 ^ Q ≤ (m0 + hh * (m1 + hh * (m2 + hh * m3))) * 2 ^ Q :=
        mul_le_mul_of_nonneg_right key hQ0.le
    _ ≤ (E.hi : ℝ) := hEhi
    _ ≤ (rmaxOf iv : ℝ) := by exact_mod_cast hfold

/-! ### the bridges to the staged world of G2SJ.Spec4h -/

/-- **the staged rate diagonals**: the stage-7 rt of the staged record encloses the rates of row τ (s7Of = boundS gives the
mirror's rtOf by rfl; hq = hQs by rfl) -/
theorem rt_encl_S (iv : IvData) (hH : G2Num.CertSJ3Y.HypSJ iv) (τ : Fin 3) :
    DTM.Encl (G2Num.CertSJ3Y.s0Of iv).hq ((G2Num.CertSJ3Y.s7Of iv).rt[τ.val]!) (G2Num.CertSJ3Y.nSt iv)
      (fun t j => rate 3 (labA iv τ)[j]! (J0S3 iv + t)) := by
  rw [G2Num.CertSJ3Y.BS0.nSt_eqM]
  exact rt_encl iv (G2Num.CertSJ3Y.BS0.hypC_of3 iv hH) τ

/-- **the staged rmax** bounds |rate l| for every label l ≤ L on the interval -/
theorem rmax_ge_S (iv : IvData) (hH : G2Num.CertSJ3Y.HypSJ iv) {l : ℕ} (hl : l ≤ iv.L) {t : ℝ}
    (ht : G2Num.CertSJ3Y.InI iv t) : |rate 3 l (J0S3 iv + t)| * 2 ^ Q ≤ ((G2Num.CertSJ3Y.s7Of iv).rmax : ℝ) :=
  rmax_ge iv (G2Num.CertSJ3Y.BS0.hypC_of3 iv hH) hl ht

end G2Num.CertSJ3N.M.S10
