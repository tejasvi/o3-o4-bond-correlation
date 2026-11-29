/-
G2Num.L5CTb (kernel-only; L5.4 vec mode for core 5c, part b): the enclosures of the CT data at a grid point d, δ = d/2^Q,
E = e^{2δ}, model 4. The inner loop encloses E^(PE+1), Σ_{p ≤ PE} a_p and a_PE, a_p = (p+1)² k_p(J_a) E^p (ctLoop_mem); ctQQ encloses
q = m2(PE)² J_a/(2 PE + 3) E, which bounds a_{p+1}/a_p beyond PE (ctA_ratio); every partial sum of vertical series
Σ_p k_p(J) e^{2δp} d_p at 0 < J ≤ J_a is at most lamT = Σ_{p ≤ PE} a_p + a_PE q/(1 - q) (lam_partial_le), which ctLamT encloses
(ctLamT_mem); G_Q(δ) Λ² is at most con/2^Q at a valid grid point (GQ_lam_le_con); the label weights g_l and the state weights G_j
bound √k_l(J_a) e^{lδ} and √k_s(J_a) e^{δΨ(s)} (ctg_ge, ctG_ge).
-/
import G2Num.L5CTa
import G2Num.L5QbF
import G2Num.L5Trunc
import G2S4a.VecMode1

noncomputable section

namespace G2Num.L5

open G2S4a G2Kernel G2Num.PilotF5c Finset

/-- the terms of the vertical series at J_a: a_p = (p+1)² k_p(J_a) E^p -/
def ctA (E Jh : ℝ) (p : ℕ) : ℝ := ((p : ℝ) + 1) ^ 2 * kConc 4 p Jh * E ^ p

theorem ctA_nonneg {E Jh : ℝ} (hE : 0 ≤ E) (hJh : 0 ≤ Jh) (p : ℕ) : 0 ≤ ctA E Jh p := by
  unfold ctA; have := kConc4_nonneg hJh p; positivity

/-- the model-4 step of the inner loop -/
def ctStep4 (ks : Array SI) (e2 : SI) (r : SI × SI × SI) (p : Nat) : SI × SI × SI :=
  (r.1 * e2, r.2.1 + SI.smulN (((p : Int) + 1) * ((p : Int) + 1)) (ks[p]! * r.1),
    SI.smulN (((p : Int) + 1) * ((p : Int) + 1)) (ks[p]! * r.1))

theorem ctLoop4_eq (cf : Cfg) (ks : Array SI) (e2 : SI) :
    ctLoop 4 cf ks e2 = (List.range' 0 (cf.PE + 1)).foldl (ctStep4 ks e2) (SI.one, SI.zero, SI.zero) := by
  unfold ctLoop ctStep4
  simp only [show ((4 : ℕ) == 3) = false from rfl, Bool.false_eq_true, if_false]

theorem ctFold_mem {ks : Array SI} {e2 : SI} {E Jh : ℝ} {N : ℕ} (he : e2.Mem E)
    (hks : ∀ p < N, (ks[p]!).Mem (kConc 4 p Jh)) : ∀ n, n ≤ N →
    ((List.range' 0 n).foldl (ctStep4 ks e2) (SI.one, SI.zero, SI.zero)).1.Mem (E ^ n) ∧
      ((List.range' 0 n).foldl (ctStep4 ks e2) (SI.one, SI.zero, SI.zero)).2.1.Mem (∑ p ∈ range n, ctA E Jh p) ∧
      (0 < n → ((List.range' 0 n).foldl (ctStep4 ks e2) (SI.one, SI.zero, SI.zero)).2.2.Mem (ctA E Jh (n - 1))) := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨?_, ?_, fun h => absurd h (lt_irrefl 0)⟩
    · rw [pow_zero]; exact mem_one'
    · rw [Finset.sum_range_zero]; exact TM.mem_zero
  | succ n ih =>
    intro hn
    obtain ⟨h1, h2, _⟩ := ih (by omega)
    rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [zero_add, one_mul]
    have hk := hks n (by omega)
    have hterm : (SI.smulN (((n : Int) + 1) * ((n : Int) + 1))
        (ks[n]! * ((List.range' 0 n).foldl (ctStep4 ks e2) (SI.one, SI.zero, SI.zero)).1)).Mem (ctA E Jh n) := by
      have := SI.mem_smulN (((n : Int) + 1) * ((n : Int) + 1)) (SI.mem_mul hk h1)
      have e : ((((n : Int) + 1) * ((n : Int) + 1) : ℤ) : ℝ) * (kConc 4 n Jh * E ^ n) = ctA E Jh n := by
        unfold ctA; push_cast; ring
      rw [e] at this
      exact this
    simp only [ctStep4]
    refine ⟨?_, ?_, fun _ => ?_⟩
    · rw [pow_succ]; exact SI.mem_mul h1 he
    · rw [Finset.sum_range_succ]; exact SI.mem_add h2 hterm
    · rw [Nat.add_sub_cancel]; exact hterm

/-- the inner loop of mkCT at model 4 -/
theorem ctLoop_mem {cf : Cfg} {ks : Array SI} {e2 : SI} {E Jh : ℝ} (he : e2.Mem E)
    (hks : ∀ p ≤ cf.PE, (ks[p]!).Mem (kConc 4 p Jh)) :
    (ctLoop 4 cf ks e2).2.1.Mem (∑ p ∈ range (cf.PE + 1), ctA E Jh p) ∧ (ctLoop 4 cf ks e2).2.2.Mem (ctA E Jh cf.PE) := by
  rw [ctLoop4_eq]
  obtain ⟨_, h2, h3⟩ := ctFold_mem (N := cf.PE + 1) he (fun p hp => hks p (by omega)) (cf.PE + 1) le_rfl
  refine ⟨h2, ?_⟩
  have := h3 (by omega)
  rwa [Nat.add_sub_cancel] at this

/-- the tail ratio of mkCT at model 4 -/
theorem ctQQ_mem {cf : Cfg} {Ja e2 : SI} {Jh E : ℝ} (hJa : Ja.Mem Jh) (he : e2.Mem E) :
    (ctQQ 4 cf Ja e2).Mem (m2R cf.PE * m2R cf.PE * Jh / (2 * (cf.PE : ℝ) + 3) * E) := by
  have e : ctQQ 4 cf Ja e2 = SI.ofInt ((cf.PE : Int) + 2) / SI.ofInt ((cf.PE : Int) + 1) *
      (SI.ofInt ((cf.PE : Int) + 2) / SI.ofInt ((cf.PE : Int) + 1)) * Ja / SI.ofInt (2 * (cf.PE : Int) + 3) * e2 := by
    unfold ctQQ; rw [if_neg (by decide)]
  rw [e]
  have hp1 : (0 : ℤ) < (cf.PE : ℤ) + 1 := by omega
  have hp3 : (0 : ℤ) < 2 * (cf.PE : ℤ) + 3 := by omega
  have hpos1 : 0 < (SI.ofInt ((cf.PE : ℤ) + 1)).lo := by
    show 0 < ((cf.PE : ℤ) + 1) * SQ; exact mul_pos hp1 SQ_pos
  have hpos3 : 0 < (SI.ofInt (2 * (cf.PE : ℤ) + 3)).lo := by
    show 0 < (2 * (cf.PE : ℤ) + 3) * SQ; exact mul_pos hp3 SQ_pos
  have h2 : (SI.ofInt ((cf.PE : ℤ) + 2)).Mem ((cf.PE : ℝ) + 2) := by
    have := SI.mem_ofInt ((cf.PE : ℤ) + 2); push_cast at this; exact this
  have h1 : (SI.ofInt ((cf.PE : ℤ) + 1)).Mem ((cf.PE : ℝ) + 1) := by
    have := SI.mem_ofInt ((cf.PE : ℤ) + 1); push_cast at this; exact this
  have h3 : (SI.ofInt (2 * (cf.PE : ℤ) + 3)).Mem (2 * (cf.PE : ℝ) + 3) := by
    have := SI.mem_ofInt (2 * (cf.PE : ℤ) + 3); push_cast at this; exact this
  have hr1 : (SI.ofInt ((cf.PE : Int) + 2) / SI.ofInt ((cf.PE : Int) + 1)).Mem (m2R cf.PE) := by
    unfold m2R; exact SI.mem_div h2 h1 (Or.inl hpos1)
  exact SI.mem_mul (SI.mem_div (SI.mem_mul (SI.mem_mul hr1 hr1) hJa) h3 (Or.inl hpos3)) he

/-- a_{p+1} ≤ q a_p for p ≥ A -/
theorem ctA_ratio {Jh E : ℝ} (hJh : 0 < Jh) (hE : 0 ≤ E) {A l : ℕ} (hl : A ≤ l) :
    ctA E Jh (l + 1) ≤ (m2R A * m2R A * Jh / (2 * (A : ℝ) + 3) * E) * ctA E Jh l := by
  have hk := kConc_pos (N := 4) (by norm_num) l hJh
  have hk1 := kConc_pos (N := 4) (by norm_num) (l + 1) hJh
  have hR := k_ratio_le (A := A) hJh le_rfl hl
  have hM := mult_ratio_le (A := A) hl
  have hM0 : 0 ≤ ((l : ℝ) + 2) / ((l : ℝ) + 1) := by positivity
  have hR0 : 0 ≤ kConc 4 (l + 1) Jh / kConc 4 l Jh := by positivity
  have hm0 : 0 ≤ m2R A := by unfold m2R; positivity
  have e : ctA E Jh (l + 1) = ((((l : ℝ) + 2) / ((l : ℝ) + 1)) ^ 2 * (kConc 4 (l + 1) Jh / kConc 4 l Jh) * E) * ctA E Jh l := by
    unfold ctA; push_cast; field_simp; ring
  rw [e]
  apply mul_le_mul_of_nonneg_right _ (ctA_nonneg hE hJh.le l)
  unfold krR at hR
  have h1 : (((l : ℝ) + 2) / ((l : ℝ) + 1)) ^ 2 ≤ m2R A ^ 2 := pow_le_pow_left₀ hM0 hM 2
  calc (((l : ℝ) + 2) / ((l : ℝ) + 1)) ^ 2 * (kConc 4 (l + 1) Jh / kConc 4 l Jh) * E
      ≤ m2R A ^ 2 * (Jh / (2 * (A : ℝ) + 3)) * E :=
        mul_le_mul_of_nonneg_right (mul_le_mul h1 hR hR0 (by positivity)) hE
    _ = m2R A * m2R A * Jh / (2 * (A : ℝ) + 3) * E := by ring

/-- every partial sum of the vertical series at J ≤ J_a is at most lamT -/
theorem lam_partial_le {J Jh δ qr : ℝ} {PE : ℕ} (hJ : 0 < J) (hJJ : J ≤ Jh) (hq0 : 0 ≤ qr) (hq1 : qr < 1)
    (hr : ∀ l, PE ≤ l → ctA (Real.exp (2 * δ)) Jh (l + 1) ≤ qr * ctA (Real.exp (2 * δ)) Jh l) (A : ℕ) :
    ∑ p ∈ range (A + 1), cexp (fun a => kConc 4 a J) δ p * dConc 4 p ≤
      ∑ p ∈ range (PE + 1), ctA (Real.exp (2 * δ)) Jh p + ctA (Real.exp (2 * δ)) Jh PE * qr / (1 - qr) := by
  have hJh : 0 < Jh := lt_of_lt_of_le hJ hJJ
  have hE0 : 0 ≤ Real.exp (2 * δ) := (Real.exp_pos _).le
  have ha : ∀ p, 0 ≤ ctA (Real.exp (2 * δ)) Jh p := ctA_nonneg hE0 hJh.le
  have hterm : ∀ p, cexp (fun a => kConc 4 a J) δ p * dConc 4 p ≤ ctA (Real.exp (2 * δ)) Jh p := by
    intro p
    unfold cexp ctA
    rw [dConc_four]
    have hx : Real.exp (2 * δ * (p : ℝ)) = Real.exp (2 * δ) ^ p := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [hx]
    have m := kConc_mono (N := 4) (by norm_num) p hJ.le hJJ
    have hp : 0 ≤ Real.exp (2 * δ) ^ p := pow_nonneg hE0 p
    have hq : (0 : ℝ) ≤ ((p : ℝ) + 1) ^ 2 := by positivity
    calc kConc 4 p J * Real.exp (2 * δ) ^ p * ((p : ℝ) + 1) ^ 2
        ≤ kConc 4 p Jh * Real.exp (2 * δ) ^ p * ((p : ℝ) + 1) ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right m hp) hq
      _ = ((p : ℝ) + 1) ^ 2 * kConc 4 p Jh * Real.exp (2 * δ) ^ p := by ring
  obtain ⟨hs, hb⟩ := geom_tail (A := PE) ha hq0 hq1 hr
  have hsa : Summable (ctA (Real.exp (2 * δ)) Jh) := by
    have : Summable (fun n => ctA (Real.exp (2 * δ)) Jh (n + (PE + 1))) := hs.congr (fun n => by congr 1; omega)
    exact (summable_nat_add_iff (PE + 1)).mp this
  have h1 : ∑ p ∈ range (A + 1), cexp (fun a => kConc 4 a J) δ p * dConc 4 p ≤
      ∑ p ∈ range (A + 1), ctA (Real.exp (2 * δ)) Jh p := Finset.sum_le_sum (fun p _ => hterm p)
  have h2 : ∑ p ∈ range (A + 1), ctA (Real.exp (2 * δ)) Jh p ≤ ∑' p, ctA (Real.exp (2 * δ)) Jh p :=
    hsa.sum_le_tsum (range (A + 1)) (fun p _ => ha p)
  have h3 : ∑' p, ctA (Real.exp (2 * δ)) Jh p =
      ∑ p ∈ range (PE + 1), ctA (Real.exp (2 * δ)) Jh p + ∑' n, ctA (Real.exp (2 * δ)) Jh (PE + 1 + n) := by
    rw [← hsa.sum_add_tsum_nat_add (PE + 1)]
    congr 1
    exact tsum_congr (fun n => by congr 1; omega)
  have h4 : ctA (Real.exp (2 * δ)) Jh PE * (qr / (1 - qr)) = ctA (Real.exp (2 * δ)) Jh PE * qr / (1 - qr) := by
    rw [mul_div_assoc]
  linarith

/-- the core's lamT encloses Σ_{p ≤ PE} a_p + a_PE q/(1 - q) at E = e^{2 d/2^Q} -/
theorem ctLamT_mem {cf : Cfg} {ks : Array SI} {Ja : SI} {d : ℤ} {Jh : ℝ} (hJa : Ja.Mem Jh)
    (hks : ∀ p ≤ cf.PE, (ks[p]!).Mem (kConc 4 p Jh))
    (hflag : (ctQQ 4 cf Ja (expI (SI.smulN 2 (SI.pt d)))).hi < SQ) :
    (ctLamT 4 cf ks Ja d).Mem (∑ p ∈ range (cf.PE + 1), ctA (Real.exp (2 * ((d : ℝ) / 2 ^ Q))) Jh p +
      ctA (Real.exp (2 * ((d : ℝ) / 2 ^ Q))) Jh cf.PE *
        (m2R cf.PE * m2R cf.PE * Jh / (2 * (cf.PE : ℝ) + 3) * Real.exp (2 * ((d : ℝ) / 2 ^ Q))) /
        (1 - m2R cf.PE * m2R cf.PE * Jh / (2 * (cf.PE : ℝ) + 3) * Real.exp (2 * ((d : ℝ) / 2 ^ Q)))) := by
  have he : (expI (SI.smulN 2 (SI.pt d))).Mem (Real.exp (2 * ((d : ℝ) / 2 ^ Q))) := by
    have := mem_expI (SI.mem_smulN 2 (SI.mem_pt d))
    push_cast at this
    exact this
  obtain ⟨hl, hlast⟩ := ctLoop_mem (cf := cf) he hks
  have hq := ctQQ_mem (cf := cf) hJa he
  have hden : (SI.one - ctQQ 4 cf Ja (expI (SI.smulN 2 (SI.pt d)))).Mem
      (1 - m2R cf.PE * m2R cf.PE * Jh / (2 * (cf.PE : ℝ) + 3) * Real.exp (2 * ((d : ℝ) / 2 ^ Q))) :=
    SI.mem_sub mem_one' hq
  have hlo : 0 < (SI.one - ctQQ 4 cf Ja (expI (SI.smulN 2 (SI.pt d)))).lo := by
    show 0 < (SI.ofInt 1).lo - (ctQQ 4 cf Ja (expI (SI.smulN 2 (SI.pt d)))).hi
    show 0 < 1 * SQ - (ctQQ 4 cf Ja (expI (SI.smulN 2 (SI.pt d)))).hi
    omega
  unfold ctLamT
  exact SI.mem_add hl (SI.mem_div (SI.mem_mul hlast hq) hden (Or.inl hlo))

/-- G_Q(δ) Λ² ≤ con/2^Q at a valid grid point d ≥ 0 (κ_Q^tri ≤ kapt, Λ ≤ lamT) -/
theorem GQ_lam_le_con {cf : Cfg} {ks : Array SI} {kapt Ja : SI} {d : ℤ} {J kaptR lamR : ℝ} {L : ℕ} (hLL : cf.LL = L)
    (hv : ctValid 4 cf Ja d = true) (hkap : kapt.Mem kaptR) (hkap0 : 0 ≤ kaptR) (hkle : kapQtri 4 J L ≤ kaptR)
    (hlam : (ctLamT 4 cf ks Ja d).Mem lamR) {Λ : ℝ} (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ lamR) :
    GQ 4 J ((d : ℝ) / 2 ^ Q) L * Λ ^ 2 ≤ ((ctCon 4 cf ks kapt Ja d : ℤ) : ℝ) / 2 ^ Q := by
  have e : ctCon 4 cf ks kapt Ja d = (expI (SI.smulN (-(2 * ((cf.LL : Int) + 1))) (SI.pt d)) * kapt.sqrt *
      (ctLamT 4 cf ks Ja d * ctLamT 4 cf ks Ja d)).hi := by
    unfold ctCon; rw [if_pos hv, if_neg (by decide)]
  rw [e]
  have hx := mem_expI (SI.mem_smulN (-(2 * ((cf.LL : Int) + 1))) (SI.mem_pt d))
  have hm := le_hi_of_mem (SI.mem_mul (SI.mem_mul hx (SI.mem_sqrt hkap hkap0)) (SI.mem_mul hlam hlam))
  have hexp : ((-(2 * ((cf.LL : Int) + 1)) : ℤ) : ℝ) * ((d : ℝ) / 2 ^ Q) = -(2 * ((d : ℝ) / 2 ^ Q) * ((L : ℝ) + 1)) := by
    rw [hLL]; push_cast; ring
  rw [hexp] at hm
  unfold GQ
  have hs : Real.sqrt (kapQtri 4 J L) ≤ Real.sqrt kaptR := Real.sqrt_le_sqrt hkle
  have hΛ2 : Λ ^ 2 ≤ lamR * lamR := by rw [sq]; exact mul_le_mul hΛ hΛ hΛ0 (le_trans hΛ0 hΛ)
  have hE0 := (Real.exp_pos (-(2 * ((d : ℝ) / 2 ^ Q) * ((L : ℝ) + 1)))).le
  calc Real.exp (-(2 * ((d : ℝ) / 2 ^ Q) * ((L : ℝ) + 1))) * Real.sqrt (kapQtri 4 J L) * Λ ^ 2
      ≤ Real.exp (-(2 * ((d : ℝ) / 2 ^ Q) * ((L : ℝ) + 1))) * Real.sqrt kaptR * (lamR * lamR) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hs hE0) hΛ2 (sq_nonneg _) (mul_nonneg hE0 (Real.sqrt_nonneg _))
    _ ≤ _ := hm

/-- the label weights: √k_l(J_a) e^{lδ} ≤ g_l/2^Q -/
theorem ctg_ge {cf : Cfg} {ks : Array SI} {d : ℤ} {Jh : ℝ} (hJh : 0 ≤ Jh) {l : ℕ} (hl : l ≤ cf.LL)
    (hk : (ks[l]!).Mem (kConc 4 l Jh)) :
    Real.sqrt (kConc 4 l Jh) * Real.exp ((l : ℝ) * ((d : ℝ) / 2 ^ Q)) ≤ (((ctg cf ks d)[l]! : ℤ) : ℝ) / 2 ^ Q := by
  have e : (ctg cf ks d)[l]! = (ks[l]!.sqrt * expI (SI.smulN (l : Int) (SI.pt d))).hi := by
    unfold ctg
    rw [getElem!_amap _ _ (by simp; omega), getElem!_pos (Array.range (cf.LL + 1)) l (by simp; omega)]
    simp
  rw [e]
  have hx := mem_expI (SI.mem_smulN (l : Int) (SI.mem_pt d))
  have h := le_hi_of_mem (SI.mem_mul (SI.mem_sqrt hk (kConc4_nonneg hJh l)) hx)
  push_cast at h
  exact h

/-- the state weights: √k_s(J_a) e^{δΨ(s)} ≤ G_j/2^Q for the labels of position j (≤ L) -/
theorem ctG_ge {cf : Cfg} {ks : Array SI} {st : States} {d : ℤ} {Jh : ℝ} (hJh : 0 ≤ Jh)
    (hks : ∀ l ≤ cf.LL, (ks[l]!).Mem (kConc 4 l Jh)) {j : ℕ} (hj : j < st.t.size) (ht : st.t[j]! ≤ cf.LL)
    (hh : st.h[j]! ≤ cf.LL) (hb : st.b[j]! ≤ cf.LL) :
    Real.sqrt (kS 4 Jh ![st.t[j]!, st.h[j]!, st.b[j]!]) * Real.exp (((d : ℝ) / 2 ^ Q) * Psi ![st.t[j]!, st.h[j]!, st.b[j]!]) ≤
      (((ctG cf ks st d)[j]! : ℤ) : ℝ) / 2 ^ Q := by
  have e : (ctG cf ks st d)[j]! = umul (umul (ctg cf ks d)[st.t[j]!]! (ctg cf ks d)[st.h[j]!]!) (ctg cf ks d)[st.b[j]!]! := by
    unfold ctG
    rw [getElem!_amap _ _ (by simp; omega), getElem!_pos (Array.range st.t.size) j (by simp; omega)]
    simp
  rw [e]
  have g1 := ctg_ge (cf := cf) (ks := ks) (d := d) hJh ht (hks _ ht)
  have g2 := ctg_ge (cf := cf) (ks := ks) (d := d) hJh hh (hks _ hh)
  have g3 := ctg_ge (cf := cf) (ks := ks) (d := d) hJh hb (hks _ hb)
  have n1 : 0 ≤ Real.sqrt (kConc 4 st.t[j]! Jh) * Real.exp ((st.t[j]! : ℝ) * ((d : ℝ) / 2 ^ Q)) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
  have n2 : 0 ≤ Real.sqrt (kConc 4 st.h[j]! Jh) * Real.exp ((st.h[j]! : ℝ) * ((d : ℝ) / 2 ^ Q)) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
  have n3 : 0 ≤ Real.sqrt (kConc 4 st.b[j]! Jh) * Real.exp ((st.b[j]! : ℝ) * ((d : ℝ) / 2 ^ Q)) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
  have p12 := umul_le' g1 g2 n1 n2
  have p123 := umul_le' p12 g3 (mul_nonneg n1 n2) n3
  have ek : Real.sqrt (kS 4 Jh ![st.t[j]!, st.h[j]!, st.b[j]!]) * Real.exp (((d : ℝ) / 2 ^ Q) * Psi ![st.t[j]!, st.h[j]!, st.b[j]!]) =
      Real.sqrt (kConc 4 st.t[j]! Jh) * Real.exp ((st.t[j]! : ℝ) * ((d : ℝ) / 2 ^ Q)) *
        (Real.sqrt (kConc 4 st.h[j]! Jh) * Real.exp ((st.h[j]! : ℝ) * ((d : ℝ) / 2 ^ Q))) *
        (Real.sqrt (kConc 4 st.b[j]! Jh) * Real.exp ((st.b[j]! : ℝ) * ((d : ℝ) / 2 ^ Q))) := by
    unfold kS Psi
    rw [Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [Real.sqrt_mul (mul_nonneg (kConc4_nonneg hJh _) (kConc4_nonneg hJh _)),
      Real.sqrt_mul (kConc4_nonneg hJh _)]
    push_cast
    rw [show ((d : ℝ) / 2 ^ Q) * ((st.t[j]! : ℝ) + (st.h[j]! : ℝ) + (st.b[j]! : ℝ)) =
      (st.t[j]! : ℝ) * ((d : ℝ) / 2 ^ Q) + (st.h[j]! : ℝ) * ((d : ℝ) / 2 ^ Q) + (st.b[j]! : ℝ) * ((d : ℝ) / 2 ^ Q) by ring,
      Real.exp_add, Real.exp_add]
    ring
  rw [ek]
  exact p123

end G2Num.L5
