/-
G2Num.L5CTb3 (kernel-only; S4_3,): the enclosures of the CT data
at a grid point d, δ = d/2^Q, E = e^{2δ}, model 3 (L5CTb at N = 3). The inner loop encloses E^(PE+1), Σ_{p ≤ PE} a_p and a_PE,
a_p = (2p + 1) k_p(J_a) E^p (ctLoop_mem3); ctQQ 3 encloses q = (2PE + 3)/(2PE + 1) · J_a/(2PE + 2) · E, which bounds a_{p+1}/a_p
beyond PE by ratio3_le (ctA3_ratio); every partial sum of vertical series Σ_p k_p(J) e^{2δp} d_p (d_p = 2p + 1)
at 0 < J ≤ J_a is at most lamT (lam_partial_le3), which ctLamT 3 encloses (ctLamT_mem3); at a valid grid point d ≠ 0,
G_Q(δ) Λ²/(1 - e^{-2δ}) ≤ con/2^Q (GQ_lam_le_con3), and at d = 0, √κ_Q^tri e^{2J} ≤ con/2^Q (con0_ge); the label and state
weights (ctg_ge3, ctG_ge3).
-/
import G2Num.L5CTb
import G2NumX.N3Trunc
import G2S4a.Theta3

set_option autoImplicit false

noncomputable section

namespace G2Num.L5

open G2S4a G2Kernel G2Num.PilotF5c Finset

theorem kConc3_nonneg {J : ℝ} (hJ : 0 ≤ J) (l : ℕ) : 0 ≤ kConc 3 l J := kConc_nonneg' (N := 3) (by norm_num) l hJ

/-- the terms of the vertical series at J_a, model 3: a_p = (2p + 1) k_p(J_a) E^p -/
def ctA3 (E Jh : ℝ) (p : ℕ) : ℝ := (2 * (p : ℝ) + 1) * kConc 3 p Jh * E ^ p

theorem ctA3_nonneg {E Jh : ℝ} (hE : 0 ≤ E) (hJh : 0 ≤ Jh) (p : ℕ) : 0 ≤ ctA3 E Jh p := by
  unfold ctA3; have := kConc3_nonneg hJh p; positivity

/-- the model-3 step of the inner loop -/
def ctStep3 (ks : Array SI) (e2 : SI) (r : SI × SI × SI) (p : Nat) : SI × SI × SI :=
  (r.1 * e2, r.2.1 + SI.smulN (2 * (p : Int) + 1) (ks[p]! * r.1), SI.smulN (2 * (p : Int) + 1) (ks[p]! * r.1))

theorem ctLoop3_eq (cf : Cfg) (ks : Array SI) (e2 : SI) :
    ctLoop 3 cf ks e2 = (List.range' 0 (cf.PE + 1)).foldl (ctStep3 ks e2) (SI.one, SI.zero, SI.zero) := by
  have h33 : ((3 : ℕ) == 3) = true := rfl
  unfold ctLoop ctStep3
  simp only [h33, ↓reduceIte]

theorem ctFold_mem3 {ks : Array SI} {e2 : SI} {E Jh : ℝ} {N : ℕ} (he : e2.Mem E)
    (hks : ∀ p < N, (ks[p]!).Mem (kConc 3 p Jh)) : ∀ n, n ≤ N →
    ((List.range' 0 n).foldl (ctStep3 ks e2) (SI.one, SI.zero, SI.zero)).1.Mem (E ^ n) ∧
      ((List.range' 0 n).foldl (ctStep3 ks e2) (SI.one, SI.zero, SI.zero)).2.1.Mem (∑ p ∈ range n, ctA3 E Jh p) ∧
      (0 < n → ((List.range' 0 n).foldl (ctStep3 ks e2) (SI.one, SI.zero, SI.zero)).2.2.Mem (ctA3 E Jh (n - 1))) := by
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
    have hterm : (SI.smulN (2 * (n : Int) + 1)
        (ks[n]! * ((List.range' 0 n).foldl (ctStep3 ks e2) (SI.one, SI.zero, SI.zero)).1)).Mem (ctA3 E Jh n) := by
      have := SI.mem_smulN (2 * (n : Int) + 1) (SI.mem_mul hk h1)
      have e : ((2 * (n : Int) + 1 : ℤ) : ℝ) * (kConc 3 n Jh * E ^ n) = ctA3 E Jh n := by
        unfold ctA3; push_cast; ring
      rw [e] at this
      exact this
    simp only [ctStep3]
    refine ⟨?_, ?_, fun _ => ?_⟩
    · rw [pow_succ]; exact SI.mem_mul h1 he
    · rw [Finset.sum_range_succ]; exact SI.mem_add h2 hterm
    · rw [Nat.add_sub_cancel]; exact hterm

/-- the inner loop of mkCT at model 3 -/
theorem ctLoop_mem3 {cf : Cfg} {ks : Array SI} {e2 : SI} {E Jh : ℝ} (he : e2.Mem E)
    (hks : ∀ p ≤ cf.PE, (ks[p]!).Mem (kConc 3 p Jh)) :
    (ctLoop 3 cf ks e2).2.1.Mem (∑ p ∈ range (cf.PE + 1), ctA3 E Jh p) ∧ (ctLoop 3 cf ks e2).2.2.Mem (ctA3 E Jh cf.PE) := by
  rw [ctLoop3_eq]
  obtain ⟨_, h2, h3⟩ := ctFold_mem3 (N := cf.PE + 1) he (fun p hp => hks p (by omega)) (cf.PE + 1) le_rfl
  refine ⟨h2, ?_⟩
  have := h3 (by omega)
  rwa [Nat.add_sub_cancel] at this

/-- the tail ratio of mkCT at model 3 -/
theorem ctQQ_mem3 {cf : Cfg} {Ja e2 : SI} {Jh E : ℝ} (hJa : Ja.Mem Jh) (he : e2.Mem E) :
    (ctQQ 3 cf Ja e2).Mem ((2 * (cf.PE : ℝ) + 3) / (2 * (cf.PE : ℝ) + 1) * Jh / (2 * (cf.PE : ℝ) + 2) * E) := by
  have e : ctQQ 3 cf Ja e2 = SI.ofInt (2 * (cf.PE : Int) + 3) / SI.ofInt (2 * (cf.PE : Int) + 1) * Ja /
      SI.ofInt (2 * (cf.PE : Int) + 2) * e2 := by
    unfold ctQQ; rw [ite_eq_left (by decide)]
  rw [e]
  have hp1 : (0 : ℤ) < 2 * (cf.PE : ℤ) + 1 := by omega
  have hp2 : (0 : ℤ) < 2 * (cf.PE : ℤ) + 2 := by omega
  have hpos1 : 0 < (SI.ofInt (2 * (cf.PE : ℤ) + 1)).lo := by
    show 0 < (2 * (cf.PE : ℤ) + 1) * SQ; exact mul_pos hp1 SQ_pos
  have hpos2 : 0 < (SI.ofInt (2 * (cf.PE : ℤ) + 2)).lo := by
    show 0 < (2 * (cf.PE : ℤ) + 2) * SQ; exact mul_pos hp2 SQ_pos
  have h3 : (SI.ofInt (2 * (cf.PE : ℤ) + 3)).Mem (2 * (cf.PE : ℝ) + 3) := by
    have := SI.mem_ofInt (2 * (cf.PE : ℤ) + 3); push_cast at this; exact this
  have h1 : (SI.ofInt (2 * (cf.PE : ℤ) + 1)).Mem (2 * (cf.PE : ℝ) + 1) := by
    have := SI.mem_ofInt (2 * (cf.PE : ℤ) + 1); push_cast at this; exact this
  have h2 : (SI.ofInt (2 * (cf.PE : ℤ) + 2)).Mem (2 * (cf.PE : ℝ) + 2) := by
    have := SI.mem_ofInt (2 * (cf.PE : ℤ) + 2); push_cast at this; exact this
  exact SI.mem_mul (SI.mem_div (SI.mem_mul (SI.mem_div h3 h1 (Or.inl hpos1)) hJa) h2 (Or.inl hpos2)) he

/-- a_{p+1} ≤ q a_p for p ≥ A (model 3) -/
theorem ctA3_ratio {Jh E : ℝ} (hJh : 0 < Jh) (hE : 0 ≤ E) {A l : ℕ} (hl : A ≤ l) :
    ctA3 E Jh (l + 1) ≤ ((2 * (A : ℝ) + 3) / (2 * (A : ℝ) + 1) * Jh / (2 * (A : ℝ) + 2) * E) * ctA3 E Jh l := by
  have hk := kConc_pos (N := 3) (by norm_num) l hJh
  have hk1 := kConc_pos (N := 3) (by norm_num) (l + 1) hJh
  have hR := ratio3_le l hJh
  have hA : (A : ℝ) ≤ l := by exact_mod_cast hl
  have hR0 : 0 ≤ kConc 3 (l + 1) Jh / kConc 3 l Jh := by positivity
  have e : ctA3 E Jh (l + 1) =
      ((2 * (l : ℝ) + 3) / (2 * (l : ℝ) + 1) * (kConc 3 (l + 1) Jh / kConc 3 l Jh) * E) * ctA3 E Jh l := by
    unfold ctA3; push_cast; field_simp; ring
  rw [e]
  apply mul_le_mul_of_nonneg_right _ (ctA3_nonneg hE hJh.le l)
  have hm : (2 * (l : ℝ) + 3) / (2 * (l : ℝ) + 1) ≤ (2 * (A : ℝ) + 3) / (2 * (A : ℝ) + 1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hq : Jh / (2 * (l : ℝ) + 2) ≤ Jh / (2 * (A : ℝ) + 2) :=
    div_le_div_of_nonneg_left hJh.le (by positivity) (by linarith)
  calc (2 * (l : ℝ) + 3) / (2 * (l : ℝ) + 1) * (kConc 3 (l + 1) Jh / kConc 3 l Jh) * E
      ≤ (2 * (A : ℝ) + 3) / (2 * (A : ℝ) + 1) * (Jh / (2 * (A : ℝ) + 2)) * E :=
        mul_le_mul_of_nonneg_right (mul_le_mul hm (le_trans hR hq) hR0 (by positivity)) hE
    _ = (2 * (A : ℝ) + 3) / (2 * (A : ℝ) + 1) * Jh / (2 * (A : ℝ) + 2) * E := by ring

/-- every partial sum of the vertical series at J ≤ J_a is at most lamT (model 3) -/
theorem lam_partial_le3 {J Jh δ qr : ℝ} {PE : ℕ} (hJ : 0 < J) (hJJ : J ≤ Jh) (hq0 : 0 ≤ qr) (hq1 : qr < 1)
    (hr : ∀ l, PE ≤ l → ctA3 (Real.exp (2 * δ)) Jh (l + 1) ≤ qr * ctA3 (Real.exp (2 * δ)) Jh l) (A : ℕ) :
    ∑ p ∈ range (A + 1), cexp (fun a => kConc 3 a J) δ p * dConc 3 p ≤
      ∑ p ∈ range (PE + 1), ctA3 (Real.exp (2 * δ)) Jh p + ctA3 (Real.exp (2 * δ)) Jh PE * qr / (1 - qr) := by
  have hJh : 0 < Jh := lt_of_lt_of_le hJ hJJ
  have hE0 : 0 ≤ Real.exp (2 * δ) := (Real.exp_pos _).le
  have ha : ∀ p, 0 ≤ ctA3 (Real.exp (2 * δ)) Jh p := ctA3_nonneg hE0 hJh.le
  have hterm : ∀ p, cexp (fun a => kConc 3 a J) δ p * dConc 3 p ≤ ctA3 (Real.exp (2 * δ)) Jh p := by
    intro p
    unfold cexp ctA3
    rw [dConc_three]
    have hx : Real.exp (2 * δ * (p : ℝ)) = Real.exp (2 * δ) ^ p := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [hx]
    have m := kConc_mono (N := 3) (by norm_num) p hJ.le hJJ
    have hp : 0 ≤ Real.exp (2 * δ) ^ p := pow_nonneg hE0 p
    have hq : (0 : ℝ) ≤ 2 * (p : ℝ) + 1 := by positivity
    calc kConc 3 p J * Real.exp (2 * δ) ^ p * (2 * (p : ℝ) + 1)
        ≤ kConc 3 p Jh * Real.exp (2 * δ) ^ p * (2 * (p : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right m hp) hq
      _ = (2 * (p : ℝ) + 1) * kConc 3 p Jh * Real.exp (2 * δ) ^ p := by ring
  obtain ⟨hs, hb⟩ := geom_tail (A := PE) ha hq0 hq1 hr
  have hsa : Summable (ctA3 (Real.exp (2 * δ)) Jh) := by
    have : Summable (fun n => ctA3 (Real.exp (2 * δ)) Jh (n + (PE + 1))) := hs.congr (fun n => by congr 1; omega)
    exact (summable_nat_add_iff (PE + 1)).mp this
  have h1 : ∑ p ∈ range (A + 1), cexp (fun a => kConc 3 a J) δ p * dConc 3 p ≤
      ∑ p ∈ range (A + 1), ctA3 (Real.exp (2 * δ)) Jh p := Finset.sum_le_sum (fun p _ => hterm p)
  have h2 : ∑ p ∈ range (A + 1), ctA3 (Real.exp (2 * δ)) Jh p ≤ ∑' p, ctA3 (Real.exp (2 * δ)) Jh p :=
    hsa.sum_le_tsum (range (A + 1)) (fun p _ => ha p)
  have h3 : ∑' p, ctA3 (Real.exp (2 * δ)) Jh p =
      ∑ p ∈ range (PE + 1), ctA3 (Real.exp (2 * δ)) Jh p + ∑' n, ctA3 (Real.exp (2 * δ)) Jh (PE + 1 + n) := by
    rw [← hsa.sum_add_tsum_nat_add (PE + 1)]
    congr 1
    exact tsum_congr (fun n => by congr 1; omega)
  have h4 : ctA3 (Real.exp (2 * δ)) Jh PE * (qr / (1 - qr)) = ctA3 (Real.exp (2 * δ)) Jh PE * qr / (1 - qr) := by
    rw [mul_div_assoc]
  linarith

/-- the core's lamT encloses Σ_{p ≤ PE} a_p + a_PE q/(1 - q) at E = e^{2 d/2^Q} (model 3) -/
theorem ctLamT_mem3 {cf : Cfg} {ks : Array SI} {Ja : SI} {d : ℤ} {Jh : ℝ} (hJa : Ja.Mem Jh)
    (hks : ∀ p ≤ cf.PE, (ks[p]!).Mem (kConc 3 p Jh))
    (hflag : (ctQQ 3 cf Ja (expI (SI.smulN 2 (SI.pt d)))).hi < SQ) :
    (ctLamT 3 cf ks Ja d).Mem (∑ p ∈ range (cf.PE + 1), ctA3 (Real.exp (2 * ((d : ℝ) / 2 ^ Q))) Jh p +
      ctA3 (Real.exp (2 * ((d : ℝ) / 2 ^ Q))) Jh cf.PE *
        ((2 * (cf.PE : ℝ) + 3) / (2 * (cf.PE : ℝ) + 1) * Jh / (2 * (cf.PE : ℝ) + 2) * Real.exp (2 * ((d : ℝ) / 2 ^ Q))) /
        (1 - (2 * (cf.PE : ℝ) + 3) / (2 * (cf.PE : ℝ) + 1) * Jh / (2 * (cf.PE : ℝ) + 2) * Real.exp (2 * ((d : ℝ) / 2 ^ Q)))) := by
  have he : (expI (SI.smulN 2 (SI.pt d))).Mem (Real.exp (2 * ((d : ℝ) / 2 ^ Q))) := by
    have := mem_expI (SI.mem_smulN 2 (SI.mem_pt d))
    push_cast at this
    exact this
  obtain ⟨hl, hlast⟩ := ctLoop_mem3 (cf := cf) he hks
  have hq := ctQQ_mem3 (cf := cf) hJa he
  have hden : (SI.one - ctQQ 3 cf Ja (expI (SI.smulN 2 (SI.pt d)))).Mem
      (1 - (2 * (cf.PE : ℝ) + 3) / (2 * (cf.PE : ℝ) + 1) * Jh / (2 * (cf.PE : ℝ) + 2) * Real.exp (2 * ((d : ℝ) / 2 ^ Q))) :=
    SI.mem_sub mem_one' hq
  have hlo : 0 < (SI.one - ctQQ 3 cf Ja (expI (SI.smulN 2 (SI.pt d)))).lo := by
    show 0 < (SI.ofInt 1).lo - (ctQQ 3 cf Ja (expI (SI.smulN 2 (SI.pt d)))).hi
    show 0 < 1 * SQ - (ctQQ 3 cf Ja (expI (SI.smulN 2 (SI.pt d)))).hi
    omega
  unfold ctLamT
  exact SI.mem_add hl (SI.mem_div (SI.mem_mul hlast hq) hden (Or.inl hlo))

/-- G_Q(δ) Λ²/(1 - e^{-2δ}) ≤ con/2^Q at a valid grid point d ≠ 0 (model 3; κ_Q^tri ≤ kapt, Λ ≤ lamT) -/
theorem GQ_lam_le_con3 {cf : Cfg} {ks : Array SI} {kapt Ja : SI} {d : ℤ} {J kaptR lamR : ℝ} {L : ℕ} (hLL : cf.LL = L)
    (hv : ctValid 3 cf Ja d = true) (hd : d ≠ 0) (hkap : kapt.Mem kaptR) (hkap0 : 0 ≤ kaptR)
    (hkle : kapQtri 3 J L ≤ kaptR) (hlam : (ctLamT 3 cf ks Ja d).Mem lamR) {Λ : ℝ} (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ lamR) :
    GQ 3 J ((d : ℝ) / 2 ^ Q) L * (Λ ^ 2 / (1 - Real.exp (-(2 * ((d : ℝ) / 2 ^ Q))))) ≤
      ((ctCon 3 cf ks kapt Ja d : ℤ) : ℝ) / 2 ^ Q := by
  have hd' : (d == 0) = false := by simpa using hd
  have e : ctCon 3 cf ks kapt Ja d = (expI (SI.smulN (-(2 * ((cf.LL : Int) + 1))) (SI.pt d)) * kapt.sqrt *
      (ctLamT 3 cf ks Ja d * ctLamT 3 cf ks Ja d / (SI.one - expI (SI.smulN (-2) (SI.pt d))))).hi := by
    unfold ctCon; rw [if_pos hv, ite_eq_left (by decide), hd']; rfl
  rw [e]
  have hlo : 0 < (SI.one - expI (SI.smulN (-2) (SI.pt d))).lo := by
    unfold ctValid at hv
    have h2 := ((Bool.and_eq_true _ _).mp hv).2
    rw [hd'] at h2
    simpa using h2
  have hden : (SI.one - expI (SI.smulN (-2) (SI.pt d))).Mem (1 - Real.exp (-(2 * ((d : ℝ) / 2 ^ Q)))) := by
    have h := SI.mem_sub mem_one' (mem_expI (SI.mem_smulN (-2) (SI.mem_pt d)))
    have e2 : ((-2 : ℤ) : ℝ) * ((d : ℝ) / 2 ^ Q) = -(2 * ((d : ℝ) / 2 ^ Q)) := by push_cast; ring
    rw [e2] at h
    exact h
  have hD0 : 0 < 1 - Real.exp (-(2 * ((d : ℝ) / 2 ^ Q))) := by
    obtain ⟨h1, _⟩ := hden
    have h2 : (0 : ℝ) < ((SI.one - expI (SI.smulN (-2) (SI.pt d))).lo : ℝ) := by exact_mod_cast hlo
    have h2Q : (0 : ℝ) < 2 ^ Q := by positivity
    have h3 : (0 : ℝ) < (1 - Real.exp (-(2 * ((d : ℝ) / 2 ^ Q)))) * 2 ^ Q := lt_of_lt_of_le h2 h1
    exact pos_of_mul_pos_left h3 h2Q.le
  have hx := mem_expI (SI.mem_smulN (-(2 * ((cf.LL : Int) + 1))) (SI.mem_pt d))
  have hm := le_hi_of_mem (SI.mem_mul (SI.mem_mul hx (SI.mem_sqrt hkap hkap0))
    (SI.mem_div (SI.mem_mul hlam hlam) hden (Or.inl hlo)))
  have hexp : ((-(2 * ((cf.LL : Int) + 1)) : ℤ) : ℝ) * ((d : ℝ) / 2 ^ Q) = -(2 * ((d : ℝ) / 2 ^ Q) * ((L : ℝ) + 1)) := by
    rw [hLL]; push_cast; ring
  rw [hexp] at hm
  unfold GQ
  have hs : Real.sqrt (kapQtri 3 J L) ≤ Real.sqrt kaptR := Real.sqrt_le_sqrt hkle
  have hΛ2 : Λ ^ 2 ≤ lamR * lamR := by rw [sq]; exact mul_le_mul hΛ hΛ hΛ0 (le_trans hΛ0 hΛ)
  have hq : Λ ^ 2 / (1 - Real.exp (-(2 * ((d : ℝ) / 2 ^ Q)))) ≤
      lamR * lamR / (1 - Real.exp (-(2 * ((d : ℝ) / 2 ^ Q)))) := div_le_div_of_nonneg_right hΛ2 hD0.le
  have hE0 := (Real.exp_pos (-(2 * ((d : ℝ) / 2 ^ Q) * ((L : ℝ) + 1)))).le
  calc Real.exp (-(2 * ((d : ℝ) / 2 ^ Q) * ((L : ℝ) + 1))) * Real.sqrt (kapQtri 3 J L) *
        (Λ ^ 2 / (1 - Real.exp (-(2 * ((d : ℝ) / 2 ^ Q)))))
      ≤ Real.exp (-(2 * ((d : ℝ) / 2 ^ Q) * ((L : ℝ) + 1))) * Real.sqrt kaptR *
        (lamR * lamR / (1 - Real.exp (-(2 * ((d : ℝ) / 2 ^ Q))))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hs hE0) hq (div_nonneg (sq_nonneg _) hD0.le)
          (mul_nonneg hE0 (Real.sqrt_nonneg _))
    _ ≤ _ := hm

/-- √κ_Q^tri e^{2J} ≤ con/2^Q at the valid grid point d = 0 (model 3) -/
theorem con0_ge {cf : Cfg} {ks : Array SI} {kapt Ja : SI} {J Jh kaptR : ℝ} {L : ℕ}
    (hv : ctValid 3 cf Ja 0 = true) (hkap : kapt.Mem kaptR) (hkap0 : 0 ≤ kaptR) (hkle : kapQtri 3 J L ≤ kaptR)
    (hJa : Ja.Mem Jh) (hJJ : J ≤ Jh) :
    Real.sqrt (kapQtri 3 J L) * Real.exp (2 * J) ≤ ((ctCon 3 cf ks kapt Ja 0 : ℤ) : ℝ) / 2 ^ Q := by
  have e : ctCon 3 cf ks kapt Ja 0 = (expI (SI.smulN (-(2 * ((cf.LL : Int) + 1))) (SI.pt 0)) * kapt.sqrt *
      expI (SI.smulN 2 Ja)).hi := by
    unfold ctCon; rw [if_pos hv, ite_eq_left (by decide), ite_eq_left (by decide)]
  rw [e]
  have hx := mem_expI (SI.mem_smulN (-(2 * ((cf.LL : Int) + 1))) (SI.mem_pt 0))
  have hj := mem_expI (SI.mem_smulN 2 hJa)
  have hm := le_hi_of_mem (SI.mem_mul (SI.mem_mul hx (SI.mem_sqrt hkap hkap0)) hj)
  have e0 : ((-(2 * ((cf.LL : Int) + 1)) : ℤ) : ℝ) * (((0 : ℤ) : ℝ) / 2 ^ Q) = 0 := by push_cast; ring
  rw [e0, Real.exp_zero, one_mul] at hm
  have e2 : ((2 : ℤ) : ℝ) * Jh = 2 * Jh := by push_cast; ring
  rw [e2] at hm
  have hs : Real.sqrt (kapQtri 3 J L) ≤ Real.sqrt kaptR := Real.sqrt_le_sqrt hkle
  have hE : Real.exp (2 * J) ≤ Real.exp (2 * Jh) := Real.exp_le_exp.mpr (by linarith)
  calc Real.sqrt (kapQtri 3 J L) * Real.exp (2 * J) ≤ Real.sqrt kaptR * Real.exp (2 * Jh) :=
        mul_le_mul hs hE (Real.exp_pos _).le (Real.sqrt_nonneg _)
    _ ≤ _ := hm

/-- the label weights at model 3: √k_l(J_a) e^{lδ} ≤ g_l/2^Q -/
theorem ctg_ge3 {cf : Cfg} {ks : Array SI} {d : ℤ} {Jh : ℝ} (hJh : 0 ≤ Jh) {l : ℕ} (hl : l ≤ cf.LL)
    (hk : (ks[l]!).Mem (kConc 3 l Jh)) :
    Real.sqrt (kConc 3 l Jh) * Real.exp ((l : ℝ) * ((d : ℝ) / 2 ^ Q)) ≤ (((ctg cf ks d)[l]! : ℤ) : ℝ) / 2 ^ Q := by
  have e : (ctg cf ks d)[l]! = (ks[l]!.sqrt * expI (SI.smulN (l : Int) (SI.pt d))).hi := by
    unfold ctg
    rw [getElem!_amap _ _ (by simp; omega), getElem!_pos (Array.range (cf.LL + 1)) l (by simp; omega)]
    simp
  rw [e]
  have hx := mem_expI (SI.mem_smulN (l : Int) (SI.mem_pt d))
  have h := le_hi_of_mem (SI.mem_mul (SI.mem_sqrt hk (kConc3_nonneg hJh l)) hx)
  push_cast at h
  exact h

/-- the state weights at model 3: √k_s(J_a) e^{δΨ(s)} ≤ G_j/2^Q for the labels of position j (≤ L) -/
theorem ctG_ge3 {cf : Cfg} {ks : Array SI} {st : States} {d : ℤ} {Jh : ℝ} (hJh : 0 ≤ Jh)
    (hks : ∀ l ≤ cf.LL, (ks[l]!).Mem (kConc 3 l Jh)) {j : ℕ} (hj : j < st.t.size) (ht : st.t[j]! ≤ cf.LL)
    (hh : st.h[j]! ≤ cf.LL) (hb : st.b[j]! ≤ cf.LL) :
    Real.sqrt (kS 3 Jh ![st.t[j]!, st.h[j]!, st.b[j]!]) * Real.exp (((d : ℝ) / 2 ^ Q) * Psi ![st.t[j]!, st.h[j]!, st.b[j]!]) ≤
      (((ctG cf ks st d)[j]! : ℤ) : ℝ) / 2 ^ Q := by
  have e : (ctG cf ks st d)[j]! = umul (umul (ctg cf ks d)[st.t[j]!]! (ctg cf ks d)[st.h[j]!]!) (ctg cf ks d)[st.b[j]!]! := by
    unfold ctG
    rw [getElem!_amap _ _ (by simp; omega), getElem!_pos (Array.range st.t.size) j (by simp; omega)]
    simp
  rw [e]
  have g1 := ctg_ge3 (cf := cf) (ks := ks) (d := d) hJh ht (hks _ ht)
  have g2 := ctg_ge3 (cf := cf) (ks := ks) (d := d) hJh hh (hks _ hh)
  have g3 := ctg_ge3 (cf := cf) (ks := ks) (d := d) hJh hb (hks _ hb)
  have n1 : 0 ≤ Real.sqrt (kConc 3 st.t[j]! Jh) * Real.exp ((st.t[j]! : ℝ) * ((d : ℝ) / 2 ^ Q)) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
  have n2 : 0 ≤ Real.sqrt (kConc 3 st.h[j]! Jh) * Real.exp ((st.h[j]! : ℝ) * ((d : ℝ) / 2 ^ Q)) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
  have n3 : 0 ≤ Real.sqrt (kConc 3 st.b[j]! Jh) * Real.exp ((st.b[j]! : ℝ) * ((d : ℝ) / 2 ^ Q)) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
  have p12 := umul_le' g1 g2 n1 n2
  have p123 := umul_le' p12 g3 (mul_nonneg n1 n2) n3
  have ek : Real.sqrt (kS 3 Jh ![st.t[j]!, st.h[j]!, st.b[j]!]) * Real.exp (((d : ℝ) / 2 ^ Q) * Psi ![st.t[j]!, st.h[j]!, st.b[j]!]) =
      Real.sqrt (kConc 3 st.t[j]! Jh) * Real.exp ((st.t[j]! : ℝ) * ((d : ℝ) / 2 ^ Q)) *
        (Real.sqrt (kConc 3 st.h[j]! Jh) * Real.exp ((st.h[j]! : ℝ) * ((d : ℝ) / 2 ^ Q))) *
        (Real.sqrt (kConc 3 st.b[j]! Jh) * Real.exp ((st.b[j]! : ℝ) * ((d : ℝ) / 2 ^ Q))) := by
    unfold kS Psi
    rw [Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [Real.sqrt_mul (mul_nonneg (kConc3_nonneg hJh _) (kConc3_nonneg hJh _)),
      Real.sqrt_mul (kConc3_nonneg hJh _)]
    push_cast
    rw [show ((d : ℝ) / 2 ^ Q) * ((st.t[j]! : ℝ) + (st.h[j]! : ℝ) + (st.b[j]! : ℝ)) =
      (st.t[j]! : ℝ) * ((d : ℝ) / 2 ^ Q) + (st.h[j]! : ℝ) * ((d : ℝ) / 2 ^ Q) + (st.b[j]! : ℝ) * ((d : ℝ) / 2 ^ Q) by ring,
      Real.exp_add, Real.exp_add]
    ring
  rw [ek]
  exact p123

end G2Num.L5

#print axioms G2Num.L5.lam_partial_le3
#print axioms G2Num.L5.ctLamT_mem3
#print axioms G2Num.L5.GQ_lam_le_con3
#print axioms G2Num.L5.con0_ge
#print axioms G2Num.L5.ctG_ge3
