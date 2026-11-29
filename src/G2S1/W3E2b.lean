/-
G2S1.W3E2b (W3c;: the coefficients c_τ(s) of R_τK^{1/2} on levels ≥ 2.
r_l = l/J + k_{l+1}/k_l (S2's kConc_deriv_mul) and k_{l+1}(2l + N) ≤ J k_l (the three-term recurrence) give
c_τ(s)² = r_{s_τ}² k_{s_0}k_{s_1}k_{s_2}; the states with |s| = 4 are bounded one by one and |s| ≥ 5 by a geometric tail.
N = 3: |c_τ(s)| ≤ (5/29)J (the paper's J/5.80, dominant state (2,1,1)); N = 4: |c_τ(s)| ≤ 0.11J (the state (3,1,0), which the
paper's level count excludes on H, is not excluded here, so the bound is above the paper's J/9.79; (E2) has room for it).
-/
import G2S1.W3E2a

noncomputable section
open MeasureTheory Real Filter
open scoped InnerProductSpace

namespace G2S1W

open G2Kernel G2S4a

variable {N : ℕ}

theorem kConc_succ_le (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (l : ℕ) :
    kConc N (l + 1) J * (2 * (l : ℝ) + N) ≤ J * kConc N l J := by
  have h := kConc_three_term N hN l J
  have hp := kConc_pos hN (l + 2) hJ
  nlinarith

theorem J_rate (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (l : ℕ) :
    J * rate N l J = l + J * (kConc N (l + 1) J / kConc N l J) := by
  have hk := kConc_pos hN l hJ
  have h := kConc_deriv_mul N hN l J
  unfold rate
  rw [mul_div_assoc', mul_div_assoc', div_eq_iff hk.ne', add_mul, div_mul_cancel₀ _ hk.ne']
  linarith

theorem rate_nonneg (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (l : ℕ) : 0 ≤ rate N l J :=
  div_nonneg (deriv_kConc_bound hN l hJ).1 (kConc_pos hN l hJ).le

theorem J_rate_le (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (l : ℕ) : J * rate N l J ≤ l + J ^ 2 / (2 * l + N) := by
  rw [J_rate hN hJ l]
  have hk := kConc_pos hN l hJ
  have h := kConc_succ_le hN hJ l
  have hd : (0 : ℝ) < 2 * l + N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    positivity
  have : J * (kConc N (l + 1) J / kConc N l J) ≤ J ^ 2 / (2 * l + N) := by
    rw [mul_div_assoc', div_le_div_iff₀ hk hd]; nlinarith
  linarith

theorem J_rate0 (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hk0 : 1 ≤ kConc N 0 J) : J * rate N 0 J ≤ J * kConc N 1 J := by
  rw [J_rate hN hJ 0]
  have hk1 := kConc_pos hN 1 hJ
  have : kConc N 1 J / kConc N 0 J ≤ kConc N 1 J := div_le_self hk1.le hk0
  push_cast
  nlinarith

theorem cRow_nonneg (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (τ r : Fin 3) (l : ℕ) : 0 ≤ cRow N J τ r l := by
  unfold cRow
  split_ifs
  · exact mul_nonneg (rate_nonneg hN hJ l) (Real.sqrt_nonneg _)
  · exact Real.sqrt_nonneg _

theorem cR_nonneg (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (τ : Fin 3) (s : Fin 3 → ℕ) : 0 ≤ cR N J τ s :=
  Finset.prod_nonneg fun r _ => cRow_nonneg hN hJ τ r (s r)

theorem cRow_sq (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (τ r : Fin 3) (l : ℕ) :
    cRow N J τ r l ^ 2 = (if r = τ then rate N l J ^ 2 else 1) * kConc N l J := by
  unfold cRow
  split_ifs
  · rw [rsk, mul_pow, Real.sq_sqrt (kConc_pos hN l hJ).le]
  · rw [sqk, Real.sq_sqrt (kConc_pos hN l hJ).le, one_mul]

theorem cR_sq (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (τ : Fin 3) (s : Fin 3 → ℕ) :
    cR N J τ s ^ 2 = rate N (s τ) J ^ 2 * (kConc N (s 0) J * kConc N (s 1) J * kConc N (s 2) J) := by
  rw [cR, ← Finset.prod_pow]
  simp only [cRow_sq hN hJ]
  rw [Finset.prod_mul_distrib, Fintype.prod_ite_eq' τ (fun r => rate N (s r) J ^ 2), Fin.prod_univ_three]

theorem kConc_le_geom (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (l : ℕ) : kConc N l J ≤ kConc N 0 J * (J / N) ^ l := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  induction l with
  | zero => simp
  | succ l ih =>
    have h := kConc_succ_le hN hJ l
    have hk1 := kConc_pos hN (l + 1) hJ
    have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    have h2 : kConc N (l + 1) J * N ≤ J * kConc N l J := by nlinarith
    have h3 : kConc N (l + 1) J ≤ J * kConc N l J / N := by rw [le_div_iff₀ hN']; exact h2
    calc kConc N (l + 1) J ≤ J * kConc N l J / N := h3
      _ ≤ J * (kConc N 0 J * (J / N) ^ l) / N := by gcongr
      _ = kConc N 0 J * (J / N) ^ (l + 1) := by rw [pow_succ]; ring

theorem geom_tail {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 4) (n : ℕ) (hn : 5 ≤ n) :
    ((n : ℝ) + 1) ^ 2 * x ^ n ≤ 36 * x ^ 5 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
    have hxn := pow_nonneg hx0 n
    have h1 : ((n : ℝ) + 1 + 1) ^ 2 * x ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    calc ((↑(n + 1) : ℝ) + 1) ^ 2 * x ^ (n + 1) = (((n : ℝ) + 1 + 1) ^ 2 * x) * x ^ n := by push_cast; ring
      _ ≤ ((n : ℝ) + 1) ^ 2 * x ^ n := mul_le_mul_of_nonneg_right h1 hxn
      _ ≤ 36 * x ^ 5 := ih

/-- the geometric tail for |s| ≥ 5 -/
theorem cR_tail (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (τ : Fin 3) (s : Fin 3 → ℕ)
    (hs : 5 ≤ s 0 + s 1 + s 2) : J ^ 2 * cR N J τ s ^ 2 ≤ 36 * kConc N 0 J ^ 3 * (J / N) ^ 5 := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN' : (0 : ℝ) < N := by linarith
  set n := s 0 + s 1 + s 2 with hndef
  have hx0 : 0 ≤ J / N := by positivity
  have hx : J / N ≤ 1 / 4 := by rw [div_le_iff₀ hN']; nlinarith
  have hk0 := kConc_pos hN 0 hJ
  -- (J r_{s τ})² ≤ (n + 1)²
  have hst : s τ ≤ n := by fin_cases τ <;> simp [hndef] <;> omega
  have hr := J_rate_le hN hJ (s τ)
  have hr0 := mul_nonneg hJ.le (rate_nonneg hN hJ (s τ))
  have hfrac : J ^ 2 / (2 * (s τ : ℝ) + N) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) (s τ)]
  have hst' : (s τ : ℝ) ≤ n := by exact_mod_cast hst
  have hr2 : (J * rate N (s τ) J) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := pow_le_pow_left₀ hr0 (by linarith) 2
  -- the k product
  have g0 := kConc_le_geom hN hJ (s 0)
  have g1 := kConc_le_geom hN hJ (s 1)
  have g2 := kConc_le_geom hN hJ (s 2)
  have hK : kConc N (s 0) J * kConc N (s 1) J * kConc N (s 2) J ≤ kConc N 0 J ^ 3 * (J / N) ^ n := by
    calc kConc N (s 0) J * kConc N (s 1) J * kConc N (s 2) J ≤
          (kConc N 0 J * (J / N) ^ (s 0)) * (kConc N 0 J * (J / N) ^ (s 1)) * (kConc N 0 J * (J / N) ^ (s 2)) := by
          have p0 := (kConc_pos hN (s 0) hJ).le
          have p1 := (kConc_pos hN (s 1) hJ).le
          have p2 := (kConc_pos hN (s 2) hJ).le
          gcongr
      _ = kConc N 0 J ^ 3 * (J / N) ^ n := by rw [hndef, pow_add, pow_add]; ring
  have hKn : 0 ≤ kConc N (s 0) J * kConc N (s 1) J * kConc N (s 2) J := by
    have p0 := (kConc_pos hN (s 0) hJ).le
    have p1 := (kConc_pos hN (s 1) hJ).le
    have p2 := (kConc_pos hN (s 2) hJ).le
    positivity
  have ht := geom_tail hx0 hx n hs
  have e : J ^ 2 * cR N J τ s ^ 2 = (J * rate N (s τ) J) ^ 2 * (kConc N (s 0) J * kConc N (s 1) J * kConc N (s 2) J) := by
    rw [cR_sq hN hJ]; ring
  rw [e]
  calc (J * rate N (s τ) J) ^ 2 * (kConc N (s 0) J * kConc N (s 1) J * kConc N (s 2) J)
      ≤ ((n : ℝ) + 1) ^ 2 * (kConc N 0 J ^ 3 * (J / N) ^ n) :=
        mul_le_mul hr2 hK hKn (by positivity)
    _ = kConc N 0 J ^ 3 * (((n : ℝ) + 1) ^ 2 * (J / N) ^ n) := by ring
    _ ≤ kConc N 0 J ^ 3 * (36 * (J / N) ^ 5) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = 36 * kConc N 0 J ^ 3 * (J / N) ^ 5 := by ring

/-- **the coefficient bound** from the 15 states with |s| = 4 and the tail -/
theorem cR_le (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (C : ℝ) (hC : 0 ≤ C)
    (hb4 : ∀ l m n : ℕ, l + m + n = 4 →
      (J * rate N l J) ^ 2 * (kConc N l J * kConc N m J * kConc N n J) ≤ C ^ 2 * J ^ 4)
    (htail : 36 * kConc N 0 J ^ 3 * (J / N) ^ 5 ≤ C ^ 2 * J ^ 4) (τ : Fin 3) (s : Fin 3 → ℕ)
    (hs : 4 ≤ s 0 + s 1 + s 2) : |cR N J τ s| ≤ C * J := by
  rw [abs_of_nonneg (cR_nonneg hN hJ τ s)]
  have hsq : J ^ 2 * cR N J τ s ^ 2 ≤ C ^ 2 * J ^ 4 := by
    rcases Nat.lt_or_ge (s 0 + s 1 + s 2) 5 with h4 | h5
    · have h4' : s 0 + s 1 + s 2 = 4 := by omega
      rw [cR_sq hN hJ]
      fin_cases τ
      · have := hb4 (s 0) (s 1) (s 2) h4'
        simp only [Fin.zero_eta]
        nlinarith [this]
      · have := hb4 (s 1) (s 0) (s 2) (by omega)
        simp only [Fin.mk_one]
        nlinarith [this]
      · have := hb4 (s 2) (s 0) (s 1) (by omega)
        simp only [Fin.reduceFinMk]
        nlinarith [this]
    · exact (cR_tail hN hJ hJ1 τ s h5).trans htail
  have h2 : cR N J τ s ^ 2 ≤ (C * J) ^ 2 := by
    have hJ2 : 0 < J ^ 2 := by positivity
    have : J ^ 2 * cR N J τ s ^ 2 ≤ J ^ 2 * (C * J) ^ 2 := by nlinarith [hsq]
    exact le_of_mul_le_mul_left this hJ2
  exact (pow_le_pow_iff_left₀ (cR_nonneg hN hJ τ s) (by positivity) two_ne_zero).mp h2

theorem prod4_le {r a b c R A B C' : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hR : r ≤ R) (hA : a ≤ A) (hB : b ≤ B) (hC : c ≤ C') : r * (a * b * c) ≤ R * (A * B * C') :=
  mul_le_mul hR (mul_le_mul (mul_le_mul hA hB hb (ha.trans hA)) hC hc
    (mul_nonneg (ha.trans hA) (hb.trans hB))) (mul_nonneg (mul_nonneg ha hb) hc) (hr.trans hR)

/-- the N = 3 bounds of k_l (l ≤ 4) -/
def K3 (J : ℝ) : ℕ → ℝ
  | 0 => 1000017 / 1000000
  | 1 => 33334 / 100000 * J
  | 2 => 666682 / 10000000 * J ^ 2
  | 3 => 666682 / 10000000 * J ^ 3 / 7
  | _ => 666682 / 10000000 * J ^ 4 / 63

/-- the N = 3 bounds of (J r_l)² (l ≤ 4) -/
def R3 (J : ℝ) : ℕ → ℝ
  | 0 => (33334 / 100000 * J ^ 2) ^ 2
  | 1 => (1 + J ^ 2 / 5) ^ 2
  | 2 => (2 + J ^ 2 / 7) ^ 2
  | 3 => (3 + J ^ 2 / 9) ^ 2
  | _ => (4 + J ^ 2 / 11) ^ 2

def K4 (J : ℝ) : ℕ → ℝ
  | 0 => 1000013 / 1000000
  | 1 => 250003 / 1000000 * J
  | 2 => 416670 / 10000000 * J ^ 2
  | 3 => 416670 / 10000000 * J ^ 3 / 8
  | _ => 416670 / 10000000 * J ^ 4 / 80

def R4 (J : ℝ) : ℕ → ℝ
  | 0 => (250003 / 1000000 * J ^ 2) ^ 2
  | 1 => (1 + J ^ 2 / 6) ^ 2
  | 2 => (2 + J ^ 2 / 8) ^ 2
  | 3 => (3 + J ^ 2 / 10) ^ 2
  | _ => (4 + J ^ 2 / 12) ^ 2

theorem kbounds3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    1 ≤ kConc 3 0 J ∧ ∀ l, l ≤ 4 → kConc 3 l J ≤ K3 J l := by
  have hN : 2 ≤ 3 := by norm_num
  obtain ⟨h0, h1, -⟩ := momJ3_ser hJ hJ1
  rw [momJ_zero_eq hN] at h0
  rw [momJ_one_eq hN] at h1
  obtain ⟨hK0l, hK0u⟩ := G2Num.WeakN3.K0r_encl hJ.le hJ1
  obtain ⟨-, hK1u⟩ := G2Num.WeakN3.K1r_encl hJ.le hJ1
  obtain ⟨-, hM2u⟩ := G2Num.WeakN3.M2r_encl hJ.le hJ1
  have hK0u' : G2Num.K0r 3 J ≤ 16667 / 100000 := hK0u.trans (by norm_num)
  have hK1u' : G2Num.K1r 3 J ≤ 33334 / 100000 := hK1u.trans (by norm_num)
  have hM2u' : G2Num.M2r 3 J ≤ 100001 / 1000000 := hM2u.trans (by norm_num)
  have hK0l' : (1 : ℝ) / 6 ≤ G2Num.K0r 3 J := le_trans (by norm_num) hK0l
  obtain ⟨-, -, -, -, -, hK0n, -⟩ := G2Num.WeakA2PaperN3.rem_nonneg hJ.le hJ1
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have k0u : kConc 3 0 J ≤ 1000017 / 1000000 := by rw [h0]; nlinarith
  have k0l : 1 ≤ kConc 3 0 J := by rw [h0]; nlinarith [mul_nonneg (sq_nonneg J) hK0n]
  have k1u : kConc 3 1 J ≤ 33334 / 100000 * J := by rw [h1]; nlinarith
  have hk2 := G2Num.WeakA2PaperN3.hk2 hJ.le hJ1
  rw [k2_eq_kConc hN hJ] at hk2
  have k2u : kConc 3 2 J ≤ 666682 / 10000000 * J ^ 2 := by rw [hk2]; nlinarith [sq_nonneg J]
  have s2 := kConc_succ_le hN hJ 2
  have s3 := kConc_succ_le hN hJ 3
  push_cast at s2 s3
  have k3u : kConc 3 3 J ≤ 666682 / 10000000 * J ^ 3 / 7 := by nlinarith
  have k4u : kConc 3 4 J ≤ 666682 / 10000000 * J ^ 4 / 63 := by nlinarith
  refine ⟨k0l, fun l hl => ?_⟩
  interval_cases l
  · exact k0u
  · exact k1u
  · exact k2u
  · exact k3u
  · exact k4u

theorem kbounds4 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    1 ≤ kConc 4 0 J ∧ ∀ l, l ≤ 4 → kConc 4 l J ≤ K4 J l := by
  have hN : 2 ≤ 4 := by norm_num
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have hJ4 : J ^ 4 ≤ 1 / 100000000 := by nlinarith
  obtain ⟨k0l', k0u'⟩ := G2Num.WeakA2PaperN4.k0_bounds hJ.le hJ1
  obtain ⟨-, k1u'⟩ := G2Num.WeakA2PaperN4.k1_bounds hJ.le hJ1
  have k2u' := G2Num.WeakA2PaperN4.k2_bound hJ.le hJ1
  rw [k0_eq_kConc hN] at k0l' k0u'
  rw [k1_eq_kConc hN] at k1u'
  rw [k2_eq_kConc hN hJ] at k2u'
  have k0u : kConc 4 0 J ≤ 1000013 / 1000000 := by nlinarith
  have k0l : 1 ≤ kConc 4 0 J := by nlinarith [sq_nonneg J]
  have k1u : kConc 4 1 J ≤ 250003 / 1000000 * J := by nlinarith [pow_pos hJ 3]
  have k2u : kConc 4 2 J ≤ 416670 / 10000000 * J ^ 2 := by nlinarith [sq_nonneg J]
  have s2 := kConc_succ_le hN hJ 2
  have s3 := kConc_succ_le hN hJ 3
  push_cast at s2 s3
  have k3u : kConc 4 3 J ≤ 416670 / 10000000 * J ^ 3 / 8 := by nlinarith
  have k4u : kConc 4 4 J ≤ 416670 / 10000000 * J ^ 4 / 80 := by nlinarith
  refine ⟨k0l, fun l hl => ?_⟩
  interval_cases l
  · exact k0u
  · exact k1u
  · exact k2u
  · exact k3u
  · exact k4u

theorem rbounds (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (hk0 : 1 ≤ kConc N 0 J) (U1 : ℝ)
    (hk1 : kConc N 1 J ≤ U1 * J) (l : ℕ) (hl : 1 ≤ l) :
    (J * rate N 0 J) ^ 2 ≤ (U1 * J ^ 2) ^ 2 ∧ (J * rate N l J) ^ 2 ≤ ((l : ℝ) + J ^ 2 / (2 * l + N)) ^ 2 := by
  have h0 := J_rate0 hN hJ hk0
  have hr0 := mul_nonneg hJ.le (rate_nonneg hN hJ 0)
  have hrl := mul_nonneg hJ.le (rate_nonneg hN hJ l)
  constructor
  · exact pow_le_pow_left₀ hr0 (by nlinarith) 2
  · exact pow_le_pow_left₀ hrl (J_rate_le hN hJ l) 2

set_option maxHeartbeats 1000000 in
theorem hb4_N3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    ∀ l m n : ℕ, l + m + n = 4 →
      (J * rate 3 l J) ^ 2 * (kConc 3 l J * kConc 3 m J * kConc 3 n J) ≤ (5 / 29) ^ 2 * J ^ 4 := by
  have hN : 2 ≤ 3 := by norm_num
  obtain ⟨hk0, hK⟩ := kbounds3 hJ hJ1
  have hR : ∀ l, l ≤ 4 → (J * rate 3 l J) ^ 2 ≤ R3 J l := by
    intro l hl
    have hk1 := hK 1 (by norm_num)
    interval_cases l
    · exact (rbounds hN hJ hk0 _ hk1 1 le_rfl).1
    · have := (rbounds hN hJ hk0 _ hk1 1 le_rfl).2; simp only [R3]; norm_num at this ⊢; exact this
    · have := (rbounds hN hJ hk0 _ hk1 2 (by norm_num)).2; simp only [R3]; norm_num at this ⊢; exact this
    · have := (rbounds hN hJ hk0 _ hk1 3 (by norm_num)).2; simp only [R3]; norm_num at this ⊢; exact this
    · have := (rbounds hN hJ hk0 _ hk1 4 (by norm_num)).2; simp only [R3]; norm_num at this ⊢; exact this
  have kp : ∀ l, 0 < kConc 3 l J := fun l => kConc_pos hN l hJ
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have hp4 := pow_pos hJ 4
  have hJ6 : J ^ 6 ≤ J ^ 4 * (1 / 10000) := by nlinarith
  have hJ8 : J ^ 8 ≤ J ^ 4 * (1 / 100000000) := by nlinarith
  intro l m n h
  have hl : l ≤ 4 := by omega
  have hm : m ≤ 4 := by omega
  have hn : n ≤ 4 := by omega
  refine (prod4_le (sq_nonneg _) (kp l).le (kp m).le (kp n).le (hR l hl) (hK l hl) (hK m hm) (hK n hn)).trans ?_
  interval_cases l <;> interval_cases m <;> interval_cases n <;> first | omega | (simp only [K3, R3]; nlinarith)

set_option maxHeartbeats 1000000 in
theorem hb4_N4 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) :
    ∀ l m n : ℕ, l + m + n = 4 →
      (J * rate 4 l J) ^ 2 * (kConc 4 l J * kConc 4 m J * kConc 4 n J) ≤ (11 / 100) ^ 2 * J ^ 4 := by
  have hN : 2 ≤ 4 := by norm_num
  obtain ⟨hk0, hK⟩ := kbounds4 hJ hJ1
  have hR : ∀ l, l ≤ 4 → (J * rate 4 l J) ^ 2 ≤ R4 J l := by
    intro l hl
    have hk1 := hK 1 (by norm_num)
    interval_cases l
    · exact (rbounds hN hJ hk0 _ hk1 1 le_rfl).1
    · have := (rbounds hN hJ hk0 _ hk1 1 le_rfl).2; simp only [R4]; norm_num at this ⊢; exact this
    · have := (rbounds hN hJ hk0 _ hk1 2 (by norm_num)).2; simp only [R4]; norm_num at this ⊢; exact this
    · have := (rbounds hN hJ hk0 _ hk1 3 (by norm_num)).2; simp only [R4]; norm_num at this ⊢; exact this
    · have := (rbounds hN hJ hk0 _ hk1 4 (by norm_num)).2; simp only [R4]; norm_num at this ⊢; exact this
  have kp : ∀ l, 0 < kConc 4 l J := fun l => kConc_pos hN l hJ
  have hJ2 : J ^ 2 ≤ 1 / 10000 := by nlinarith
  have hp4 := pow_pos hJ 4
  have hJ6 : J ^ 6 ≤ J ^ 4 * (1 / 10000) := by nlinarith
  have hJ8 : J ^ 8 ≤ J ^ 4 * (1 / 100000000) := by nlinarith
  intro l m n h
  have hl : l ≤ 4 := by omega
  have hm : m ≤ 4 := by omega
  have hn : n ≤ 4 := by omega
  refine (prod4_le (sq_nonneg _) (kp l).le (kp m).le (kp n).le (hR l hl) (hK l hl) (hK m hm) (hK n hn)).trans ?_
  interval_cases l <;> interval_cases m <;> interval_cases n <;> first | omega | (simp only [K4, R4]; nlinarith)

theorem cR_le3 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (τ : Fin 3) (s : Fin 3 → ℕ) (hs : 4 ≤ s 0 + s 1 + s 2) :
    |cR 3 J τ s| ≤ 5 / 29 * J := by
  have hN : 2 ≤ 3 := by norm_num
  obtain ⟨-, hK⟩ := kbounds3 hJ hJ1
  have hk0 := hK 0 (by norm_num)
  have hk0n := (kConc_pos hN 0 hJ).le
  have h3 : kConc 3 0 J ^ 3 ≤ (1000017 / 1000000) ^ 3 := pow_le_pow_left₀ hk0n hk0 3
  refine cR_le hN hJ hJ1 (5 / 29) (by norm_num) (hb4_N3 hJ hJ1) ?_ τ s hs
  have hJ5 : (J / (3 : ℕ)) ^ 5 = J ^ 4 * J / 243 := by push_cast; ring
  rw [hJ5]
  have e1 := mul_le_mul_of_nonneg_right h3 (pow_pos hJ 5).le
  have e2 : J ^ 4 * J ≤ J ^ 4 * (1 / 100) := mul_le_mul_of_nonneg_left hJ1 (pow_pos hJ 4).le
  nlinarith [e1, e2, pow_pos hJ 5, pow_pos hJ 4]

theorem cR_le4 {J : ℝ} (hJ : 0 < J) (hJ1 : J ≤ 1 / 100) (τ : Fin 3) (s : Fin 3 → ℕ) (hs : 4 ≤ s 0 + s 1 + s 2) :
    |cR 4 J τ s| ≤ 11 / 100 * J := by
  have hN : 2 ≤ 4 := by norm_num
  obtain ⟨-, hK⟩ := kbounds4 hJ hJ1
  have hk0 := hK 0 (by norm_num)
  have hk0n := (kConc_pos hN 0 hJ).le
  have h3 : kConc 4 0 J ^ 3 ≤ (1000013 / 1000000) ^ 3 := pow_le_pow_left₀ hk0n hk0 3
  refine cR_le hN hJ hJ1 (11 / 100) (by norm_num) (hb4_N4 hJ hJ1) ?_ τ s hs
  have hJ5 : (J / (4 : ℕ)) ^ 5 = J ^ 4 * J / 1024 := by push_cast; ring
  rw [hJ5]
  have e1 := mul_le_mul_of_nonneg_right h3 (pow_pos hJ 5).le
  have e2 : J ^ 4 * J ≤ J ^ 4 * (1 / 100) := mul_le_mul_of_nonneg_left hJ1 (pow_pos hJ 4).le
  nlinarith [e1, e2, pow_pos hJ 5, pow_pos hJ 4]

end G2S1W
