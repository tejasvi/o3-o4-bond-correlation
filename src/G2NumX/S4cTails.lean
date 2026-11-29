/-
G2NumX.S4cTails (L5.4 op mode for the small-J core c, second part): `epsVS_holds`, `dTXS_holds`, `dTXYS_holds`.
The vertical tails τ = Σ_{a>L} |k_a| d_a and τ' = Σ_{a>L} |k_a'| d_a (G2S4a.Trunc7, d_a = (a + 1)² by G2S4a.Theta4 dConc_four) at
J ≤ J0 + h are bounded by the core's tail and tail1: the terms L < a ≤ AE explicitly from the k table at J0 + h (k increasing in J;
0 ≤ k_a' ≤ (a/J + 1) k_a, G2S4a deriv_kConc_bound), and the terms a > AE by the geometric series of ratio m2² kr (resp. m2² kr rq1)
from k_{a+1}/k_a ≤ J/(2a + 3) (ratio_le), both ratios checked < 1 by ok. ε_V, ΔT_X and ΔT_XY are then the products the core
evaluates, monotone in k_0, e^J, τ and τ'.
-/
import G2NumX.S4cTrunc

set_option autoImplicit false
set_option exponentiation.threshold 1024

noncomputable section

namespace G2Num.L5S

open G2S4a G2Kernel G2Num.PilotS4c

/-! ### geometric tails (real) -/

theorem geom_tail_le {f : ℕ → ℝ} {r : ℝ} (A : ℕ) (hf0 : ∀ n, 0 ≤ f n) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hstep : ∀ a, A ≤ a → f (a + 1) ≤ r * f a) :
    ∑' n, f (A + 1 + n) ≤ f A * (r / (1 - r)) := by
  have hpow : ∀ n, f (A + n) ≤ f A * r ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc f (A + (n + 1)) = f (A + n + 1) := rfl
        _ ≤ r * f (A + n) := hstep (A + n) (by omega)
        _ ≤ r * (f A * r ^ n) := mul_le_mul_of_nonneg_left ih hr0
        _ = f A * r ^ (n + 1) := by ring
  have hb : ∀ n, f (A + 1 + n) ≤ f A * r * r ^ n := fun n => by
    have h := hpow (n + 1)
    rw [show A + (n + 1) = A + 1 + n by omega] at h
    calc f (A + 1 + n) ≤ f A * r ^ (n + 1) := h
      _ = f A * r * r ^ n := by ring
  have hgs : Summable (fun n : ℕ => f A * r * r ^ n) := (summable_geometric_of_lt_one hr0 hr1).mul_left _
  have hs : Summable (fun n => f (A + 1 + n)) := Summable.of_nonneg_of_le (fun n => hf0 _) hb hgs
  calc ∑' n, f (A + 1 + n) ≤ ∑' n, f A * r * r ^ n := Summable.tsum_le_tsum hb hs hgs
    _ = f A * r * (1 - r)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
    _ = f A * (r / (1 - r)) := by ring

theorem tsum_tail_split {u : ℕ → ℝ} (hu : Summable u) (hu0 : ∀ a, 0 ≤ u a) (L A : ℕ) (hLA : L + 1 ≤ A) :
    ∑' a, (if a ∈ Finset.range (L + 1) then 0 else u a) =
      ∑ i ∈ Finset.range (A - L), u (L + 1 + i) + ∑' n, u (A + 1 + n) := by
  have hle : ∀ a, (if a ∈ Finset.range (L + 1) then 0 else u a) ≤ u a := fun a => by
    split_ifs
    · exact hu0 a
    · exact le_rfl
  have hnn : ∀ a, 0 ≤ (if a ∈ Finset.range (L + 1) then 0 else u a) := fun a => by
    split_ifs
    · exact le_rfl
    · exact hu0 a
  have hvs : Summable (fun a => if a ∈ Finset.range (L + 1) then 0 else u a) := Summable.of_nonneg_of_le hnn hle hu
  rw [← hvs.sum_add_tsum_nat_add (L + 1)]
  have h0 : ∑ i ∈ Finset.range (L + 1), (if i ∈ Finset.range (L + 1) then 0 else u i) = 0 :=
    Finset.sum_eq_zero fun i hi => ite_eq_left hi
  have h1 : ∀ i, (if i + (L + 1) ∈ Finset.range (L + 1) then 0 else u (i + (L + 1))) = u (L + 1 + i) := fun i => by
    rw [ite_eq_right (by simp; omega)]; congr 1; omega
  rw [h0, zero_add, tsum_congr h1]
  have hus : Summable (fun i => u (L + 1 + i)) :=
    ((summable_nat_add_iff (L + 1)).mpr hu).congr fun i => by rw [add_comm]
  rw [← hus.sum_add_tsum_nat_add (A - L)]
  congr 1
  exact tsum_congr fun n => by congr 1; omega

/-- the comparison step t_{a+1} ≤ q t_a for a ≥ A, t_a = (a + 1)² k_a(Ja), q = m2² kr -/
theorem t_step {A a : ℕ} {Ja : ℝ} (hJa : 0 < Ja) (hAa : A ≤ a) :
    (((a + 1 : ℕ) : ℝ) + 1) ^ 2 * kConc 4 (a + 1) Ja ≤
      (((A : ℝ) + 2) / ((A : ℝ) + 1) * (((A : ℝ) + 2) / ((A : ℝ) + 1)) * (Ja / (2 * (A : ℝ) + 3))) *
        (((a : ℝ) + 1) ^ 2 * kConc 4 a Ja) := by
  have hk0 := kConc_pos (N := 4) (by norm_num) a hJa
  have hk1 := kConc_pos (N := 4) (by norm_num) (a + 1) hJa
  have hr' : kConc 4 (a + 1) Ja ≤ kConc 4 a Ja * (Ja / (2 * (a : ℝ) + 3)) := by
    have := (div_le_iff₀ hk0).mp (G2Num.L5.ratio_le a hJa)
    linarith
  have hA : (A : ℝ) ≤ a := by exact_mod_cast hAa
  have hA0 : (0 : ℝ) ≤ A := by positivity
  have hm : (a : ℝ) + 2 ≤ ((A : ℝ) + 2) / ((A : ℝ) + 1) * ((a : ℝ) + 1) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith
  have hq : Ja / (2 * (a : ℝ) + 3) ≤ Ja / (2 * (A : ℝ) + 3) :=
    div_le_div_of_nonneg_left hJa.le (by positivity) (by linarith)
  push_cast
  have h1 : ((a : ℝ) + 1 + 1) ^ 2 ≤ (((A : ℝ) + 2) / ((A : ℝ) + 1)) ^ 2 * ((a : ℝ) + 1) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith [hm]) 2
  calc ((a : ℝ) + 1 + 1) ^ 2 * kConc 4 (a + 1) Ja
      ≤ ((((A : ℝ) + 2) / ((A : ℝ) + 1)) ^ 2 * ((a : ℝ) + 1) ^ 2) * (kConc 4 a Ja * (Ja / (2 * (A : ℝ) + 3))) :=
        mul_le_mul h1 (le_trans hr' (mul_le_mul_of_nonneg_left hq hk0.le)) hk1.le (by positivity)
    _ = _ := by ring

/-- the ratio of the derivative weights: ((a + 1)/Jl + 1) ≤ ((A + 1)/A) (a/Jl + 1) for a ≥ A ≥ 1 -/
theorem w_step {A a : ℕ} {Jl : ℝ} (hJl : 0 < Jl) (hA1 : 1 ≤ A) (hAa : A ≤ a) :
    ((a + 1 : ℕ) : ℝ) / Jl + 1 ≤ ((A : ℝ) + 1) / (A : ℝ) * ((a : ℝ) / Jl + 1) := by
  have hA : (1 : ℝ) ≤ A := by exact_mod_cast hA1
  have ha : (A : ℝ) ≤ a := by exact_mod_cast hAa
  have hA0 : (A : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hJl0 : Jl ≠ 0 := hJl.ne'
  have key : ((A : ℝ) + 1) / (A : ℝ) * ((a : ℝ) / Jl + 1) - (((a + 1 : ℕ) : ℝ) / Jl + 1) =
      ((a : ℝ) + Jl - A) / ((A : ℝ) * Jl) := by
    push_cast
    field_simp
    ring
  have hnn : 0 ≤ ((a : ℝ) + Jl - A) / ((A : ℝ) * Jl) := div_nonneg (by linarith) (mul_nonneg (Nat.cast_nonneg A) hJl.le)
  linarith

theorem ktail_le {J Ja : ℝ} (hJ : 0 < J) (hJJ : J ≤ Ja) (L A : ℕ) (hLA : L + 1 ≤ A) {qr : ℝ}
    (hqr : qr = ((A : ℝ) + 2) / ((A : ℝ) + 1) * (((A : ℝ) + 2) / ((A : ℝ) + 1)) * (Ja / (2 * (A : ℝ) + 3)))
    (hq1 : qr < 1) :
    ktail 4 J L ≤ ∑ i ∈ Finset.range (A - L), (((L + 1 + i : ℕ) : ℝ) + 1) ^ 2 * kConc 4 (L + 1 + i) Ja +
      ((A : ℝ) + 1) ^ 2 * kConc 4 A Ja * (qr / (1 - qr)) := by
  have hJa : 0 < Ja := lt_of_lt_of_le hJ hJJ
  have ht0 : ∀ a : ℕ, 0 ≤ ((a : ℝ) + 1) ^ 2 * kConc 4 a Ja :=
    fun a => mul_nonneg (by positivity) (kConc_nonneg' (N := 4) (by norm_num) a hJa.le)
  have hts : Summable (fun a : ℕ => ((a : ℝ) + 1) ^ 2 * kConc 4 a Ja) :=
    (summable_kConc_dConc (N := 4) (by norm_num) Ja).congr fun a => by
      rw [dConc_four, abs_of_nonneg (kConc_nonneg' (N := 4) (by norm_num) a hJa.le), mul_comm (kConc 4 a Ja)]
  have hle : ∀ a, (if a ∈ Finset.range (L + 1) then 0 else |kConc 4 a J| * dConc 4 a) ≤
      (if a ∈ Finset.range (L + 1) then 0 else ((a : ℝ) + 1) ^ 2 * kConc 4 a Ja) := fun a => by
    split_ifs
    · exact le_rfl
    · rw [dConc_four, abs_of_nonneg (kConc_nonneg' (N := 4) (by norm_num) a hJ.le), mul_comm (kConc 4 a J)]
      exact mul_le_mul_of_nonneg_left (kConc_mono (N := 4) (by norm_num) a hJ.le hJJ) (by positivity)
  have hnn : ∀ a, 0 ≤ (if a ∈ Finset.range (L + 1) then 0 else |kConc 4 a J| * dConc 4 a) := fun a => by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (abs_nonneg _) (dConc_pos_S1 (N := 4) (by norm_num) a).le
  have hus : Summable (fun a => if a ∈ Finset.range (L + 1) then 0 else ((a : ℝ) + 1) ^ 2 * kConc 4 a Ja) :=
    Summable.of_nonneg_of_le (fun a => by split_ifs; exacts [le_rfl, ht0 a])
      (fun a => by split_ifs; exacts [ht0 a, le_rfl]) hts
  have hgs := Summable.of_nonneg_of_le hnn hle hus
  have hgeo := geom_tail_le (f := fun a : ℕ => ((a : ℝ) + 1) ^ 2 * kConc 4 a Ja) A ht0 (by rw [hqr]; exact mul_nonneg (by positivity) (div_nonneg hJa.le (by positivity))) hq1
    (fun a ha => by rw [hqr]; exact t_step hJa ha)
  unfold ktail
  calc ∑' a, (if a ∈ Finset.range (L + 1) then 0 else |kConc 4 a J| * dConc 4 a)
      ≤ ∑' a, (if a ∈ Finset.range (L + 1) then 0 else ((a : ℝ) + 1) ^ 2 * kConc 4 a Ja) :=
        Summable.tsum_le_tsum hle hgs hus
    _ = ∑ i ∈ Finset.range (A - L), (((L + 1 + i : ℕ) : ℝ) + 1) ^ 2 * kConc 4 (L + 1 + i) Ja +
          ∑' n, (((A + 1 + n : ℕ) : ℝ) + 1) ^ 2 * kConc 4 (A + 1 + n) Ja :=
        tsum_tail_split (u := fun a : ℕ => ((a : ℝ) + 1) ^ 2 * kConc 4 a Ja) hts ht0 L A hLA
    _ ≤ _ := add_le_add le_rfl hgeo

theorem dktail_le {J Ja Jl : ℝ} (hJl : 0 < Jl) (hJ1 : Jl ≤ J) (hJJ : J ≤ Ja) (L A : ℕ) (hLA : L + 1 ≤ A) {qr : ℝ}
    (hqr : qr = ((A : ℝ) + 2) / ((A : ℝ) + 1) * (((A : ℝ) + 2) / ((A : ℝ) + 1)) * (Ja / (2 * (A : ℝ) + 3)) *
      (((A : ℝ) + 1) / (A : ℝ)))
    (hq1 : qr < 1) :
    dktail 4 J L ≤ ∑ i ∈ Finset.range (A - L),
        (((L + 1 + i : ℕ) : ℝ) + 1) ^ 2 * kConc 4 (L + 1 + i) Ja * (((L + 1 + i : ℕ) : ℝ) / Jl + 1) +
      ((A : ℝ) + 1) ^ 2 * kConc 4 A Ja * ((A : ℝ) / Jl + 1) * (qr / (1 - qr)) := by
  have hJ : 0 < J := lt_of_lt_of_le hJl hJ1
  have hJa : 0 < Ja := lt_of_lt_of_le hJ hJJ
  have hA1 : 1 ≤ A := by omega
  have ht0 : ∀ a : ℕ, 0 ≤ ((a : ℝ) + 1) ^ 2 * kConc 4 a Ja * ((a : ℝ) / Jl + 1) :=
    fun a => mul_nonneg (mul_nonneg (by positivity) (kConc_nonneg' (N := 4) (by norm_num) a hJa.le)) (by have := div_nonneg (Nat.cast_nonneg a) hJl.le; linarith)
  have hts : Summable (fun a : ℕ => ((a : ℝ) + 1) ^ 2 * kConc 4 a Ja * ((a : ℝ) / Jl + 1)) := by
    have h2 := summable_scale_kConc_dConc (N := 4) (by norm_num) 1 hJa.le
    refine Summable.of_nonneg_of_le ht0 (fun a => ?_) (h2.mul_left (1 / Jl + 1))
    rw [dConc_four]
    have hk := kConc_nonneg' (N := 4) (by norm_num) a hJa.le
    have h2a : (a : ℝ) + 1 ≤ (2 : ℝ) ^ (1 * a) := by
      rw [one_mul]; have h := (Nat.lt_two_pow_self : a < 2 ^ a); exact_mod_cast h
    have hw : (a : ℝ) / Jl + 1 ≤ (1 / Jl + 1) * ((a : ℝ) + 1) := by
      have : (a : ℝ) / Jl + 1 = (1 / Jl) * (a : ℝ) + 1 := by ring
      rw [this]; nlinarith [one_div_pos.mpr hJl, (Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
    calc ((a : ℝ) + 1) ^ 2 * kConc 4 a Ja * ((a : ℝ) / Jl + 1)
        ≤ ((a : ℝ) + 1) ^ 2 * kConc 4 a Ja * ((1 / Jl + 1) * ((a : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hw (mul_nonneg (by positivity) hk)
      _ = (1 / Jl + 1) * (((a : ℝ) + 1) * kConc 4 a Ja * ((a : ℝ) + 1) ^ 2) := by ring
      _ ≤ (1 / Jl + 1) * ((2 : ℝ) ^ (1 * a) * kConc 4 a Ja * ((a : ℝ) + 1) ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (add_pos (one_div_pos.mpr hJl) one_pos).le
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2a hk) (by positivity)
  have hle : ∀ a, (if a ∈ Finset.range (L + 1) then 0 else |deriv (kConc 4 a) J| * dConc 4 a) ≤
      (if a ∈ Finset.range (L + 1) then 0 else ((a : ℝ) + 1) ^ 2 * kConc 4 a Ja * ((a : ℝ) / Jl + 1)) := fun a => by
    split_ifs
    · exact le_rfl
    · obtain ⟨d0, d1⟩ := deriv_kConc_bound (N := 4) (by norm_num) a hJ
      rw [dConc_four, abs_of_nonneg d0]
      have hk := kConc_nonneg' (N := 4) (by norm_num) a hJ.le
      have hkm := kConc_mono (N := 4) (by norm_num) a hJ.le hJJ
      have hw : (a : ℝ) / J + 1 ≤ (a : ℝ) / Jl + 1 := by
        have := div_le_div_of_nonneg_left (Nat.cast_nonneg a : (0 : ℝ) ≤ a) hJl hJ1
        linarith
      calc deriv (kConc 4 a) J * ((a : ℝ) + 1) ^ 2 ≤ ((a : ℝ) / J + 1) * kConc 4 a J * ((a : ℝ) + 1) ^ 2 :=
            mul_le_mul_of_nonneg_right d1 (by positivity)
        _ ≤ ((a : ℝ) / Jl + 1) * kConc 4 a Ja * ((a : ℝ) + 1) ^ 2 := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul hw hkm hk (by have := div_nonneg (Nat.cast_nonneg a) hJl.le; linarith)
        _ = ((a : ℝ) + 1) ^ 2 * kConc 4 a Ja * ((a : ℝ) / Jl + 1) := by ring
  have hnn : ∀ a, 0 ≤ (if a ∈ Finset.range (L + 1) then 0 else |deriv (kConc 4 a) J| * dConc 4 a) := fun a => by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (abs_nonneg _) (dConc_pos_S1 (N := 4) (by norm_num) a).le
  have hus : Summable
      (fun a => if a ∈ Finset.range (L + 1) then 0 else ((a : ℝ) + 1) ^ 2 * kConc 4 a Ja * ((a : ℝ) / Jl + 1)) :=
    Summable.of_nonneg_of_le (fun a => by split_ifs; exacts [le_rfl, ht0 a])
      (fun a => by split_ifs; exacts [ht0 a, le_rfl]) hts
  have hgs := Summable.of_nonneg_of_le hnn hle hus
  have hq0 : 0 ≤ qr := by rw [hqr]; exact mul_nonneg (mul_nonneg (by positivity) (div_nonneg hJa.le (by positivity))) (by positivity)
  have hgeo := geom_tail_le (f := fun a : ℕ => ((a : ℝ) + 1) ^ 2 * kConc 4 a Ja * ((a : ℝ) / Jl + 1)) A ht0 hq0 hq1
    (fun a ha => by
      have h1 := t_step (A := A) (a := a) hJa ha
      have h2 := w_step (A := A) (a := a) hJl hA1 ha
      have p1 : 0 ≤ (((a + 1 : ℕ) : ℝ) / Jl + 1) := by have := div_nonneg (Nat.cast_nonneg (a + 1)) hJl.le; linarith
      rw [hqr]
      calc (((a + 1 : ℕ) : ℝ) + 1) ^ 2 * kConc 4 (a + 1) Ja * (((a + 1 : ℕ) : ℝ) / Jl + 1)
          ≤ ((((A : ℝ) + 2) / ((A : ℝ) + 1) * (((A : ℝ) + 2) / ((A : ℝ) + 1)) * (Ja / (2 * (A : ℝ) + 3))) *
              (((a : ℝ) + 1) ^ 2 * kConc 4 a Ja)) * ((((A : ℝ) + 1) / (A : ℝ)) * ((a : ℝ) / Jl + 1)) :=
            mul_le_mul h1 h2 p1 (mul_nonneg (mul_nonneg (by positivity) (div_nonneg hJa.le (by positivity))) (mul_nonneg (by positivity) (kConc_nonneg' (N := 4) (by norm_num) a hJa.le)))
        _ = _ := by ring)
  unfold dktail
  calc ∑' a, (if a ∈ Finset.range (L + 1) then 0 else |deriv (kConc 4 a) J| * dConc 4 a)
      ≤ ∑' a, (if a ∈ Finset.range (L + 1) then 0 else ((a : ℝ) + 1) ^ 2 * kConc 4 a Ja * ((a : ℝ) / Jl + 1)) :=
        Summable.tsum_le_tsum hle hgs hus
    _ = _ := tsum_tail_split (u := fun a : ℕ => ((a : ℝ) + 1) ^ 2 * kConc 4 a Ja * ((a : ℝ) / Jl + 1)) hts ht0 L A hLA
    _ ≤ _ := add_le_add le_rfl hgeo

/-! ### the core's vertical tails (truncConstsOp's lets, verbatim) -/

def tlS (cf : Cfg) (wf : ℕ → SI) : Array SI := (Array.range (cf.AE - cf.LL)).map (fun i => wf (cf.LL + 1 + i))
def sqS (a : ℕ) : SI := SI.ofInt ((a + 1) * (a + 1))
def krS (cf : Cfg) (Ja : SI) : SI := Ja / SI.ofInt (2 * cf.AE + 3)
def m2S (cf : Cfg) : SI := SI.ofInt (cf.AE + 2) / SI.ofInt (cf.AE + 1)
def rq1S (cf : Cfg) : SI := SI.ofInt (cf.AE + 1) / SI.ofInt cf.AE
def tailS (cf : Cfg) (ks : Array SI) (Ja : SI) : SI × Bool :=
  gtail (tlS cf (fun a => sqS a * ks[a]!)) (m2S cf * m2S cf * krS cf Ja)
def tail1S (cf : Cfg) (ks : Array SI) (Ja Jl : SI) : SI × Bool :=
  gtail (tlS cf (fun a => sqS a * ks[a]! * (SI.ofInt a / Jl + SI.one))) (m2S cf * m2S cf * krS cf Ja * rq1S cf)

theorem tc_epsVS (cf : Cfg) (ks : Array SI) (BI : BTab) (Ja Jl : SI) :
    (truncConstsOp cf ks BI Ja Jl).epsV =
      (ks[0]! * ks[0]! * ks[0]! * (tailS cf ks Ja).1 * (SI.smulN 2 (expI Ja) + (tailS cf ks Ja).1)).hi := rfl

theorem tc_dTXS (cf : Cfg) (ks : Array SI) (BI : BTab) (Ja Jl : SI) :
    (truncConstsOp cf ks BI Ja Jl).dTX =
      (ks[0]! * ks[0]! * ks[0]! * ((tailS cf ks Ja).1 * (SI.smulN 2 (expI Ja) + (tailS cf ks Ja).1) +
        ((tail1S cf ks Ja Jl).1 * (expI Ja + (tailS cf ks Ja).1) + expI Ja * (tailS cf ks Ja).1))).hi := rfl

theorem tc_dTXYS (cf : Cfg) (ks : Array SI) (BI : BTab) (Ja Jl : SI) :
    (truncConstsOp cf ks BI Ja Jl).dTXY =
      (ks[0]! * ks[0]! * ks[0]! * ((tailS cf ks Ja).1 * (SI.smulN 2 (expI Ja) + (tailS cf ks Ja).1) +
        ((tail1S cf ks Ja Jl).1 * (expI Ja + (tail1S cf ks Ja Jl).1) + expI Ja * (tail1S cf ks Ja Jl).1))).hi := rfl

/-- the boundary-vector sums of truncConstsOp (its lets, verbatim) -/
def k3S (ks : Array SI) (l : ℕ) : SI := SI.smulN ((l + 1 : Nat) : Int) (ks[l]! * ks[l]! * ks[l]!)
def k1S (ks : Array SI) (l : ℕ) : SI := SI.smulN ((l + 1 : Nat) : Int) ks[l]!
def rrS (Jl : SI) (l : ℕ) : SI := (SI.ofInt l / Jl + SI.one) * (SI.ofInt l / Jl + SI.one)
def rqS (cf : Cfg) : SI := rq1S cf * rq1S cf
def sumsS (cf : Cfg) (wf : ℕ → SI) (q : SI) : (SI × SI) × Bool :=
  (((Array.range (cf.LL + 1)).foldl (fun acc l => acc + wf l) SI.zero, (gtail (tlS cf wf) q).1), (gtail (tlS cf wf) q).2)

/-! ### enclosures of the core's tails -/

theorem mem_zeroS : SI.zero.Mem 0 := by
  unfold SI.Mem SI.zero; simp

theorem mem_oneS : SI.one.Mem 1 := by
  have := SI.mem_ofInt 1; simpa [SI.one] using this

theorem mem_foldl_addS (F : ℕ → SI) (f : ℕ → ℝ) (n : ℕ) (hF : ∀ i < n, (F i).Mem (f i)) :
    (((Array.range n).map F).foldl (· + ·) SI.zero).Mem (∑ i ∈ Finset.range n, f i) := by
  rw [Array.foldl_map, ← Array.foldl_toList, Array.toList_range]
  induction n with
  | zero => simpa using mem_zeroS
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, Finset.sum_range_succ]
    simp only [List.foldl_cons, List.foldl_nil]
    exact SI.mem_add (ih fun i hi => hF i (by omega)) (hF n (by omega))

theorem mem_gtailS {n : ℕ} (hn : 0 < n) (F : ℕ → SI) (f : ℕ → ℝ) (hF : ∀ i < n, (F i).Mem (f i)) {q : SI} {qr : ℝ}
    (hq : q.Mem qr) (hq1 : q.hi < SQ) :
    (gtail ((Array.range n).map F) q).1.Mem (∑ i ∈ Finset.range n, f i + f (n - 1) * (qr / (1 - qr))) := by
  have hlast : ((Array.range n).map F)[((Array.range n).map F).size - 1]! = F (n - 1) := by
    have hs : ((Array.range n).map F).size = n := by simp
    rw [hs, getElem!_amap _ _ (by simp; omega)]
    have h3 : n - 1 < n := by omega
    simp [h3]
  have hpos : 0 < (SI.one - q).lo := by
    show 0 < (1 : ℤ) * SQ - q.hi
    omega
  have hdiv := SI.mem_div (SI.mem_mul (hF (n - 1) (by omega)) hq) (SI.mem_sub mem_oneS hq) (Or.inl hpos)
  have e : f (n - 1) * qr / (1 - qr) = f (n - 1) * (qr / (1 - qr)) := by ring
  rw [e] at hdiv
  show (((Array.range n).map F).foldl (· + ·) SI.zero +
      ((Array.range n).map F)[((Array.range n).map F).size - 1]! * q / (SI.one - q)).Mem _
  rw [hlast]
  exact SI.mem_add (mem_foldl_addS F f n hF) hdiv

end G2Num.L5S
