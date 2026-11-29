/-
G2S4a.Theta4 (Phase 2b): Θ at N = 4. d_ℓ = (ℓ+1)² and C̃_ℓ = U_ℓ/(ℓ+1), so Π_ℓ(x, y) = (ℓ+1) U_ℓ(x·y); the Chebyshev product
formula U_{n+d} U_n = Σ_{j ≤ n} U_{d+2j}; ∫ U_a(w·w') U_c(w·w') dω(w') = δ_{ac}. Hence
Θ(t, h, b) = (t+1)(h+1)(b+1) on admissible triples (t+h+b even, triangle inequalities) and 0 otherwise, and
Θ ≤ (t+1)(h+1)(b+1) always (certint6 op-mode Qb, "dropping admissibility").
-/
import G2S4a.Trunc6

noncomputable section
open MeasureTheory Filter Topology Set

namespace G2S4a

open G2Kernel

/-- the Chebyshev polynomials of the second kind -/
def Ucheb : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, t => 2 * t
  | n + 2, t => 2 * t * Ucheb (n + 1) t - Ucheb n t

theorem Ucheb_zero (t : ℝ) : Ucheb 0 t = 1 := rfl
theorem Ucheb_one (t : ℝ) : Ucheb 1 t = 2 * t := rfl
theorem Ucheb_succ_succ (n : ℕ) (t : ℝ) : Ucheb (n + 2) t = 2 * t * Ucheb (n + 1) t - Ucheb n t := rfl

theorem continuous_Ucheb : ∀ n : ℕ, Continuous (Ucheb n)
  | 0 => continuous_const
  | 1 => continuous_const.mul continuous_id
  | n + 2 => ((continuous_const.mul continuous_id).mul (continuous_Ucheb (n + 1))).sub (continuous_Ucheb n)

/-- d_ℓ = (ℓ+1)² at N = 4 -/
theorem dConc_four (l : ℕ) : dConc 4 l = ((l : ℝ) + 1) ^ 2 := by
  induction l with
  | zero => rw [dConc_zero]; norm_num
  | succ a ih =>
    have h := dConc_R1 (N := 4) (by norm_num) a
    rw [ih] at h
    push_cast at h ⊢
    have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    have hpos : (0 : ℝ) < ((a : ℝ) + 1) * (2 * (a : ℝ) + 4 - 2) := by nlinarith
    apply mul_left_cancel₀ hpos.ne'
    linear_combination (-1 : ℝ) * h

/-- C̃_ℓ = U_ℓ/(ℓ+1) at N = 4 -/
theorem CConc_four (l : ℕ) (t : ℝ) : ((l : ℝ) + 1) * CConc 4 l t = Ucheb l t := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    rcases l with _ | _ | n
    · norm_num [CConc, Ucheb]
    · norm_num [CConc, Ucheb]
    · show (((n + 2 : ℕ) : ℝ) + 1) * CConc 4 (n + 2) t = Ucheb (n + 2) t
      have h1 := ih (n + 1) (by omega)
      have h0 := ih n (by omega)
      have hrec : CConc 4 (n + 2) t = ((2 * ((n : ℝ) + 1) + (((4 : ℕ) : ℝ) - 2)) * t * CConc 4 (n + 1) t -
          ((n : ℝ) + 1) * CConc 4 n t) / (((n : ℝ) + 1) + (((4 : ℕ) : ℝ) - 2)) := rfl
      have hd : ((n : ℝ) + 1) + (((4 : ℕ) : ℝ) - 2) ≠ 0 := by
        have h0' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have : (0 : ℝ) < ((n : ℝ) + 1) + (((4 : ℕ) : ℝ) - 2) := by push_cast; linarith
        exact this.ne'
      rw [hrec, Ucheb_succ_succ, ← h1, ← h0, mul_div_assoc', div_eq_iff hd]
      push_cast
      ring

/-- Π_ℓ(x, y) = (ℓ+1) U_ℓ(x·y) at N = 4 -/
theorem zonal_four (l : ℕ) (x y : Sph 4) : zonal 4 l x y = ((l : ℝ) + 1) * Ucheb l (dot x y) := by
  rw [zonal, dConc_four, ← CConc_four]
  ring

/-- the Chebyshev product formula U_{n+d} U_n = Σ_{j ≤ n} U_{d+2j} -/
theorem Ucheb_mul (t : ℝ) : ∀ n d : ℕ,
    Ucheb (n + d) t * Ucheb n t = ∑ j ∈ Finset.range (n + 1), Ucheb (d + 2 * j) t := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro d
    rcases n with _ | _ | n
    · show Ucheb (0 + d) t * Ucheb 0 t = ∑ j ∈ Finset.range 1, Ucheb (d + 2 * j) t
      simp [Ucheb_zero]
    · show Ucheb (1 + d) t * Ucheb 1 t = ∑ j ∈ Finset.range 2, Ucheb (d + 2 * j) t
      have F : ∑ j ∈ Finset.range 2, Ucheb (d + 2 * j) t = Ucheb (d + 2 * 0) t + Ucheb (d + 2 * 1) t := by
        simp [Finset.sum_range_succ]
      have h2 : Ucheb (d + 2 * 1) t = 2 * t * Ucheb (d + 1) t - Ucheb d t := Ucheb_succ_succ d t
      have h0 : Ucheb (d + 2 * 0) t = Ucheb d t := rfl
      have h1d : Ucheb (1 + d) t = Ucheb (d + 1) t := by rw [Nat.add_comm 1 d]
      rw [F, h2, h0, h1d, Ucheb_one]
      ring
    · show Ucheb (n + 2 + d) t * Ucheb (n + 2) t = ∑ j ∈ Finset.range (n + 3), Ucheb (d + 2 * j) t
      have IH1 : Ucheb (n + 2 + d) t * Ucheb (n + 1) t = ∑ j ∈ Finset.range (n + 2), Ucheb (d + 1 + 2 * j) t := by
        have := ih (n + 1) (by omega) (d + 1)
        rw [show n + 1 + (d + 1) = n + 2 + d by ring] at this
        exact this
      have IH0 : Ucheb (n + 2 + d) t * Ucheb n t = ∑ j ∈ Finset.range (n + 1), Ucheb (d + 2 + 2 * j) t := by
        have := ih n (by omega) (d + 2)
        rw [show n + (d + 2) = n + 2 + d by ring] at this
        exact this
      have F1 : 2 * t * ∑ j ∈ Finset.range (n + 2), Ucheb (d + 1 + 2 * j) t =
          ∑ j ∈ Finset.range (n + 2), Ucheb (d + 2 + 2 * j) t + ∑ j ∈ Finset.range (n + 2), Ucheb (d + 2 * j) t := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have := Ucheb_succ_succ (d + 2 * j) t
        rw [show d + 2 * j + 2 = d + 2 + 2 * j by ring, show d + 2 * j + 1 = d + 1 + 2 * j by ring] at this
        linarith
      have F2 : ∑ j ∈ Finset.range (n + 2), Ucheb (d + 2 + 2 * j) t =
          ∑ j ∈ Finset.range (n + 1), Ucheb (d + 2 + 2 * j) t + Ucheb (d + 2 + 2 * (n + 1)) t :=
        Finset.sum_range_succ _ _
      have F3 : ∑ j ∈ Finset.range (n + 3), Ucheb (d + 2 * j) t =
          ∑ j ∈ Finset.range (n + 2), Ucheb (d + 2 * j) t + Ucheb (d + 2 * (n + 2)) t :=
        Finset.sum_range_succ _ _
      have F4 : Ucheb (d + 2 + 2 * (n + 1)) t = Ucheb (d + 2 * (n + 2)) t := by
        rw [show d + 2 + 2 * (n + 1) = d + 2 * (n + 2) by ring]
      have hU := Ucheb_succ_succ n t
      linear_combination (Ucheb (n + 2 + d) t) * hU + 2 * t * IH1 - IH0 + F1 + F2 + F4 - F3

/-- ∫ U_a(w·w') U_c(w·w') dω(w') = δ_{ac} at N = 4 -/
theorem Ucheb_orth (a c : ℕ) (w : Sph 4) :
    ∫ w', Ucheb a (dot w w') * Ucheb c (dot w w') ∂(omega 4) = if a = c then 1 else 0 := by
  have h := zonal_int_orth (N := 4) (by norm_num) a c w
  simp only [zonal_four, dConc_four] at h
  have e : ∀ w' : Sph 4, ((a : ℝ) + 1) * Ucheb a (dot w w') * (((c : ℝ) + 1) * Ucheb c (dot w w')) =
      ((a : ℝ) + 1) * ((c : ℝ) + 1) * (Ucheb a (dot w w') * Ucheb c (dot w w')) := fun w' => by ring
  simp only [e, integral_const_mul] at h
  have hpos : ((a : ℝ) + 1) * ((c : ℝ) + 1) ≠ 0 := by positivity
  split_ifs at h ⊢ with hac
  · subst hac
    exact mul_left_cancel₀ hpos (by rw [h]; ring)
  · exact (mul_eq_zero.mp h).resolve_left hpos

/-- admissible label triples: t + h + b even and the triangle inequalities -/
def adm (t h b : ℕ) : Prop := Even (t + h + b) ∧ t ≤ h + b ∧ h ≤ t + b ∧ b ≤ t + h

instance (t h b : ℕ) : Decidable (adm t h b) := by unfold adm; infer_instance

theorem adm_symm (t h b : ℕ) : adm t h b ↔ adm b h t := by
  unfold adm
  simp only [Nat.even_iff]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> exact ⟨by omega, by omega, by omega, by omega⟩

theorem sum_ite_adm (n d h : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (if h = d + 2 * j then (1 : ℝ) else 0) = if adm (n + d) h n then 1 else 0 := by
  by_cases ha : adm (n + d) h n
  · rw [if_pos ha]
    obtain ⟨hev, h1, h2, h3⟩ := ha
    have hp := Nat.even_iff.mp hev
    obtain ⟨j₀, hj₀⟩ : ∃ j₀, h = d + 2 * j₀ := ⟨(h - d) / 2, by omega⟩
    have hj₀n : j₀ ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single j₀]
    · rw [if_pos hj₀]
    · intro j _ hj
      rw [if_neg]
      omega
    · intro hj
      exact absurd hj₀n hj
  · rw [if_neg ha]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [if_neg]
    intro hh
    apply ha
    have hj' := Finset.mem_range.mp hj
    exact ⟨Nat.even_iff.mpr (by omega), by omega, by omega, by omega⟩

theorem inner_four (n d h : ℕ) (w : Sph 4) :
    ∫ w', zonal 4 (n + d) w w' * zonal 4 h w w' * zonal 4 n w w' ∂(omega 4) =
      (((n + d : ℕ) : ℝ) + 1) * ((h : ℝ) + 1) * ((n : ℝ) + 1) *
        ∑ j ∈ Finset.range (n + 1), (if h = d + 2 * j then (1 : ℝ) else 0) := by
  have e : ∀ w', zonal 4 (n + d) w w' * zonal 4 h w w' * zonal 4 n w w' =
      (((n + d : ℕ) : ℝ) + 1) * ((h : ℝ) + 1) * ((n : ℝ) + 1) *
        ∑ j ∈ Finset.range (n + 1), Ucheb h (dot w w') * Ucheb (d + 2 * j) (dot w w') := by
    intro w'
    rw [zonal_four, zonal_four, zonal_four, ← Finset.mul_sum, ← Ucheb_mul]
    ring
  simp only [e]
  rw [integral_const_mul, integral_finset_sum]
  · congr 1
    exact Finset.sum_congr rfl fun j _ => Ucheb_orth h (d + 2 * j) w
  · intro j _
    exact integrable_of_continuous_compact _
      (((continuous_Ucheb h).comp (continuous_dot_right w)).mul
        ((continuous_Ucheb _).comp (continuous_dot_right w)))

theorem inner_four_adm (t h b : ℕ) (w : Sph 4) :
    ∫ w', zonal 4 t w w' * zonal 4 h w w' * zonal 4 b w w' ∂(omega 4) =
      if adm t h b then ((t + 1) * (h + 1) * (b + 1) : ℝ) else 0 := by
  rcases le_total b t with hbt | htb
  · obtain ⟨d, rfl⟩ : ∃ d, t = b + d := ⟨t - b, by omega⟩
    rw [inner_four b d h w, sum_ite_adm]
    split_ifs
    · ring
    · ring
  · obtain ⟨d, rfl⟩ : ∃ d, b = t + d := ⟨b - t, by omega⟩
    have e : ∀ w', zonal 4 t w w' * zonal 4 h w w' * zonal 4 (t + d) w w' =
        zonal 4 (t + d) w w' * zonal 4 h w w' * zonal 4 t w w' := fun w' => by ring
    simp only [e]
    rw [inner_four t d h w, sum_ite_adm]
    by_cases ha : adm t h (t + d)
    · rw [if_pos ((adm_symm t h (t + d)).mp ha), if_pos ha]
      push_cast
      ring
    · rw [if_neg (fun h' => ha ((adm_symm t h (t + d)).mpr h')), if_neg ha]
      ring

/-- ★ Θ at N = 4: (t+1)(h+1)(b+1) on admissible triples, 0 otherwise (INTERFACE v2 section 6b) -/
theorem Theta_N4 (t h b : ℕ) :
    Theta 4 ![t, h, b] = if adm t h b then ((t + 1) * (h + 1) * (b + 1) : ℝ) else 0 := by
  have := omega_isProbabilityMeasure 4 (by norm_num)
  rw [Theta_eq_net (by norm_num)]
  have e : ∀ w : Sph 4, ∫ w', zonal 4 (![t, h, b] 0) w w' * zonal 4 (![t, h, b] 1) w w' *
      zonal 4 (![t, h, b] 2) w w' ∂(omega 4) = if adm t h b then ((t + 1) * (h + 1) * (b + 1) : ℝ) else 0 :=
    fun w => inner_four_adm t h b w
  simp only [e]
  simp

/-- ★ Θ ≤ (t+1)(h+1)(b+1) at N = 4 (certint6 op-mode Qb, RQb: "dropping admissibility") -/
theorem Theta_N4_le (t h b : ℕ) : Theta 4 ![t, h, b] ≤ ((t + 1) * (h + 1) * (b + 1) : ℝ) := by
  rw [Theta_N4]
  split_ifs
  · exact le_rfl
  · positivity

end G2S4a
