/-
G2NumX.N3Qb (L5.4 for core 5c, model 3 = o3cert6, Qb): `Qb3_holds`. At N = 3 the boundary term is
k_t³ k_h k_bb³ Θ(t, h, bb), Θ = (2t+1)(2h+1)(2bb+1) (t h bb; 0 0 0)² (the authors Theta_N3). Inside the cube [0, ME]³ it is at
most the core's b2/2^Q (three0SqQ_spec of G2Num.SixJ2 and a ceiling quotient). Outside, one generic bound, `outside_le`
(Σ_h Θ(t, h, bb) ≤ (2t+1)(2bb+1) sum_Theta_le, on every finite box; the h-weight is ≤ W0, and ≤ W1 beyond ME), gives
k_0 F_t (2 F_lo + F_t) + k_{ME+1} F_lo² with F = Σ (2l+1) k_l³ at J0 + h, its tail by sumsx_bound with the ratio
(2A+3)/(2A+1) (J/(2A+2))³ at A = AEX.
-/
import G2NumX.N3Trunc
import G2Num.L5QbI
import G2Num.SixJ2
import G2S4a.Char3
import G2S4a.ThetaSum
import G2Num.L5CTb3

set_option autoImplicit false
set_option exponentiation.threshold 1024

noncomputable section

namespace G2Num.L5

open G2S4a G2Kernel G2Num.PilotF5c

/-! ### one generic bound outside the cube [0, ME]³ -/

theorem box_sum_eq (f : (Fin 3 → ℕ) → ℝ) (M : ℕ) : ∑ s ∈ G2S4a.box M, f s =
    ∑ t ∈ Finset.range (M + 1), ∑ h ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1), f ![t, h, b] := by
  have h : HasSum (fun s : Fin 3 → ℕ => if s 0 ≤ M ∧ s 1 ≤ M ∧ s 2 ≤ M then f s else 0)
      (∑ s ∈ G2S4a.box M, (if s 0 ≤ M ∧ s 1 ≤ M ∧ s 2 ≤ M then f s else 0)) :=
    hasSum_sum_of_ne_finset_zero (fun s hs => ite_eq_right (fun h => hs ((mem_box_iff M s).mpr h)))
  have e : ∑ s ∈ G2S4a.box M, (if s 0 ≤ M ∧ s 1 ≤ M ∧ s 2 ≤ M then f s else 0) = ∑ s ∈ G2S4a.box M, f s :=
    Finset.sum_congr rfl (fun s hs => ite_eq_left ((mem_box_iff M s).mp hs))
  rw [e] at h
  exact h.unique (hasSum_cube f M)

/-- f vanishes on the cube and is at most a(t) w(h) c(bb) Θ; w ≤ W0, and w ≤ W1 beyond ME; AD = (2l+1) a, CD = (2l+1) c are
summable with tails at most AT, CT. Then Σ f ≤ W0 ((AD_lo + AT)(CD_lo + CT) - AD_lo CD_lo) + W1 AD_lo CD_lo. -/
theorem outside_le {f : (Fin 3 → ℕ) → ℝ} {Aout : ℝ} (hf : HasSum f Aout) (hf0 : ∀ s, 0 ≤ f s) {ME : ℕ}
    {a w c AD CD : ℕ → ℝ} {W0 W1 AT CT : ℝ} (ha : ∀ l, 0 ≤ a l) (hc : ∀ l, 0 ≤ c l) (hW0 : 0 ≤ W0) (hW1 : 0 ≤ W1)
    (hAD : ∀ l : ℕ, (2 * (l : ℝ) + 1) * a l = AD l) (hCD : ∀ l : ℕ, (2 * (l : ℝ) + 1) * c l = CD l)
    (hcube : ∀ s : Fin 3 → ℕ, s 0 ≤ ME → s 1 ≤ ME → s 2 ≤ ME → f s = 0)
    (hpt : ∀ s : Fin 3 → ℕ, f s ≤ a (s 0) * w (s 1) * c (s 2) * Theta 3 s)
    (hw0 : ∀ h, w h ≤ W0) (hw1 : ∀ h, ME < h → w h ≤ W1) (hsa : Summable AD) (hsc : Summable CD)
    (hAT : ∑' n, AD (ME + 1 + n) ≤ AT) (hCT : ∑' n, CD (ME + 1 + n) ≤ CT) :
    Aout ≤ W0 * ((lowS AD ME + AT) * (lowS CD ME + CT) - lowS AD ME * lowS CD ME) + W1 * (lowS AD ME * lowS CD ME) := by
  have hAD0 : ∀ l, 0 ≤ AD l := fun l => by rw [← hAD l]; exact mul_nonneg (by positivity) (ha l)
  have hCD0 : ∀ l, 0 ≤ CD l := fun l => by rw [← hCD l]; exact mul_nonneg (by positivity) (hc l)
  -- the h-sums at fixed (t, bb)
  have hslice : ∀ M t b : ℕ, ∑ h ∈ Finset.range (M + 1), f ![t, h, b] ≤
      W0 * (AD t * CD b) + (W1 - W0) * (lowI AD ME t * lowI CD ME b) := by
    intro M t b
    have key : ∀ W : ℝ, 0 ≤ W → (∀ h, f ![t, h, b] ≤ W * (a t * c b) * Theta 3 ![t, h, b]) →
        ∑ h ∈ Finset.range (M + 1), f ![t, h, b] ≤ W * (AD t * CD b) := by
      intro W hW hpw
      calc ∑ h ∈ Finset.range (M + 1), f ![t, h, b]
          ≤ ∑ h ∈ Finset.range (M + 1), W * (a t * c b) * Theta 3 ![t, h, b] := Finset.sum_le_sum (fun h _ => hpw h)
        _ = W * (a t * c b) * ∑ h ∈ Finset.range (M + 1), Theta 3 ![t, h, b] := by rw [Finset.mul_sum]
        _ ≤ W * (a t * c b) * (dConc 3 t * dConc 3 b) :=
          mul_le_mul_of_nonneg_left (sum_Theta_le (N := 3) (by norm_num) t b _) (mul_nonneg hW (mul_nonneg (ha t) (hc b)))
        _ = W * (AD t * CD b) := by rw [dConc_three, dConc_three, ← hAD t, ← hCD b]; ring
    by_cases hc3 : t ≤ ME ∧ b ≤ ME
    · have e : W0 * (AD t * CD b) + (W1 - W0) * (lowI AD ME t * lowI CD ME b) = W1 * (AD t * CD b) := by
        unfold lowI; rw [ite_eq_left hc3.1, ite_eq_left hc3.2]; ring
      rw [e]
      refine key W1 hW1 (fun h => ?_)
      have hT := Theta_nonneg (N := 3) ![t, h, b]
      by_cases hh : h ≤ ME
      · rw [hcube ![t, h, b] hc3.1 hh hc3.2]; exact mul_nonneg (mul_nonneg hW1 (mul_nonneg (ha t) (hc b))) hT
      · calc f ![t, h, b] ≤ a t * w h * c b * Theta 3 ![t, h, b] := hpt ![t, h, b]
          _ = w h * (a t * c b) * Theta 3 ![t, h, b] := by ring
          _ ≤ W1 * (a t * c b) * Theta 3 ![t, h, b] :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hw1 h (by omega)) (mul_nonneg (ha t) (hc b))) hT
    · have e : W0 * (AD t * CD b) + (W1 - W0) * (lowI AD ME t * lowI CD ME b) = W0 * (AD t * CD b) := by
        have e0 : lowI AD ME t * lowI CD ME b = 0 := by
          unfold lowI
          by_cases ht : t ≤ ME
          · rw [ite_eq_left ht, ite_eq_right (fun hb => hc3 ⟨ht, hb⟩), mul_zero]
          · rw [ite_eq_right ht, zero_mul]
        rw [e0]; ring
      rw [e]
      refine key W0 hW0 (fun h => ?_)
      have hT := Theta_nonneg (N := 3) ![t, h, b]
      calc f ![t, h, b] ≤ a t * w h * c b * Theta 3 ![t, h, b] := hpt ![t, h, b]
        _ = w h * (a t * c b) * Theta 3 ![t, h, b] := by ring
        _ ≤ W0 * (a t * c b) * Theta 3 ![t, h, b] :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hw0 h) (mul_nonneg (ha t) (hc b))) hT
  have hlowsum : ∀ (X : ℕ → ℝ) (M : ℕ), ME ≤ M → ∑ t ∈ Finset.range (M + 1), lowI X ME t = lowS X ME := by
    intro X M hM
    have hsub := Finset.sum_subset (f := lowI X ME) (Finset.range_subset_range.mpr (by omega : ME + 1 ≤ M + 1))
      (fun t _ ht => by unfold lowI; exact ite_eq_right (by rw [Finset.mem_range] at ht; omega))
    rw [← hsub]
    exact Finset.sum_congr rfl (fun t ht => by unfold lowI; exact ite_eq_left (by rw [Finset.mem_range] at ht; omega))
  have hup : ∀ (X : ℕ → ℝ) (XT : ℝ), (∀ l, 0 ≤ X l) → Summable X → ∑' n, X (ME + 1 + n) ≤ XT → ∀ M, ME ≤ M →
      ∑ t ∈ Finset.range (M + 1), X t ≤ lowS X ME + XT := by
    intro X XT hX hs hT M hM
    unfold lowS
    rw [show M + 1 = (ME + 1) + (M - ME) by omega, Finset.sum_range_add X (ME + 1) (M - ME)]
    have hs' : Summable (fun n => X (ME + 1 + n)) := hs.comp_injective (add_right_injective (ME + 1))
    have := hs'.sum_le_tsum (Finset.range (M - ME)) (fun n _ => hX (ME + 1 + n))
    linarith
  have hbox : ∀ M, ME ≤ M →
      ∑ t ∈ Finset.range (M + 1), ∑ h ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1), f ![t, h, b] ≤
        W0 * ((lowS AD ME + AT) * (lowS CD ME + CT) - lowS AD ME * lowS CD ME) + W1 * (lowS AD ME * lowS CD ME) := by
    intro M hM
    have hcomm : ∑ t ∈ Finset.range (M + 1), ∑ h ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1), f ![t, h, b] =
        ∑ t ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1), ∑ h ∈ Finset.range (M + 1), f ![t, h, b] :=
      Finset.sum_congr rfl (fun t _ => Finset.sum_comm)
    rw [hcomm]
    refine le_trans (Finset.sum_le_sum (fun t _ => Finset.sum_le_sum (fun b _ => hslice M t b))) ?_
    have e : ∑ t ∈ Finset.range (M + 1), ∑ b ∈ Finset.range (M + 1),
        (W0 * (AD t * CD b) + (W1 - W0) * (lowI AD ME t * lowI CD ME b)) =
        W0 * ((∑ t ∈ Finset.range (M + 1), AD t) * (∑ b ∈ Finset.range (M + 1), CD b)) +
          (W1 - W0) * ((∑ t ∈ Finset.range (M + 1), lowI AD ME t) * (∑ b ∈ Finset.range (M + 1), lowI CD ME b)) := by
      rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [e, hlowsum AD M hM, hlowsum CD M hM]
    have hA := hup AD AT hAD0 hsa hAT M hM
    have hC := hup CD CT hCD0 hsc hCT M hM
    have hA0 : 0 ≤ ∑ t ∈ Finset.range (M + 1), AD t := Finset.sum_nonneg (fun t _ => hAD0 t)
    have hC0 : 0 ≤ ∑ b ∈ Finset.range (M + 1), CD b := Finset.sum_nonneg (fun b _ => hCD0 b)
    have hprod := mul_le_mul_of_nonneg_left (mul_le_mul hA hC hC0 (le_trans hA0 hA)) hW0
    nlinarith [hprod]
  refine hasSum_le_of_sum_le hf (fun S => ?_)
  obtain ⟨M, hMME, hSM⟩ : ∃ M, ME ≤ M ∧ S ⊆ G2S4a.box M := by
    refine ⟨ME + ∑ s ∈ S, (s 0 + s 1 + s 2), by omega, fun s hs => ?_⟩
    rw [mem_box_iff]
    have := Finset.single_le_sum (f := fun s : Fin 3 → ℕ => s 0 + s 1 + s 2) (fun _ _ => Nat.zero_le _) hs
    omega
  calc ∑ s ∈ S, f s ≤ ∑ s ∈ G2S4a.box M, f s := Finset.sum_le_sum_of_subset_of_nonneg hSM (fun s _ _ => hf0 s)
    _ = _ := box_sum_eq f M
    _ ≤ _ := hbox M hMME

/-! ### the N = 3 weights and ratios -/

/-- (2l+1) k_l³ at J, and the model-3 ratio bounds (2A+3)/(2A+1), J/(2A+2) -/
def K3T (J : ℝ) (l : ℕ) : ℝ := (2 * (l : ℝ) + 1) * kConc 3 l J ^ 3
def m2R3 (A : ℕ) : ℝ := (2 * (A : ℝ) + 3) / (2 * (A : ℝ) + 1)
def krR3 (A : ℕ) (J : ℝ) : ℝ := J / (2 * (A : ℝ) + 2)


theorem K3T_nonneg {J : ℝ} (hJ : 0 ≤ J) (l : ℕ) : 0 ≤ K3T J l := by
  unfold K3T; have := kConc3_nonneg hJ l; positivity

theorem K3T_ratio {A l : ℕ} {J : ℝ} (hJ : 0 < J) (hl : A ≤ l) :
    K3T J (l + 1) ≤ (m2R3 A * krR3 A J * krR3 A J * krR3 A J) * K3T J l := by
  have hk0 := kConc_pos (N := 3) (by norm_num) l hJ
  have hk1 := (kConc_pos (N := 3) (by norm_num) (l + 1) hJ).le
  have hAl : (A : ℝ) ≤ l := by exact_mod_cast hl
  have hkr : kConc 3 (l + 1) J ≤ krR3 A J * kConc 3 l J := by
    have hr := ratio3_le l hJ
    rw [div_le_iff₀ hk0] at hr
    refine le_trans hr (mul_le_mul_of_nonneg_right ?_ hk0.le)
    unfold krR3
    exact div_le_div_of_nonneg_left hJ.le (by positivity) (by linarith)
  have hm : 2 * ((l + 1 : ℕ) : ℝ) + 1 ≤ m2R3 A * (2 * (l : ℝ) + 1) := by
    unfold m2R3
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    push_cast; nlinarith
  have hkr0 : 0 ≤ krR3 A J := by unfold krR3; positivity
  have hm0 : 0 ≤ m2R3 A := by unfold m2R3; positivity
  unfold K3T
  calc (2 * ((l + 1 : ℕ) : ℝ) + 1) * kConc 3 (l + 1) J ^ 3
      ≤ (m2R3 A * (2 * (l : ℝ) + 1)) * (krR3 A J * kConc 3 l J) ^ 3 :=
        mul_le_mul hm (pow_le_pow_left₀ hk1 hkr 3) (pow_nonneg hk1 3) (mul_nonneg hm0 (by positivity))
    _ = _ := by ring

theorem mem_k3M3 {ks : Array SI} {J : ℝ} {l : ℕ} (hk : (ks[l]!).Mem (kConc 3 l J)) : (k3M 3 ks l).Mem (K3T J l) := by
  have h := SI.mem_smulN (multM 3 l) (SI.mem_mul (SI.mem_mul hk hk) hk)
  have hm : multM 3 l = ((2 * l + 1 : ℕ) : ℤ) := rfl
  have e : ((multM 3 l : ℤ) : ℝ) * (kConc 3 l J * kConc 3 l J * kConc 3 l J) = K3T J l := by
    rw [hm]; unfold K3T; push_cast; ring
  rw [e] at h
  exact h

theorem mem_m2x3 (cf : Cfg) : (m2xM 3 cf).Mem (m2R3 cf.AEX) := by
  unfold m2xM
  rw [ite_eq_left (by decide)]
  unfold m2R3
  have hpos : 0 < (SI.ofInt (2 * (cf.AEX : ℤ) + 1)).lo := by
    show 0 < (2 * (cf.AEX : ℤ) + 1) * SQ; exact mul_pos (by positivity) SQ_pos
  have h1 : (SI.ofInt (2 * (cf.AEX : ℤ) + 3)).Mem (2 * (cf.AEX : ℝ) + 3) := by
    have := SI.mem_ofInt (2 * (cf.AEX : ℤ) + 3); push_cast at this; exact this
  have h2 : (SI.ofInt (2 * (cf.AEX : ℤ) + 1)).Mem (2 * (cf.AEX : ℝ) + 1) := by
    have := SI.mem_ofInt (2 * (cf.AEX : ℤ) + 1); push_cast at this; exact this
  exact SI.mem_div h1 h2 (Or.inl hpos)

theorem mem_krx3 (cf : Cfg) {Ja : SI} {Jar : ℝ} (hJ : Ja.Mem Jar) : (krxM 3 cf Ja).Mem (krR3 cf.AEX Jar) := by
  unfold krxM
  rw [ite_eq_left (by decide)]
  unfold krR3
  have hpos : 0 < (SI.ofInt (2 * (cf.AEX : ℤ) + 2)).lo := by
    show 0 < (2 * (cf.AEX : ℤ) + 2) * SQ; exact mul_pos (by positivity) SQ_pos
  have h2 : (SI.ofInt (2 * (cf.AEX : ℤ) + 2)).Mem (2 * (cf.AEX : ℝ) + 2) := by
    have := SI.mem_ofInt (2 * (cf.AEX : ℤ) + 2); push_cast at this; exact this
  exact SI.mem_div hJ h2 (Or.inl hpos)

/-! ### the cube: the core's b2 at model 3 -/

def b2C3 (cf : Cfg) (ks : Array SI) (t h b : ℕ) : ℤ :=
  let g2 := G2Num.SixJ.three0SqQ (G2Num.SixJ.factTable (3 * cf.ME + 2)) t h b
  let gq : Int := (((2 * t + 1) * (2 * h + 1) * (2 * b + 1) * g2.1 * 2 ^ Q + g2.2 - 1) / g2.2 : Nat)
  umul (umul (umul (umul (umul (umul (kuC cf ks)[t]! (kuC cf ks)[t]!) (kuC cf ks)[t]!) (kuC cf ks)[h]!)
    (umul (umul (kuC cf ks)[b]! (kuC cf ks)[b]!) (kuC cf ks)[b]!)) gq) SQ

theorem s01Of_eq3 (cf : Cfg) (ks : Array SI) (Jl : SI) : s01Of 3 cf ks Jl =
    (((List.range' 0 (cf.ME + 1)).map (fun t => ((List.range' 0 (cf.ME + 1)).map (fun h => ((List.range' 0 (cf.ME + 1)).map
        (fun b => if condC cf t h b = true then b2C3 cf ks t h b else 0)).sum)).sum)).sum,
      ((List.range' 0 (cf.ME + 1)).map (fun t => ((List.range' 0 (cf.ME + 1)).map (fun h => ((List.range' 0 (cf.ME + 1)).map
        (fun b => if condC cf t h b = true then umul (rwC cf Jl t h b) (b2C3 cf ks t h b) else 0)).sum)).sum)).sum) := by
  simp only [s01Of, Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, tsub_zero,
    add_tsub_cancel_right, Nat.div_one, show (((3 : ℕ) == 3) = true) = True from eq_true rfl, ite_true, ite_yield2,
    List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, foldl_ite_pair, foldl_add_pair, zero_add]
  rfl

def cubeF3 (cf : Cfg) (ks : Array SI) (t h b : ℕ) : ℝ :=
  if condC cf t h b = true then ((b2C3 cf ks t h b : ℤ) : ℝ) / 2 ^ Q else 0

theorem s0_cast3 (cf : Cfg) (ks : Array SI) (Jl : SI) :
    ((s01Of 3 cf ks Jl).1 : ℝ) / 2 ^ Q = ∑ t ∈ Finset.range (cf.ME + 1), ∑ h ∈ Finset.range (cf.ME + 1),
      ∑ b ∈ Finset.range (cf.ME + 1), cubeF3 cf ks t h b := by
  rw [s01Of_eq3]
  dsimp only
  rw [cast_range'_sum, Finset.sum_div]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [cast_range'_sum, Finset.sum_div]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  rw [cast_range'_sum, Finset.sum_div]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  unfold cubeF3
  split_ifs <;> simp

/-- the core's ceiling quotient gq = ⌈(2t+1)(2h+1)(2bb+1) g1 2^Q / g2⌉ at scale 2^Q bounds (2t+1)(2h+1)(2bb+1) g1/g2 -/
theorem ceil_div_ge3 (t h b g1 g2 : ℕ) (hd : 0 < g2) :
    (2 * (t : ℝ) + 1) * (2 * (h : ℝ) + 1) * (2 * (b : ℝ) + 1) * ((g1 : ℝ) / g2) ≤
      (((((2 * t + 1) * (2 * h + 1) * (2 * b + 1) * g1 * 2 ^ Q + g2 - 1) / g2 : ℕ) : ℤ) : ℝ) / 2 ^ Q := by
  have h1 := Nat.div_add_mod ((2 * t + 1) * (2 * h + 1) * (2 * b + 1) * g1 * 2 ^ Q + g2 - 1) g2
  have h2 := Nat.mod_lt ((2 * t + 1) * (2 * h + 1) * (2 * b + 1) * g1 * 2 ^ Q + g2 - 1) hd
  have hdiv : (2 * t + 1) * (2 * h + 1) * (2 * b + 1) * g1 * 2 ^ Q ≤
      g2 * (((2 * t + 1) * (2 * h + 1) * (2 * b + 1) * g1 * 2 ^ Q + g2 - 1) / g2) := by omega
  have hcast : (((2 * t + 1) * (2 * h + 1) * (2 * b + 1) * g1 * 2 ^ Q : ℕ) : ℝ) ≤
      (g2 : ℝ) * ((((2 * t + 1) * (2 * h + 1) * (2 * b + 1) * g1 * 2 ^ Q + g2 - 1) / g2 : ℕ) : ℝ) := by
    exact_mod_cast hdiv
  have hd' : (0 : ℝ) < g2 := by exact_mod_cast hd
  have h2Q : (0 : ℝ) < 2 ^ Q := by positivity
  rw [Int.cast_natCast, le_div_iff₀ h2Q,
    show (2 * (t : ℝ) + 1) * (2 * (h : ℝ) + 1) * (2 * (b : ℝ) + 1) * ((g1 : ℝ) / g2) * 2 ^ Q =
      (2 * (t : ℝ) + 1) * (2 * (h : ℝ) + 1) * (2 * (b : ℝ) + 1) * g1 * 2 ^ Q / g2 by ring, div_le_iff₀ hd']
  push_cast at hcast
  linarith

theorem kS3_eq (x : ℝ) (t h b : ℕ) : kS 3 x ![t, h, b] = kConc 3 t x * kConc 3 h x * kConc 3 b x := by
  unfold kS; rw [Fin.prod_univ_three]; rfl

/-- the core's b2 bounds the boundary term at J (t, h, bb ≤ ME, ks ∋ k(Jh)) -/
theorem cube_term_le3 {cf : Cfg} {ks : Array SI} {J Jh : ℝ} (hJ : 0 ≤ J) (hJJ : J ≤ Jh)
    (hks : ∀ l ≤ cf.ME, (ks[l]!).Mem (kConc 3 l Jh)) {t h b : ℕ} (ht : t ≤ cf.ME) (hh : h ≤ cf.ME) (hb : b ≤ cf.ME) :
    kS 3 J ![t, h, b] * (kConc 3 t J * kConc 3 b J) ^ 2 * Theta 3 ![t, h, b] ≤ ((b2C3 cf ks t h b : ℤ) : ℝ) / 2 ^ Q := by
  have hJh : 0 ≤ Jh := le_trans hJ hJJ
  have hk : ∀ l ≤ cf.ME, kConc 3 l Jh ≤ ((kuC cf ks)[l]! : ℝ) / 2 ^ Q := fun l hl => by
    rw [kuC_get cf ks hl]; exact hi_ge_of_mem (hks l hl)
  have n : ∀ l, 0 ≤ kConc 3 l Jh := fun l => kConc3_nonneg hJh l
  have nJ : ∀ l, 0 ≤ kConc 3 l J := fun l => kConc3_nonneg hJ l
  have m : ∀ l, kConc 3 l J ≤ kConc 3 l Jh := fun l => kConc_mono (N := 3) (by norm_num) l hJ hJJ
  have hT0 := Theta_nonneg (N := 3) ![t, h, b]
  obtain ⟨hd, hq⟩ := G2Num.SixJ.three0SqQ_spec (3 * cf.ME + 2) t h b (by omega)
  have hqR : (G2Num.SixJ.three0Sq t h b : ℝ) =
      ((G2Num.SixJ.three0SqQ (G2Num.SixJ.factTable (3 * cf.ME + 2)) t h b).1 : ℝ) /
        (G2Num.SixJ.three0SqQ (G2Num.SixJ.factTable (3 * cf.ME + 2)) t h b).2 := by
    have := congrArg (fun x : ℚ => (x : ℝ)) hq
    push_cast at this
    exact this.symm
  have hTh : Theta 3 ![t, h, b] = (2 * (t : ℝ) + 1) * (2 * (h : ℝ) + 1) * (2 * (b : ℝ) + 1) *
      (G2Num.SixJ.three0Sq t h b : ℝ) := Theta_N3 ![t, h, b]
  have hgq' := ceil_div_ge3 t h b
    (G2Num.SixJ.three0SqQ (G2Num.SixJ.factTable (3 * cf.ME + 2)) t h b).1
    (G2Num.SixJ.three0SqQ (G2Num.SixJ.factTable (3 * cf.ME + 2)) t h b).2 hd
  rw [← hqR, ← hTh] at hgq'
  have p1 := umul_le' (hk t ht) (hk t ht) (n t) (n t)
  have p2 := umul_le' p1 (hk t ht) (mul_nonneg (n t) (n t)) (n t)
  have p3 := umul_le' p2 (hk h hh) (mul_nonneg (mul_nonneg (n t) (n t)) (n t)) (n h)
  have q1 := umul_le' (hk b hb) (hk b hb) (n b) (n b)
  have q2 := umul_le' q1 (hk b hb) (mul_nonneg (n b) (n b)) (n b)
  have A0 : 0 ≤ kConc 3 t Jh * kConc 3 t Jh * kConc 3 t Jh * kConc 3 h Jh :=
    mul_nonneg (mul_nonneg (mul_nonneg (n t) (n t)) (n t)) (n h)
  have B0 : 0 ≤ kConc 3 b Jh * kConc 3 b Jh * kConc 3 b Jh := mul_nonneg (mul_nonneg (n b) (n b)) (n b)
  have p4 := umul_le' p3 q2 A0 B0
  have p5 := umul_le' p4 hgq' (mul_nonneg A0 B0) hT0
  have hone : (1 : ℝ) ≤ ((SQ : ℤ) : ℝ) / 2 ^ Q := by rw [SQ_cast, div_self (by positivity)]
  have p6 := umul_le' p5 hone (mul_nonneg (mul_nonneg A0 B0) hT0) zero_le_one
  have hmono : kS 3 J ![t, h, b] * (kConc 3 t J * kConc 3 b J) ^ 2 * Theta 3 ![t, h, b] ≤
      kConc 3 t Jh * kConc 3 t Jh * kConc 3 t Jh * kConc 3 h Jh * (kConc 3 b Jh * kConc 3 b Jh * kConc 3 b Jh) *
        Theta 3 ![t, h, b] * 1 := by
    rw [kS3_eq, mul_one]
    have e1 : kConc 3 t J * kConc 3 h J * kConc 3 b J * (kConc 3 t J * kConc 3 b J) ^ 2 =
        kConc 3 t J ^ 3 * kConc 3 h J * kConc 3 b J ^ 3 := by ring
    have e2 : kConc 3 t Jh * kConc 3 t Jh * kConc 3 t Jh * kConc 3 h Jh * (kConc 3 b Jh * kConc 3 b Jh * kConc 3 b Jh) =
        kConc 3 t Jh ^ 3 * kConc 3 h Jh * kConc 3 b Jh ^ 3 := by ring
    rw [e1, e2]
    refine mul_le_mul_of_nonneg_right ?_ hT0
    exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ (nJ t) (m t) 3) (m h) (nJ h) (pow_nonneg (n t) 3))
      (pow_le_pow_left₀ (nJ b) (m b) 3) (pow_nonneg (nJ b) 3) (mul_nonneg (pow_nonneg (n t) 3) (n h))
  exact le_trans hmono p6

/-- the boundary term with the box test is at most the core's cube term (t, h, bb ≤ ME) -/
theorem cube_pt3 {cf : Cfg} {ks : Array SI} {J Jh : ℝ} (hJ : 0 < J) (hJJ : J ≤ Jh)
    (hks : ∀ l ≤ cf.ME, (ks[l]!).Mem (kConc 3 l Jh)) {t h b : ℕ} (ht : t ≤ cf.ME) (hh : h ≤ cf.ME) (hb : b ≤ cf.ME) :
    (if ![t, h, b] ∈ G2S4a.box cf.LL then 0 else
      kS 3 J ![t, h, b] * (kConc 3 t J * kConc 3 b J) ^ 2 * Theta 3 ![t, h, b]) ≤ cubeF3 cf ks t h b := by
  have hc := cube_term_le3 hJ.le hJJ hks ht hh hb
  have h0 : 0 ≤ kS 3 J ![t, h, b] * (kConc 3 t J * kConc 3 b J) ^ 2 * Theta 3 ![t, h, b] :=
    mul_nonneg (mul_nonneg (kS_nonneg (by norm_num) hJ.le _) (sq_nonneg _)) (Theta_nonneg _)
  have hcf0 : 0 ≤ cubeF3 cf ks t h b := by
    unfold cubeF3; split_ifs
    · exact le_trans h0 hc
    · exact le_rfl
  by_cases hin : ![t, h, b] ∈ G2S4a.box cf.LL
  · rw [ite_eq_left hin]; exact hcf0
  · rw [ite_eq_right hin]
    by_cases hadm : adm t h b
    · have hm : ¬ (t ≤ cf.LL ∧ h ≤ cf.LL ∧ b ≤ cf.LL) := fun hc' => hin ((mem_box_iff cf.LL _).mpr hc')
      have hcond : condC cf t h b = true := by
        unfold condC
        rw [Bool.and_eq_true, admB_iff]
        refine ⟨hadm, decide_eq_true ?_⟩
        show cf.LL < max (max t h) b
        rw [lt_max_iff, lt_max_iff]; omega
      unfold cubeF3; rw [ite_eq_left hcond]; exact hc
    · rw [Theta3_eq_zero_of_not_adm ![t, h, b] hadm, mul_zero]; exact hcf0

/-! ### the core's Qb and the flags at model 3 -/

def vxC (cf : Cfg) (Ja : SI) : SI := (SI.ofInt (cf.AEX + 1) + Ja) / SI.ofInt cf.AEX

theorem tc_Qb3 (cf : Cfg) (ks : Array SI) (BI : BTab) (Ja Jl : SI) :
    (truncConsts 3 cf ks BI Ja Jl).Qb =
      (SI.sqrt (SI.pt (s01Of 3 cf ks Jl).1 + ks[0]! * (FxM 3 cf ks Ja).1.2 *
        (SI.smulN 2 (FxM 3 cf ks Ja).1.1 + (FxM 3 cf ks Ja).1.2) +
        ks[cf.ME + 1]! * (FxM 3 cf ks Ja).1.1 * (FxM 3 cf ks Ja).1.1)).hi := rfl

theorem peel5 {o1 o3 om d1 d2 : Bool} (h : (o1 && o3 && om && d1 && d2) = true) :
    o1 = true ∧ o3 = true ∧ om = true := by
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2⟩

set_option maxRecDepth 16384 in
theorem tc_ok3_qb (cf : Cfg) (ks : Array SI) (BI : BTab) (Ja Jl : SI) (h : (truncConsts 3 cf ks BI Ja Jl).ok = true) :
    (m2xM 3 cf * krxM 3 cf Ja * krxM 3 cf Ja * krxM 3 cf Ja).hi < SQ ∧
      (rqxC cf * m2xM 3 cf * krxM 3 cf Ja * krxM 3 cf Ja * krxM 3 cf Ja).hi < SQ ∧
      (vxC cf Ja * vxC cf Ja * Ja / SI.ofInt (2 * cf.AEX + 2)).hi < SQ := by
  obtain ⟨h1, h3, hm⟩ := peel5 h
  exact ⟨of_decide_eq_true h1, of_decide_eq_true h3, of_decide_eq_true hm⟩

/-! ### the common setting of Qb3 and RQb3 -/

/-- the common facts of a model-3 interval with ok: Jh > 0 and its point enclosure, the label constants, ks ∋ k(Jh), and the
k3 sums Fx: Σ (2l+1) k_l³(Jh) is summable, Fx.1 encloses its low sum, Fx.2 a number at least its tail beyond ME -/
theorem qb3_env {iv : IvData} {cf : Cfg} (hH : Hyp3 iv cf) (hok : (tcOf iv cf).ok = true) :
    let Jh := G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv
    let Ja := SI.pt (J0Q iv + hQ iv)
    0 < Jh ∧ Ja.Mem Jh ∧ cf.LL = iv.L ∧ cf.ME < cf.AEX ∧ iv.L < cf.ME ∧
      (∀ l ≤ cf.AEX, ((ksOf iv cf)[l]!).Mem (kConc 3 l Jh)) ∧
      Summable (K3T Jh) ∧ (FxM 3 cf (ksOf iv cf) Ja).1.1.Mem (lowS (K3T Jh) cf.ME) ∧
      ∃ X2 : ℝ, (FxM 3 cf (ksOf iv cf) Ja).1.2.Mem X2 ∧ ∑' n, K3T Jh (cf.ME + 1 + n) ≤ X2 := by
  intro Jh Ja
  have hks := ks3_holds iv cf hH
  obtain ⟨hmod, ⟨⟨he, hhe, _, _⟩, _, _, _⟩, _, _, hpos, hcf⟩ := hH
  have hLL : cf.LL = iv.L := by unfold Cfg.LL; exact hcf
  have hME : cf.ME = iv.L + 30 := by unfold Cfg.ME; omega
  have hAEX : cf.AEX = iv.L + 89 := by unfold Cfg.AEX; omega
  have hMEA : cf.ME < cf.AEX := by omega
  obtain ⟨_, hJh⟩ := endpoints_pos he hhe hpos
  have hJa : Ja.Mem Jh := by
    have := SI.mem_pt (J0Q iv + hQ iv)
    have e : ((J0Q iv + hQ iv : ℤ) : ℝ) / 2 ^ Q = G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv := by
      push_cast; rw [J0Q_cast iv he, hQ_cast iv hhe]; field_simp
    rwa [e] at this
  unfold tcOf at hok
  rw [hmod] at hok
  obtain ⟨hqF, -, -⟩ := tc_ok3_qb _ _ _ _ _ hok
  have hm2R : 0 ≤ m2R3 cf.AEX := by unfold m2R3; positivity
  have hkrR : 0 ≤ krR3 cf.AEX Jh := by unfold krR3; exact div_nonneg hJh.le (by positivity)
  have hkr := mem_krx3 cf hJa
  have hqFm : (m2xM 3 cf * krxM 3 cf Ja * krxM 3 cf Ja * krxM 3 cf Ja).Mem
      (m2R3 cf.AEX * krR3 cf.AEX Jh * krR3 cf.AEX Jh * krR3 cf.AEX Jh) :=
    SI.mem_mul (SI.mem_mul (SI.mem_mul (mem_m2x3 cf) hkr) hkr) hkr
  obtain ⟨hs3, hX1, X2, hX2m, hX2le⟩ := sumsx_bound (cf := cf) (wf := k3M 3 (ksOf iv cf)) (a := K3T Jh) hMEA
    (K3T_nonneg hJh.le) (fun l hl => mem_k3M3 (hks l hl)) hqFm hqF
    (mul_nonneg (mul_nonneg (mul_nonneg hm2R hkrR) hkrR) hkrR) (fun l hl => K3T_ratio hJh hl)
  exact ⟨hJh, hJa, hLL, hMEA, by omega, hks, hs3, hX1, X2, hX2m, hX2le⟩

/-- the k-weight of the middle label: k_h(J) ≤ k_0(Jh), and ≤ k_{ME+1}(Jh) beyond ME -/
theorem kw3 {J Jh : ℝ} (hJ : 0 < J) (hJJ : J ≤ Jh) (ME h : ℕ) :
    kConc 3 h J ≤ kConc 3 0 Jh ∧ (ME < h → kConc 3 h J ≤ kConc 3 (ME + 1) Jh) := by
  have ha := kConc_antitone (N := 3) (by norm_num) hJ
  refine ⟨le_trans (ha (Nat.zero_le h)) (kConc_mono (N := 3) (by norm_num) 0 hJ.le hJJ), fun hh => ?_⟩
  exact le_trans (ha (show ME + 1 ≤ h by omega)) (kConc_mono (N := 3) (by norm_num) (ME + 1) hJ.le hJJ)

/-! ### L5.4, model 3: Qb -/

theorem Qb3_holds : stmt_Qb3 := by
  intro iv cf hH hok J hJ
  obtain ⟨hJh, hJa, hLL, hMEA, hLME, hks, hs3, hX1, X2, hX2m, hX2le⟩ := qb3_env hH hok
  obtain ⟨hmod, ⟨⟨he, hhe, _, _⟩, _, _, _⟩, _, _, hpos, _⟩ := hH
  obtain ⟨hJl, _⟩ := endpoints_pos he hhe hpos
  have hJ0 : 0 < J := lt_of_lt_of_le hJl hJ.1
  have hJJ : J ≤ G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv := hJ.2
  rw [← hLL]
  unfold tcOf
  rw [hmod, tc_Qb3]
  set Jh := G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv with hJhd
  set ks := ksOf iv cf with hksd
  set Ja := SI.pt (J0Q iv + hQ iv) with hJad
  set Jl := SI.pt (J0Q iv - hQ iv) with hJld
  -- the boundary sum, split at the cube
  set g : (Fin 3 → ℕ) → ℝ := fun s => if s ∈ G2S4a.box cf.LL then 0 else
    kS 3 J s * (kConc 3 (s 0) J * kConc 3 (s 2) J) ^ 2 * Theta 3 s with hgd
  have hg : HasSum g (‖QL 3 cf.LL (bvec 3 J)‖ ^ 2) := norm_QL_bvec_sq (by norm_num) hJ0 cf.LL
  have hg0 : ∀ s, 0 ≤ g s := fun s => by
    simp only [hgd]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (mul_nonneg (kS_nonneg (by norm_num) hJ0.le _) (sq_nonneg _)) (Theta_nonneg _)
  have hgc := hasSum_cube g cf.ME
  have hcube : ∑ t ∈ Finset.range (cf.ME + 1), ∑ h ∈ Finset.range (cf.ME + 1), ∑ b ∈ Finset.range (cf.ME + 1),
      g ![t, h, b] ≤ ((s01Of 3 cf ks Jl).1 : ℝ) / 2 ^ Q := by
    rw [s0_cast3]
    refine Finset.sum_le_sum (fun t ht => Finset.sum_le_sum (fun h hh => Finset.sum_le_sum (fun b hb => ?_)))
    rw [Finset.mem_range] at ht hh hb
    exact cube_pt3 hJ0 hJJ (fun l hl => hks l (by omega)) (by omega) (by omega) (by omega)
  have hout := outside_le (hg.sub hgc) (ME := cf.ME) (a := fun l => kConc 3 l Jh ^ 3) (w := fun h => kConc 3 h J)
    (c := fun l => kConc 3 l Jh ^ 3) (AD := K3T Jh) (CD := K3T Jh) (W0 := kConc 3 0 Jh) (W1 := kConc 3 (cf.ME + 1) Jh)
    (fun s => show 0 ≤ g s - (if s 0 ≤ cf.ME ∧ s 1 ≤ cf.ME ∧ s 2 ≤ cf.ME then g s else 0) by
      by_cases hc : s 0 ≤ cf.ME ∧ s 1 ≤ cf.ME ∧ s 2 ≤ cf.ME
      · rw [ite_eq_left hc, sub_self]
      · rw [ite_eq_right hc, sub_zero]; exact hg0 s)
    (fun l => pow_nonneg (kConc3_nonneg hJh.le l) 3) (fun l => pow_nonneg (kConc3_nonneg hJh.le l) 3)
    (kConc3_nonneg hJh.le 0) (kConc3_nonneg hJh.le _) (fun l => rfl) (fun l => rfl)
    (fun s h0 h1 h2 => show g s - (if s 0 ≤ cf.ME ∧ s 1 ≤ cf.ME ∧ s 2 ≤ cf.ME then g s else 0) = 0 by
      rw [ite_eq_left ⟨h0, h1, h2⟩, sub_self])
    (fun s => show g s - (if s 0 ≤ cf.ME ∧ s 1 ≤ cf.ME ∧ s 2 ≤ cf.ME then g s else 0) ≤
        kConc 3 (s 0) Jh ^ 3 * kConc 3 (s 1) J * kConc 3 (s 2) Jh ^ 3 * Theta 3 s by
      have hgc0 : 0 ≤ (if s 0 ≤ cf.ME ∧ s 1 ≤ cf.ME ∧ s 2 ≤ cf.ME then g s else 0) := by
        split_ifs
        · exact hg0 s
        · exact le_rfl
      have hT := Theta_nonneg (N := 3) s
      have hW : kS 3 J s * (kConc 3 (s 0) J * kConc 3 (s 2) J) ^ 2 * Theta 3 s ≤
          kConc 3 (s 0) Jh ^ 3 * kConc 3 (s 1) J * kConc 3 (s 2) Jh ^ 3 * Theta 3 s := by
        have e : kS 3 J s * (kConc 3 (s 0) J * kConc 3 (s 2) J) ^ 2 =
            kConc 3 (s 0) J ^ 3 * kConc 3 (s 1) J * kConc 3 (s 2) J ^ 3 := by
          unfold kS; rw [Fin.prod_univ_three]; ring
        rw [e]
        refine mul_le_mul_of_nonneg_right ?_ hT
        have m := fun l => kConc_mono (N := 3) (by norm_num) l hJ0.le hJJ
        have nJ := fun l => kConc3_nonneg hJ0.le l
        exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (nJ _) (m _) 3) (nJ _))
          (pow_le_pow_left₀ (nJ _) (m _) 3) (pow_nonneg (nJ _) 3)
          (mul_nonneg (pow_nonneg (kConc3_nonneg hJh.le _) 3) (nJ _))
      have hgW : g s ≤ kConc 3 (s 0) Jh ^ 3 * kConc 3 (s 1) J * kConc 3 (s 2) Jh ^ 3 * Theta 3 s := by
        simp only [hgd]
        split_ifs
        · exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (kConc3_nonneg hJh.le _) 3) (kConc3_nonneg hJ0.le _))
            (pow_nonneg (kConc3_nonneg hJh.le _) 3)) hT
        · exact hW
      linarith)
    (fun h => (kw3 hJ0 hJJ cf.ME h).1) (fun h hh => (kw3 hJ0 hJJ cf.ME h).2 hh) hs3 hs3 hX2le hX2le
  -- the real bound
  have hle : ‖QL 3 cf.LL (bvec 3 J)‖ ^ 2 ≤ ((s01Of 3 cf ks Jl).1 : ℝ) / 2 ^ Q +
      kConc 3 0 Jh * X2 * (2 * lowS (K3T Jh) cf.ME + X2) +
        kConc 3 (cf.ME + 1) Jh * lowS (K3T Jh) cf.ME * lowS (K3T Jh) cf.ME := by
    have e : kConc 3 0 Jh * ((lowS (K3T Jh) cf.ME + X2) * (lowS (K3T Jh) cf.ME + X2) -
        lowS (K3T Jh) cf.ME * lowS (K3T Jh) cf.ME) + kConc 3 (cf.ME + 1) Jh * (lowS (K3T Jh) cf.ME * lowS (K3T Jh) cf.ME) =
        kConc 3 0 Jh * X2 * (2 * lowS (K3T Jh) cf.ME + X2) +
          kConc 3 (cf.ME + 1) Jh * lowS (K3T Jh) cf.ME * lowS (K3T Jh) cf.ME := by ring
    rw [e] at hout
    linarith
  -- the SI enclosure
  have hV := SI.mem_add (SI.mem_add (SI.mem_pt (s01Of 3 cf ks Jl).1)
    (SI.mem_mul (SI.mem_mul (hks 0 (by omega)) hX2m) (SI.mem_add (SI.mem_smulN 2 hX1) hX2m)))
    (SI.mem_mul (SI.mem_mul (hks (cf.ME + 1) (by omega)) hX1) hX1)
  have e2 : ((2 : ℤ) : ℝ) = 2 := by norm_num
  rw [e2] at hV
  have hV0 := le_trans (sq_nonneg _) hle
  have hhi := hi_ge_of_mem (SI.mem_sqrt hV hV0)
  calc ‖QL 3 cf.LL (bvec 3 J)‖ = Real.sqrt (‖QL 3 cf.LL (bvec 3 J)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ _ := Real.sqrt_le_sqrt hle
    _ ≤ _ := hhi

end G2Num.L5
