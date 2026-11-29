/-
G2Num.L5QbI (kernel-only; L5.4 for core 5c, model 4, RQb, part I): `RQb_holds : stmt_RQb`. Summed over τ the boundary terms carry
the weight Σ_τ r_{s_τ}², and 0 < r_l < 1 + l/J ≤ l/J_lo + 1 bounds it by rr(s_0) + rr(s_1) + rr(s_2), rr(l) = (l/J_lo + 1)². Inside the
cube the weighted term is at most the core's umul(rw, b2)/2^Q; outside it splits into the pieces of rr·K3 ⊗ K1 ⊗ K3, K3 ⊗ rr·K1 ⊗ K3 and
K3 ⊗ K1 ⊗ rr·K3, whose sums are the region values; the third equals the first (regionR_swap), which gives the core's
s1 + 2 region(Frx, Gx, Fx) + region(Fx, Grx, Fx).
-/
import G2Num.L5QbH

noncomputable section

namespace G2Num.L5

open G2S4a G2Kernel G2Num.PilotF5c Finset

/-- the r-weighted weights rr(l) K3(l), rr(l) K1(l) -/
def RK3 (Jl Jh : ℝ) (l : ℕ) : ℝ := rrR Jl l * K3R Jh l
def RK1 (Jl Jh : ℝ) (l : ℕ) : ℝ := rrR Jl l * K1R Jh l

theorem RK3_nonneg {Jl Jh : ℝ} (hJh : 0 ≤ Jh) (l : ℕ) : 0 ≤ RK3 Jl Jh l := mul_nonneg (rrR_nonneg Jl l) (K3R_nonneg hJh l)
theorem RK1_nonneg {Jl Jh : ℝ} (hJh : 0 ≤ Jh) (l : ℕ) : 0 ≤ RK1 Jl Jh l := mul_nonneg (rrR_nonneg Jl l) (K1R_nonneg hJh l)

/-- the low sum, the tail beyond ME, and the region value of three sequences -/
def lowS (a : ℕ → ℝ) (ME : ℕ) : ℝ := ∑ l ∈ range (ME + 1), a l
def tailS (a : ℕ → ℝ) (ME : ℕ) : ℝ := ∑' n, a (ME + 1 + n)
def regS (A B C : ℕ → ℝ) (ME : ℕ) : ℝ :=
  regionR (lowS A ME) (tailS A ME) (lowS B ME) (tailS B ME) (lowS C ME) (tailS C ME)

theorem regS_swap (A B C : ℕ → ℝ) (ME : ℕ) : regS A B C ME = regS C B A ME := by
  unfold regS; exact regionR_swap _ _ _ _ _ _

/-- the three pieces as a function -/
def piecesF (A B C : ℕ → ℝ) (ME : ℕ) (s : Fin 3 → ℕ) : ℝ :=
  highI A ME (s 0) * B (s 1) * C (s 2) + lowI A ME (s 0) * highI B ME (s 1) * C (s 2) +
    lowI A ME (s 0) * lowI B ME (s 1) * highI C ME (s 2)

theorem hasSum_piecesF {A B C : ℕ → ℝ} (hA : ∀ l, 0 ≤ A l) (hB : ∀ l, 0 ≤ B l) (hC : ∀ l, 0 ≤ C l)
    (sA : Summable A) (sB : Summable B) (sC : Summable C) (ME : ℕ) :
    HasSum (piecesF A B C ME) (regS A B C ME) := hasSum_pieces hA hB hC sA sB sC ME

theorem piecesF_nonneg {A B C : ℕ → ℝ} (hA : ∀ l, 0 ≤ A l) (hB : ∀ l, 0 ≤ B l) (hC : ∀ l, 0 ≤ C l) (ME : ℕ)
    (s : Fin 3 → ℕ) : 0 ≤ piecesF A B C ME s := pieces_nonneg hA hB hC ME s

theorem piecesF_eq {A B C : ℕ → ℝ} (ME : ℕ) (s : Fin 3 → ℕ) (hs : ¬ (s 0 ≤ ME ∧ s 1 ≤ ME ∧ s 2 ≤ ME)) :
    A (s 0) * B (s 1) * C (s 2) = piecesF A B C ME s := split_pieces A B C ME s hs

/-- r_l² ≤ rr(l) over the interval: 0 < r_l < 1 + l/J ≤ l/J_lo + 1 -/
theorem rate_sq_le {J Jlr : ℝ} (hJl0 : 0 < Jlr) (hJlJ : Jlr ≤ J) (l : ℕ) : rate 4 l J ^ 2 ≤ rrR Jlr l := by
  have hJ : 0 < J := lt_of_lt_of_le hJl0 hJlJ
  have h0 := rate_pos' l hJ
  have h1 := rate_lt' l hJ
  have h2 : (l : ℝ) / J ≤ (l : ℝ) / Jlr := div_le_div_of_nonneg_left (Nat.cast_nonneg l) hJl0 hJlJ
  unfold rrR
  exact pow_le_pow_left₀ h0.le (by linarith) 2

/-- the r-weighted cube term of the core's s1 as a real number -/
def cubeRF (cf : Cfg) (ks : Array SI) (Jl : SI) (t h b : ℕ) : ℝ :=
  if condC cf t h b = true then ((umul (rwC cf Jl t h b) (b2C cf ks t h b) : ℤ) : ℝ) / 2 ^ Q else 0

/-- the core's s1 as a real finite triple sum -/
theorem s1_cast (cf : Cfg) (ks : Array SI) (Jl : SI) :
    ((s01Of 4 cf ks Jl).2 : ℝ) / 2 ^ Q = ∑ t ∈ range (cf.ME + 1), ∑ h ∈ range (cf.ME + 1), ∑ b ∈ range (cf.ME + 1),
      cubeRF cf ks Jl t h b := by
  rw [s01Of_eq]
  dsimp only
  rw [cast_range'_sum, Finset.sum_div]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [cast_range'_sum, Finset.sum_div]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  rw [cast_range'_sum, Finset.sum_div]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  unfold cubeRF
  split_ifs <;> simp

/-- the core's umul(rw, b2) bounds the rate-weighted boundary term at J0 + h (t, h, b ≤ ME) -/
theorem cube_term_le_r {cf : Cfg} {ks : Array SI} {Jl : SI} {Jh Jlr : ℝ} (hJh : 0 ≤ Jh) (hJl0 : 0 < Jlr)
    (hks : ∀ l ≤ cf.ME, (ks[l]!).Mem (kConc 4 l Jh))
    (hrb : ∀ l ≤ cf.ME, (l : ℝ) / Jlr + 1 ≤ ((rbuC cf Jl)[l]! : ℝ) / 2 ^ Q) {t h b : ℕ} (ht : t ≤ cf.ME) (hh : h ≤ cf.ME)
    (hb : b ≤ cf.ME) :
    (rrR Jlr t + rrR Jlr h + rrR Jlr b) * Wterm Jh ![t, h, b] ≤
      ((umul (rwC cf Jl t h b) (b2C cf ks t h b) : ℤ) : ℝ) / 2 ^ Q := by
  have hv : ∀ l : ℕ, 0 ≤ (l : ℝ) / Jlr + 1 := fun l => add_nonneg (div_nonneg (Nat.cast_nonneg l) hJl0.le) zero_le_one
  have hr : ∀ l ≤ cf.ME, rrR Jlr l ≤ ((umul (rbuC cf Jl)[l]! (rbuC cf Jl)[l]! : ℤ) : ℝ) / 2 ^ Q := fun l hl => by
    have := umul_le' (hrb l hl) (hrb l hl) (hv l) (hv l)
    unfold rrR; rw [sq]; exact this
  have hsum : rrR Jlr t + rrR Jlr h + rrR Jlr b ≤ ((rwC cf Jl t h b : ℤ) : ℝ) / 2 ^ Q := by
    have := add_le_add (add_le_add (hr t ht) (hr h hh)) (hr b hb)
    unfold rwC; push_cast; rw [add_div, add_div]; exact this
  have hW := cube_term_le hJh le_rfl hks ht hh hb
  have hrr0 : 0 ≤ rrR Jlr t + rrR Jlr h + rrR Jlr b :=
    add_nonneg (add_nonneg (rrR_nonneg Jlr t) (rrR_nonneg Jlr h)) (rrR_nonneg Jlr b)
  exact umul_le' hsum hW hrr0 (Wterm_nonneg hJh _)

/-- the pointwise bound of the τ-summed weighted boundary terms -/
theorem rkv_pt {cf : Cfg} {ks : Array SI} {Jl : SI} {J Jh Jlr : ℝ} {L : ℕ} (hJ : 0 < J) (hJJ : J ≤ Jh) (hJl0 : 0 < Jlr)
    (hJlJ : Jlr ≤ J) (hLL : cf.LL = L) (hks : ∀ l ≤ cf.ME, (ks[l]!).Mem (kConc 4 l Jh))
    (hrb : ∀ l ≤ cf.ME, (l : ℝ) / Jlr + 1 ≤ ((rbuC cf Jl)[l]! : ℝ) / 2 ^ Q) (s : Fin 3 → ℕ) :
    (if s ∈ G2S4a.box L ∨ ¬ adm (s 0) (s 1) (s 2) then 0 else
        rate 4 (s 0) J ^ 2 * kS 4 J s * (kConc 4 (s 0) J * kConc 4 (s 2) J) ^ 2 *
          (((s 0 : ℝ) + 1) * ((s 1 : ℝ) + 1) * ((s 2 : ℝ) + 1))) +
      (if s ∈ G2S4a.box L ∨ ¬ adm (s 0) (s 1) (s 2) then 0 else
        rate 4 (s 1) J ^ 2 * kS 4 J s * (kConc 4 (s 0) J * kConc 4 (s 2) J) ^ 2 *
          (((s 0 : ℝ) + 1) * ((s 1 : ℝ) + 1) * ((s 2 : ℝ) + 1))) +
      (if s ∈ G2S4a.box L ∨ ¬ adm (s 0) (s 1) (s 2) then 0 else
        rate 4 (s 2) J ^ 2 * kS 4 J s * (kConc 4 (s 0) J * kConc 4 (s 2) J) ^ 2 *
          (((s 0 : ℝ) + 1) * ((s 1 : ℝ) + 1) * ((s 2 : ℝ) + 1))) ≤
      (if s 0 ≤ cf.ME ∧ s 1 ≤ cf.ME ∧ s 2 ≤ cf.ME then cubeRF cf ks Jl (s 0) (s 1) (s 2) else 0) +
        (piecesF (RK3 Jlr Jh) (K1R Jh) (K3R Jh) cf.ME s + piecesF (K3R Jh) (RK1 Jlr Jh) (K3R Jh) cf.ME s +
          piecesF (K3R Jh) (K1R Jh) (RK3 Jlr Jh) cf.ME s) := by
  have hJh : 0 ≤ Jh := le_trans hJ.le hJJ
  have hc0 : 0 ≤ (if s 0 ≤ cf.ME ∧ s 1 ≤ cf.ME ∧ s 2 ≤ cf.ME then cubeRF cf ks Jl (s 0) (s 1) (s 2) else 0) := by
    apply ite_nonneg_of
    intro hc
    unfold cubeRF
    apply ite_nonneg_of
    intro _
    have h1 := cube_term_le_r hJh hJl0 hks hrb hc.1 hc.2.1 hc.2.2
    have h2 : 0 ≤ (rrR Jlr (s 0) + rrR Jlr (s 1) + rrR Jlr (s 2)) * Wterm Jh ![s 0, s 1, s 2] :=
      mul_nonneg (add_nonneg (add_nonneg (rrR_nonneg Jlr _) (rrR_nonneg Jlr _)) (rrR_nonneg Jlr _)) (Wterm_nonneg hJh _)
    linarith
  have hp0 : 0 ≤ piecesF (RK3 Jlr Jh) (K1R Jh) (K3R Jh) cf.ME s + piecesF (K3R Jh) (RK1 Jlr Jh) (K3R Jh) cf.ME s +
      piecesF (K3R Jh) (K1R Jh) (RK3 Jlr Jh) cf.ME s :=
    add_nonneg (add_nonneg (piecesF_nonneg (RK3_nonneg hJh) (K1R_nonneg hJh) (K3R_nonneg hJh) cf.ME s)
      (piecesF_nonneg (K3R_nonneg hJh) (RK1_nonneg hJh) (K3R_nonneg hJh) cf.ME s))
      (piecesF_nonneg (K3R_nonneg hJh) (K1R_nonneg hJh) (RK3_nonneg hJh) cf.ME s)
  by_cases hin : s ∈ G2S4a.box L ∨ ¬ adm (s 0) (s 1) (s 2)
  · rw [if_pos hin, if_pos hin, if_pos hin]; linarith
  · rw [if_neg hin, if_neg hin, if_neg hin]
    have hnb : s ∉ G2S4a.box L := fun h => hin (Or.inl h)
    have hadm : adm (s 0) (s 1) (s 2) := by
      by_contra h
      exact hin (Or.inr h)
    have eF : rate 4 (s 0) J ^ 2 * kS 4 J s * (kConc 4 (s 0) J * kConc 4 (s 2) J) ^ 2 *
          (((s 0 : ℝ) + 1) * ((s 1 : ℝ) + 1) * ((s 2 : ℝ) + 1)) +
        rate 4 (s 1) J ^ 2 * kS 4 J s * (kConc 4 (s 0) J * kConc 4 (s 2) J) ^ 2 *
          (((s 0 : ℝ) + 1) * ((s 1 : ℝ) + 1) * ((s 2 : ℝ) + 1)) +
        rate 4 (s 2) J ^ 2 * kS 4 J s * (kConc 4 (s 0) J * kConc 4 (s 2) J) ^ 2 *
          (((s 0 : ℝ) + 1) * ((s 1 : ℝ) + 1) * ((s 2 : ℝ) + 1)) =
        (rate 4 (s 0) J ^ 2 + rate 4 (s 1) J ^ 2 + rate 4 (s 2) J ^ 2) * Wterm J s := by
      unfold Wterm; ring
    rw [eF]
    have hr : rate 4 (s 0) J ^ 2 + rate 4 (s 1) J ^ 2 + rate 4 (s 2) J ^ 2 ≤
        rrR Jlr (s 0) + rrR Jlr (s 1) + rrR Jlr (s 2) :=
      add_le_add (add_le_add (rate_sq_le hJl0 hJlJ _) (rate_sq_le hJl0 hJlJ _)) (rate_sq_le hJl0 hJlJ _)
    have hrr0 : 0 ≤ rrR Jlr (s 0) + rrR Jlr (s 1) + rrR Jlr (s 2) :=
      add_nonneg (add_nonneg (rrR_nonneg Jlr _) (rrR_nonneg Jlr _)) (rrR_nonneg Jlr _)
    have hmain : (rate 4 (s 0) J ^ 2 + rate 4 (s 1) J ^ 2 + rate 4 (s 2) J ^ 2) * Wterm J s ≤
        (rrR Jlr (s 0) + rrR Jlr (s 1) + rrR Jlr (s 2)) * Wterm Jh s :=
      mul_le_mul hr (Wterm_mono hJ.le hJJ s) (Wterm_nonneg hJ.le s) hrr0
    by_cases hc : s 0 ≤ cf.ME ∧ s 1 ≤ cf.ME ∧ s 2 ≤ cf.ME
    · rw [if_pos hc]
      have hm := hnb
      rw [mem_box_iff] at hm
      have hmax : cf.LL < max (max (s 0) (s 1)) (s 2) := by
        rw [hLL, lt_max_iff, lt_max_iff]; omega
      have hcond : condC cf (s 0) (s 1) (s 2) = true := by
        unfold condC
        rw [Bool.and_eq_true, admB_iff]
        exact ⟨hadm, decide_eq_true hmax⟩
      have e : cubeRF cf ks Jl (s 0) (s 1) (s 2) =
          ((umul (rwC cf Jl (s 0) (s 1) (s 2)) (b2C cf ks (s 0) (s 1) (s 2)) : ℤ) : ℝ) / 2 ^ Q := by
        unfold cubeRF; rw [if_pos hcond]
      have hs3 : (![s 0, s 1, s 2] : Fin 3 → ℕ) = s := by funext i; fin_cases i <;> rfl
      have h1 := cube_term_le_r hJh hJl0 hks hrb hc.1 hc.2.1 hc.2.2
      rw [hs3] at h1
      rw [e]; linarith
    · rw [if_neg hc]
      have eW : (rrR Jlr (s 0) + rrR Jlr (s 1) + rrR Jlr (s 2)) * Wterm Jh s =
          RK3 Jlr Jh (s 0) * K1R Jh (s 1) * K3R Jh (s 2) + K3R Jh (s 0) * RK1 Jlr Jh (s 1) * K3R Jh (s 2) +
            K3R Jh (s 0) * K1R Jh (s 1) * RK3 Jlr Jh (s 2) := by
        rw [Wterm_eq]; unfold RK3 RK1; ring
      rw [eW, piecesF_eq (A := RK3 Jlr Jh) (B := K1R Jh) (C := K3R Jh) cf.ME s hc,
        piecesF_eq (A := K3R Jh) (B := RK1 Jlr Jh) (C := K3R Jh) cf.ME s hc,
        piecesF_eq (A := K3R Jh) (B := K1R Jh) (C := RK3 Jlr Jh) cf.ME s hc] at hmain
      linarith

/-- the real bound: Σ_τ |Q R_τ K^{1/2} V 1|² ≤ the weighted cube sum + the three region values -/
theorem rkv_sq_le {cf : Cfg} {ks : Array SI} {Jl : SI} {J Jh Jlr : ℝ} {L : ℕ} (hJ : 0 < J) (hJJ : J ≤ Jh) (hJl0 : 0 < Jlr)
    (hJlJ : Jlr ≤ J) (hLL : cf.LL = L) (hks : ∀ l ≤ cf.ME, (ks[l]!).Mem (kConc 4 l Jh))
    (hrb : ∀ l ≤ cf.ME, (l : ℝ) / Jlr + 1 ≤ ((rbuC cf Jl)[l]! : ℝ) / 2 ^ Q) (hs3 : Summable (K3R Jh))
    (hs1 : Summable (K1R Jh)) (hr3 : Summable (RK3 Jlr Jh)) (hr1 : Summable (RK1 Jlr Jh)) :
    ∑ τ : Fin 3, ‖QL 4 L (RKhalf 4 J τ (Vop 4 J (one 4)))‖ ^ 2 ≤
      (∑ t ∈ range (cf.ME + 1), ∑ h ∈ range (cf.ME + 1), ∑ b ∈ range (cf.ME + 1), cubeRF cf ks Jl t h b) +
        (regS (RK3 Jlr Jh) (K1R Jh) (K3R Jh) cf.ME + regS (K3R Jh) (RK1 Jlr Jh) (K3R Jh) cf.ME +
          regS (K3R Jh) (K1R Jh) (RK3 Jlr Jh) cf.ME) := by
  have hJh : 0 ≤ Jh := le_trans hJ.le hJJ
  have hC : HasSum (fun s : Fin 3 → ℕ => if s 0 ≤ cf.ME ∧ s 1 ≤ cf.ME ∧ s 2 ≤ cf.ME then cubeRF cf ks Jl (s 0) (s 1) (s 2) else 0)
      (∑ t ∈ range (cf.ME + 1), ∑ h ∈ range (cf.ME + 1), ∑ b ∈ range (cf.ME + 1), cubeRF cf ks Jl t h b) :=
    hasSum_cube (fun s => cubeRF cf ks Jl (s 0) (s 1) (s 2)) cf.ME
  have hPA := hasSum_piecesF (RK3_nonneg hJh) (K1R_nonneg hJh) (K3R_nonneg hJh) hr3 hs1 hs3 cf.ME
  have hPB := hasSum_piecesF (K3R_nonneg hJh) (RK1_nonneg hJh) (K3R_nonneg hJh) hs3 hr1 hs3 cf.ME
  have hPC := hasSum_piecesF (K3R_nonneg hJh) (K1R_nonneg hJh) (RK3_nonneg hJh) hs3 hs1 hr3 cf.ME
  have hG := hC.add ((hPA.add hPB).add hPC)
  have hF := ((norm_QL_RKhalf_V_sq_adm4 hJ L 0).add (norm_QL_RKhalf_V_sq_adm4 hJ L 1)).add
    (norm_QL_RKhalf_V_sq_adm4 hJ L 2)
  rw [Fin.sum_univ_three]
  exact hasSum_le (rkv_pt hJ hJJ hJl0 hJlJ hLL hks hrb) hF hG

theorem tail3_le {c a b a' b' : ℝ} (ha : a ≤ a') (hb : b ≤ b') : c + (a + b + a) ≤ c + 2 * a' + b' := by linarith

theorem FrxM_eq (cf : Cfg) (ks : Array SI) (Ja Jl : SI) :
    FrxM 4 cf ks Ja Jl = sumsxC cf (fun l => rrxC Jl l * k3M 4 ks l) (qFrM cf Ja) := rfl
theorem GrxM_eq (cf : Cfg) (ks : Array SI) (Ja Jl : SI) :
    GrxM 4 cf ks Ja Jl = sumsxC cf (fun l => rrxC Jl l * k1M 4 ks l) (qGrM cf Ja) := rfl

/-! ### L5.4: RQb -/

theorem RQb_holds : stmt_RQb := by
  intro iv cf hH hok J hJ
  obtain ⟨hJh, hJ0, hJJ, -, -, -, -, -⟩ := trunc_common hH hJ
  have hks := ks_holds iv cf hH
  have hH' := hH
  obtain ⟨hmod, ⟨⟨he, hhe, _, _⟩, _, _, _⟩, _, _, hpos, hcf⟩ := hH'
  have hLL : cf.LL = iv.L := by unfold Cfg.LL; exact hcf
  have hME : cf.ME = iv.L + 30 := by unfold Cfg.ME; omega
  have hAEX : cf.AEX = iv.L + 89 := by unfold Cfg.AEX; omega
  have hMEA : cf.ME < cf.AEX := by omega
  have hA1 : 1 ≤ cf.AEX := by omega
  have hcl := J0Q_cast iv he
  have hch := hQ_cast iv hhe
  have h2Q : (0 : ℝ) < 2 ^ Q := by positivity
  have hJa : (SI.pt (J0Q iv + hQ iv)).Mem (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv) := by
    have := SI.mem_pt (J0Q iv + hQ iv)
    have e : ((J0Q iv + hQ iv : ℤ) : ℝ) / 2 ^ Q = G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv := by
      push_cast; rw [hcl, hch, ← add_mul, mul_div_assoc, div_self (ne_of_gt h2Q), mul_one]
    rwa [e] at this
  have hJlm : (SI.pt (J0Q iv - hQ iv)).Mem (G2Num.Link5c.J0F iv - G2Num.Link5c.hF iv) := by
    have := SI.mem_pt (J0Q iv - hQ iv)
    have e : ((J0Q iv - hQ iv : ℤ) : ℝ) / 2 ^ Q = G2Num.Link5c.J0F iv - G2Num.Link5c.hF iv := by
      push_cast; rw [hcl, hch, ← sub_mul, mul_div_assoc, div_self (ne_of_gt h2Q), mul_one]
    rwa [e] at this
  have hJl0 : 0 < G2Num.Link5c.J0F iv - G2Num.Link5c.hF iv := by
    have hq : (0 : ℝ) < ((J0Q iv - hQ iv : ℤ) : ℝ) := by exact_mod_cast hpos
    push_cast at hq
    rw [hcl, hch] at hq
    nlinarith
  have hJlJ : G2Num.Link5c.J0F iv - G2Num.Link5c.hF iv ≤ J := hJ.1
  have hlo : 0 < (SI.pt (J0Q iv - hQ iv)).lo := hpos
  unfold tcOf at hok ⊢
  rw [hmod] at hok ⊢
  obtain ⟨hqF, hqFr⟩ := tc_ok4_flagsF _ _ _ _ _ hok
  obtain ⟨hqG, hqGr⟩ := tc_ok4_flagsG _ _ _ _ _ hok
  rw [tc_RQb4]
  set Jh := G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv with hJhd
  set Jlr := G2Num.Link5c.J0F iv - G2Num.Link5c.hF iv with hJlrd
  set ks := ksOf iv cf with hksd
  set Ja := SI.pt (J0Q iv + hQ iv) with hJad
  set Jl := SI.pt (J0Q iv - hQ iv) with hJld
  -- the tail ratios
  have hm2 := mem_m2xM cf
  have hkr := mem_krxM cf hJa
  have hrq := mem_rqxC cf (by omega)
  have hm2R : 0 ≤ m2R cf.AEX := by unfold m2R; positivity
  have hkrR : 0 ≤ krR cf.AEX Jh := by unfold krR; exact div_nonneg hJh.le (by positivity)
  have hrqR : 0 ≤ rqR cf.AEX := by unfold rqR; positivity
  have hqFm : (qFM cf Ja).Mem (m2R cf.AEX * krR cf.AEX Jh * krR cf.AEX Jh * krR cf.AEX Jh) := by
    unfold qFM; exact SI.mem_mul (SI.mem_mul (SI.mem_mul hm2 hkr) hkr) hkr
  have hqGm : (qGM cf Ja).Mem (m2R cf.AEX * krR cf.AEX Jh) := by
    unfold qGM; exact SI.mem_mul hm2 hkr
  have hqFrm : (qFrM cf Ja).Mem (rqR cf.AEX * m2R cf.AEX * krR cf.AEX Jh * krR cf.AEX Jh * krR cf.AEX Jh) := by
    unfold qFrM; exact SI.mem_mul (SI.mem_mul (SI.mem_mul (SI.mem_mul hrq hm2) hkr) hkr) hkr
  have hqGrm : (qGrM cf Ja).Mem (rqR cf.AEX * m2R cf.AEX * krR cf.AEX Jh) := by
    unfold qGrM; exact SI.mem_mul (SI.mem_mul hrq hm2) hkr
  -- the four sums with geometric tails
  obtain ⟨hs3, hX1, X2, hX2m, hX2le⟩ := sumsx_bound (cf := cf) (wf := k3M 4 ks) (q := qFM cf Ja) (a := K3R Jh)
    hMEA (K3R_nonneg hJh.le) (fun l hl => mem_k3M (hks l hl)) hqFm (of_decide_eq_true hqF)
    (mul_nonneg (mul_nonneg (mul_nonneg hm2R hkrR) hkrR) hkrR) (fun l hl => K3R_ratio (A := cf.AEX) hJh le_rfl hl)
  obtain ⟨hs1, hY1, Y2, hY2m, hY2le⟩ := sumsx_bound (cf := cf) (wf := k1M 4 ks) (q := qGM cf Ja) (a := K1R Jh)
    hMEA (K1R_nonneg hJh.le) (fun l hl => mem_k1M (hks l hl)) hqGm (of_decide_eq_true hqG)
    (mul_nonneg hm2R hkrR) (fun l hl => K1R_ratio (A := cf.AEX) hJh le_rfl hl)
  obtain ⟨hr3, hXR1, XR2, hXR2m, hXR2le⟩ := sumsx_bound (cf := cf) (wf := fun l => rrxC Jl l * k3M 4 ks l)
    (q := qFrM cf Ja) (a := RK3 Jlr Jh) hMEA (RK3_nonneg hJh.le)
    (fun l hl => SI.mem_mul (mem_rrxC hJlm hlo l) (mem_k3M (hks l hl))) hqFrm (of_decide_eq_true hqFr)
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hrqR hm2R) hkrR) hkrR) hkrR)
    (fun l hl => rrK3_ratio (A := cf.AEX) hJh le_rfl hJl0 hA1 hl)
  obtain ⟨hr1, hYR1, YR2, hYR2m, hYR2le⟩ := sumsx_bound (cf := cf) (wf := fun l => rrxC Jl l * k1M 4 ks l)
    (q := qGrM cf Ja) (a := RK1 Jlr Jh) hMEA (RK1_nonneg hJh.le)
    (fun l hl => SI.mem_mul (mem_rrxC hJlm hlo l) (mem_k1M (hks l hl))) hqGrm (of_decide_eq_true hqGr)
    (mul_nonneg (mul_nonneg hrqR hm2R) hkrR) (fun l hl => rrK1_ratio (A := cf.AEX) hJh le_rfl hJl0 hA1 hl)
  -- the rate weights of the cube
  have hrb : ∀ l ≤ cf.ME, (l : ℝ) / Jlr + 1 ≤ ((rbuC cf Jl)[l]! : ℝ) / 2 ^ Q := fun l hl => by
    rw [rbuC_get cf Jl hl]
    have h1 : (SI.ofInt (l : ℤ)).Mem (l : ℝ) := by have := SI.mem_ofInt (l : ℤ); push_cast at this; exact this
    exact le_hi_of_mem (SI.mem_add (SI.mem_div h1 hJlm (Or.inl hlo)) mem_one')
  -- the real bound
  have hb := rkv_sq_le (cf := cf) (ks := ks) (Jl := Jl) hJ0 hJJ hJl0 hJlJ hLL (fun l hl => hks l (by omega)) hrb
    hs3 hs1 hr3 hr1
  rw [← s1_cast cf ks Jl, regS_swap (K3R Jh) (K1R Jh) (RK3 Jlr Jh) cf.ME] at hb
  have hX10 : 0 ≤ ∑ l ∈ range (cf.ME + 1), K3R Jh l := Finset.sum_nonneg (fun l _ => K3R_nonneg hJh.le l)
  have hY10 : 0 ≤ ∑ l ∈ range (cf.ME + 1), K1R Jh l := Finset.sum_nonneg (fun l _ => K1R_nonneg hJh.le l)
  have hXR10 : 0 ≤ ∑ l ∈ range (cf.ME + 1), RK3 Jlr Jh l := Finset.sum_nonneg (fun l _ => RK3_nonneg hJh.le l)
  have hYR10 : 0 ≤ ∑ l ∈ range (cf.ME + 1), RK1 Jlr Jh l := Finset.sum_nonneg (fun l _ => RK1_nonneg hJh.le l)
  have hT3 : 0 ≤ ∑' n, K3R Jh (cf.ME + 1 + n) := tsum_nonneg (fun n => K3R_nonneg hJh.le _)
  have hT1 : 0 ≤ ∑' n, K1R Jh (cf.ME + 1 + n) := tsum_nonneg (fun n => K1R_nonneg hJh.le _)
  have hTR3 : 0 ≤ ∑' n, RK3 Jlr Jh (cf.ME + 1 + n) := tsum_nonneg (fun n => RK3_nonneg hJh.le _)
  have hTR1 : 0 ≤ ∑' n, RK1 Jlr Jh (cf.ME + 1 + n) := tsum_nonneg (fun n => RK1_nonneg hJh.le _)
  have hmA : regS (RK3 Jlr Jh) (K1R Jh) (K3R Jh) cf.ME ≤
      regionR (∑ l ∈ range (cf.ME + 1), RK3 Jlr Jh l) XR2 (∑ l ∈ range (cf.ME + 1), K1R Jh l) Y2
        (∑ l ∈ range (cf.ME + 1), K3R Jh l) X2 :=
    regionR_mono hXR10 hTR3 hY10 hT1 hX10 hT3 le_rfl hXR2le le_rfl hY2le le_rfl hX2le
  have hmB : regS (K3R Jh) (RK1 Jlr Jh) (K3R Jh) cf.ME ≤
      regionR (∑ l ∈ range (cf.ME + 1), K3R Jh l) X2 (∑ l ∈ range (cf.ME + 1), RK1 Jlr Jh l) YR2
        (∑ l ∈ range (cf.ME + 1), K3R Jh l) X2 :=
    regionR_mono hX10 hT3 hYR10 hTR1 hX10 hT3 le_rfl hX2le le_rfl hYR2le le_rfl hX2le
  have hle := le_trans hb (tail3_le hmA hmB)
  -- the SI enclosure
  have hregA : (region (FrxM 4 cf ks Ja Jl).1 (GxM 4 cf ks Ja).1 (FxM 4 cf ks Ja).1).Mem
      (regionR (∑ l ∈ range (cf.ME + 1), RK3 Jlr Jh l) XR2 (∑ l ∈ range (cf.ME + 1), K1R Jh l) Y2
        (∑ l ∈ range (cf.ME + 1), K3R Jh l) X2) := by
    rw [FrxM_eq, GxM_eq, FxM_eq]
    unfold region regionR
    exact SI.mem_add (SI.mem_add (SI.mem_mul (SI.mem_mul hXR2m (SI.mem_add hY1 hY2m)) (SI.mem_add hX1 hX2m))
      (SI.mem_mul (SI.mem_mul hXR1 hY2m) (SI.mem_add hX1 hX2m))) (SI.mem_mul (SI.mem_mul hXR1 hY1) hX2m)
  have hregB : (region (FxM 4 cf ks Ja).1 (GrxM 4 cf ks Ja Jl).1 (FxM 4 cf ks Ja).1).Mem
      (regionR (∑ l ∈ range (cf.ME + 1), K3R Jh l) X2 (∑ l ∈ range (cf.ME + 1), RK1 Jlr Jh l) YR2
        (∑ l ∈ range (cf.ME + 1), K3R Jh l) X2) := by
    rw [FxM_eq, GrxM_eq]
    unfold region regionR
    exact SI.mem_add (SI.mem_add (SI.mem_mul (SI.mem_mul hX2m (SI.mem_add hYR1 hYR2m)) (SI.mem_add hX1 hX2m))
      (SI.mem_mul (SI.mem_mul hX1 hYR2m) (SI.mem_add hX1 hX2m))) (SI.mem_mul (SI.mem_mul hX1 hYR1) hX2m)
  have hV := SI.mem_add (SI.mem_add (SI.mem_pt (s01Of 4 cf ks Jl).2) (SI.mem_smulN 2 hregA)) hregB
  have e2 : ((2 : ℤ) : ℝ) = 2 := by norm_num
  rw [e2] at hV
  have hV0 := le_trans (Finset.sum_nonneg (fun τ _ => sq_nonneg ‖QL 4 iv.L (RKhalf 4 J τ (Vop 4 J (one 4)))‖)) hle
  have hhi := le_hi_of_mem (SI.mem_sqrt hV hV0)
  exact le_trans (Real.sqrt_le_sqrt hle) hhi

end G2Num.L5
