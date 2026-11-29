/-
G2Num.L5CTc3 (kernel-only; S4_3,; kS_mono3 and state_sum_le3
generated from L5CTc): betaV3_holds : stmt_betaV3. The weighted state sum is at most sumSq(G, xa)/(2^Q 2^P)²
(state_sum_le3). At the valid grid point d of β (beta_lt_big): for d ≠ 0, norm_QL_Top_vec3 with Λ0 = lamT
(lam_partial_le3) and G_Q(δ) Λ0²/(1 - e^{-2δ}) ≤ con/2^Q (GQ_lam_le_con3); for d = 0, norm_QL_Top_vec0 with
‖K^{1/2} x‖² = Σ_{s ∈ admBox L} k_s ⟪e_s, x⟫² on P_L H (norm_Khalf_PL3) and √κ_Q^tri e^{2J} ≤ con/2^Q (con0_ge).
-/
import G2Num.L5CTb3
import G2Num.L5CTc
import G2Num.L5StmtsV3
import G2S4a.Char3
import G2S4a.MOGen
import G2S4a.TriN3

set_option autoImplicit false

noncomputable section

namespace G2Num.L5

open G2S4a G2Kernel G2Num.PilotF5c Finset MeasureTheory
open scoped InnerProductSpace

theorem tc_kapt3 (cf : Cfg) (ks : Array SI) (BI : BTab) (Ja Jl : SI) :
    (truncConsts 3 cf ks BI Ja Jl).kapt = ks[cf.LL + 1]! * SI.pt (kmaxOf cf ks) := rfl

theorem kS_mono3 {J Jh : ℝ} (hJ : 0 ≤ J) (hJJ : J ≤ Jh) (s : Fin 3 → ℕ) : kS 3 J s ≤ kS 3 Jh s := by
  unfold kS
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  have m := fun l => kConc_mono (N := 3) (by norm_num) l hJ hJJ
  have n := fun l => kConc3_nonneg hJ l
  have nh := fun l => kConc3_nonneg (le_trans hJ hJJ) l
  exact mul_le_mul (mul_le_mul (m _) (m _) (n _) (nh _)) (m _) (n _) (mul_nonneg (nh _) (nh _))

/-- the weighted state sum at the positions of the enumeration -/
theorem state_sum_le3 {L m : ℕ} {e : Fin m → Fin 3 → ℕ} (hE : IsEnum L e) {x : Lp ℝ 2 (mu3 3)} {J δ : ℝ} {Gi xa : Array Int}
    (hJ : 0 ≤ J)
    (hG : ∀ j : Fin m, Real.sqrt (kS 3 J (e j)) * Real.exp (δ * Psi (e j)) ≤ ((Gi[j.val]! : ℤ) : ℝ) / 2 ^ Q)
    (hx : ∀ j : Fin m, |⟪eS 3 (e j), x⟫_ℝ| * 2 ^ P ≤ (xa[j.val]! : ℝ)) :
    ∑ s ∈ admBox L, Real.exp (2 * δ * Psi s) * kS 3 J s * ⟪eS 3 s, x⟫_ℝ ^ 2 ≤
      ((sumSq Gi xa : ℕ) : ℝ) / (2 ^ Q * 2 ^ P) ^ 2 := by
  have h2Q : (0 : ℝ) < 2 ^ Q := by positivity
  have h2P : (0 : ℝ) < 2 ^ P := by positivity
  have hC : (0 : ℝ) < (2 ^ Q * 2 ^ P) ^ 2 := by positivity
  have himg : admBox L = Finset.univ.image e := by
    ext s
    rw [Finset.mem_image]
    constructor
    · intro hs; obtain ⟨i, hi⟩ := (hE.2 s).mp hs; exact ⟨i, Finset.mem_univ _, hi⟩
    · rintro ⟨i, _, hi⟩; exact (hE.2 s).mpr ⟨i, hi⟩
  rw [himg, Finset.sum_image (fun i _ j _ h => hE.1 h)]
  -- the bound at one position
  have hpt : ∀ j : Fin m, Real.exp (2 * δ * Psi (e j)) * kS 3 J (e j) * ⟪eS 3 (e j), x⟫_ℝ ^ 2 ≤
      (if j.val < xa.size then ((((Gi[j.val]! * xa[j.val]!).toNat : ℕ) : ℝ)) ^ 2 / (2 ^ Q * 2 ^ P) ^ 2 else 0) := by
    intro j
    have hk0 := kS_nonneg (N := 3) (by norm_num) hJ (e j)
    have hA0 : 0 ≤ Real.sqrt (kS 3 J (e j)) * Real.exp (δ * Psi (e j)) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
    have hB0 : 0 ≤ |⟪eS 3 (e j), x⟫_ℝ| := abs_nonneg _
    have eq : Real.exp (2 * δ * Psi (e j)) * kS 3 J (e j) * ⟪eS 3 (e j), x⟫_ℝ ^ 2 =
        (Real.sqrt (kS 3 J (e j)) * Real.exp (δ * Psi (e j)) * |⟪eS 3 (e j), x⟫_ℝ|) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hk0, sq_abs, ← Real.exp_nat_mul]
      push_cast
      ring_nf
    rw [eq]
    have hG0 : (0 : ℝ) ≤ ((Gi[j.val]! : ℤ) : ℝ) := by
      have := le_trans hA0 (hG j)
      have := mul_nonneg this h2Q.le
      rwa [div_mul_cancel₀ _ h2Q.ne'] at this
    by_cases hj : j.val < xa.size
    · rw [if_pos hj]
      have hx0 : (0 : ℝ) ≤ (xa[j.val]! : ℝ) := le_trans (mul_nonneg hB0 h2P.le) (hx j)
      have hB : |⟪eS 3 (e j), x⟫_ℝ| ≤ (xa[j.val]! : ℝ) / 2 ^ P := by rw [le_div_iff₀ h2P]; exact hx j
      have hAB : Real.sqrt (kS 3 J (e j)) * Real.exp (δ * Psi (e j)) * |⟪eS 3 (e j), x⟫_ℝ| ≤
          ((Gi[j.val]! : ℤ) : ℝ) / 2 ^ Q * ((xa[j.val]! : ℝ) / 2 ^ P) :=
        mul_le_mul (hG j) hB hB0 (div_nonneg hG0 h2Q.le)
      have hnn : (0 : ℤ) ≤ Gi[j.val]! * xa[j.val]! := by
        have h1 : (0 : ℤ) ≤ Gi[j.val]! := by exact_mod_cast hG0
        have h2 : (0 : ℤ) ≤ xa[j.val]! := by exact_mod_cast hx0
        exact mul_nonneg h1 h2
      have hcast : ((((Gi[j.val]! * xa[j.val]!).toNat : ℕ) : ℝ)) = ((Gi[j.val]! : ℤ) : ℝ) * (xa[j.val]! : ℝ) := by
        rw [show (((Gi[j.val]! * xa[j.val]!).toNat : ℕ) : ℝ) = (((Gi[j.val]! * xa[j.val]!).toNat : ℤ) : ℝ) by norm_cast,
          Int.toNat_of_nonneg hnn]
        push_cast; ring
      rw [hcast]
      have hR : ((Gi[j.val]! : ℤ) : ℝ) / 2 ^ Q * ((xa[j.val]! : ℝ) / 2 ^ P) =
          ((Gi[j.val]! : ℤ) : ℝ) * (xa[j.val]! : ℝ) / (2 ^ Q * 2 ^ P) := by
        rw [div_mul_div_comm]
      rw [hR] at hAB
      rw [← div_pow]
      exact pow_le_pow_left₀ (mul_nonneg hA0 hB0) hAB 2
    · rw [if_neg hj]
      have h0 : xa[j.val]! = 0 := by rw [getElem!_neg xa j.val hj]; rfl
      have hx' := hx j
      rw [h0] at hx'
      push_cast at hx'
      have hB : |⟪eS 3 (e j), x⟫_ℝ| = 0 := by
        have := mul_nonneg hB0 h2P.le
        have h3 : |⟪eS 3 (e j), x⟫_ℝ| * 2 ^ P = 0 := le_antisymm hx' this
        rcases mul_eq_zero.mp h3 with h | h
        · exact h
        · exact absurd h h2P.ne'
      rw [hB, mul_zero]; norm_num
  calc ∑ j : Fin m, Real.exp (2 * δ * Psi (e j)) * kS 3 J (e j) * ⟪eS 3 (e j), x⟫_ℝ ^ 2
      ≤ ∑ j : Fin m, (if j.val < xa.size then ((((Gi[j.val]! * xa[j.val]!).toNat : ℕ) : ℝ)) ^ 2 / (2 ^ Q * 2 ^ P) ^ 2
          else 0) := Finset.sum_le_sum (fun j _ => hpt j)
    _ = ∑ n ∈ range m, (if n < xa.size then ((((Gi[n]! * xa[n]!).toNat : ℕ) : ℝ)) ^ 2 / (2 ^ Q * 2 ^ P) ^ 2 else 0) :=
        Fin.sum_univ_eq_sum_range (fun n => if n < xa.size then ((((Gi[n]! * xa[n]!).toNat : ℕ) : ℝ)) ^ 2 /
          (2 ^ Q * 2 ^ P) ^ 2 else 0) m
    _ = ∑ n ∈ (range m).filter (fun n => n < xa.size), ((((Gi[n]! * xa[n]!).toNat : ℕ) : ℝ)) ^ 2 / (2 ^ Q * 2 ^ P) ^ 2 :=
        (Finset.sum_filter _ _).symm
    _ ≤ ∑ n ∈ range xa.size, ((((Gi[n]! * xa[n]!).toNat : ℕ) : ℝ)) ^ 2 / (2 ^ Q * 2 ^ P) ^ 2 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro n hn
          rw [Finset.mem_filter] at hn
          exact Finset.mem_range.mpr hn.2
        · intro n _ _; positivity
    _ = ((sumSq Gi xa : ℕ) : ℝ) / (2 ^ Q * 2 ^ P) ^ 2 := by rw [sumSq_cast, Finset.sum_div]

/-- the e_s, s ∈ admBox L, are orthonormal at N = 3 -/
theorem orthonormal_eS3a (hR3 : ∀ L, hRecoupling3 G2Num.Link.sixjR G2Num.Link.three0R L) (L : ℕ) :
    Orthonormal ℝ (fun s : admBox L => eS 3 s) :=
  ⟨fun s => norm_eS3_adm G2Num.Link.sixjR G2Num.Link.three0R hR3 (Finset.mem_filter.mp s.2).2,
    fun s s' hss' => inner_eS_of_ne (by norm_num) (fun h => hss' (Subtype.ext h))⟩

/-- ‖K^{1/2} x‖² is the state sum for x ∈ P_L H at N = 3 -/
theorem norm_Khalf_PL3 (hR3 : ∀ L, hRecoupling3 G2Num.Link.sixjR G2Num.Link.three0R L) {J : ℝ} (hJ : 0 < J) (L : ℕ)
    (x : Lp ℝ 2 (mu3 3)) (hx : x ∈ Hinv 3) (hPx : PL 3 L x = x) :
    ‖Khalf 3 J x‖ = Real.sqrt (∑ s ∈ admBox L, kS 3 J s * ⟪eS 3 s, x⟫_ℝ ^ 2) := by
  have hMO : ∀ s F, F ∈ Hinv 3 → PiS 3 s F = F → F = ⟪eS 3 s, F⟫_ℝ • eS 3 s := by
    intro s F hF hPF
    by_cases ha : adm (s 0) (s 1) (s 2)
    · exact hPF.symm.trans (mult3 G2Num.Link.sixjR G2Num.Link.three0R hR3 s ha F hF)
    · have h0 : PiS 3 s F = 0 := hAdmVanish_of_hRecoupling3 G2Num.Link.sixjR G2Num.Link.three0R hR3 s F hF ha
      rw [hPF] at h0
      rw [h0, inner_zero_right, zero_smul]
  have hsum := PL_eq_sum_of_MO (N := 3) (by norm_num) hMO (fun s hs => Theta3_eq_zero_of_not_adm s hs) L x hx
  rw [hPx] at hsum
  have hK : Khalf 3 J x = ∑ s ∈ admBox L, (⟪eS 3 s, x⟫_ℝ * Real.sqrt (kS 3 J s)) • eS 3 s := by
    conv_lhs => rw [hsum]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [map_smul, Khalf_eS (by norm_num) hJ s, smul_smul]
  have hnorm : ‖∑ s ∈ admBox L, (⟪eS 3 s, x⟫_ℝ * Real.sqrt (kS 3 J s)) • eS 3 s‖ ^ 2 =
      ∑ s ∈ admBox L, kS 3 J s * ⟪eS 3 s, x⟫_ℝ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl (fun s hs => ?_)
    rw [inner_sum, Finset.sum_eq_single s]
    · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        norm_eS3_adm G2Num.Link.sixjR G2Num.Link.three0R hR3 (Finset.mem_filter.mp hs).2]
      have hk := Real.sq_sqrt (kS_nonneg (N := 3) (by norm_num) hJ.le s)
      calc ⟪eS 3 s, x⟫_ℝ * Real.sqrt (kS 3 J s) * (⟪eS 3 s, x⟫_ℝ * Real.sqrt (kS 3 J s) * 1 ^ 2)
          = Real.sqrt (kS 3 J s) ^ 2 * ⟪eS 3 s, x⟫_ℝ ^ 2 := by ring
        _ = kS 3 J s * ⟪eS 3 s, x⟫_ℝ ^ 2 := by rw [hk]
    · intro t _ hts
      rw [real_inner_smul_left, real_inner_smul_right, inner_eS_of_ne (by norm_num) (Ne.symm hts)]
      ring
    · intro hs'
      exact absurd hs hs'
  rw [hK, ← hnorm, Real.sqrt_sq (norm_nonneg _)]

/-! ### L5.4 at N = 3: the vec-mode β -/

theorem betaV3_holds : stmt_betaV3 := by
  intro hR3 h3 iv cf st m e hH hok hsg hE hSt J hJ x hx hPx xa hxa hbig
  obtain ⟨hJh, hJ0, hJJ, -, hkap, -, hkapQ, hkm0⟩ := trunc_common3 hH hJ
  have hks := ks3_holds iv cf hH
  have hH' := hH
  obtain ⟨hmod, ⟨⟨he, hhe, _, _⟩, _, _, _⟩, _, _, _, hcf⟩ := hH'
  have hLL : cf.LL = iv.L := by unfold Cfg.LL; exact hcf
  have hPE : cf.PE = iv.L + 59 := by unfold Cfg.PE; omega
  have hAEX : cf.AEX = iv.L + 89 := by unfold Cfg.AEX; omega
  have hcl := J0Q_cast iv he
  have hch := hQ_cast iv hhe
  have h2Q : (0 : ℝ) < 2 ^ Q := by positivity
  have h2P : (0 : ℝ) < 2 ^ P := by positivity
  have hJa : (SI.pt (J0Q iv + hQ iv)).Mem (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv) := by
    have := SI.mem_pt (J0Q iv + hQ iv)
    have e : ((J0Q iv + hQ iv : ℤ) : ℝ) / 2 ^ Q = G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv := by
      push_cast; rw [hcl, hch, ← add_mul, mul_div_assoc, div_self (ne_of_gt h2Q), mul_one]
    rwa [e] at this
  have hkapt : (tcOf iv cf).kapt.Mem
      (kConc 3 (iv.L + 1) (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv) * ((kmaxOf cf (ksOf iv cf) : ℝ) / 2 ^ Q)) := by
    unfold tcOf; rw [hmod, tc_kapt3]; exact hkap
  -- the valid grid point of β
  obtain ⟨i, hi, hvi, hbeta⟩ := beta_lt_big hbig
  unfold ctOfL at hi hvi hbeta ⊢
  rw [hmod] at hi hvi hbeta ⊢
  rw [hbeta]
  rw [mkCT_con_size] at hi
  rw [mkCT_valid_get _ _ _ _ _ _ _ hi] at hvi
  unfold betaTerm
  rw [mkCT_con_get _ _ _ _ _ _ _ hi, mkCT_G_get _ _ _ _ _ _ _ hi]
  set Jh := G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv with hJhd
  set ks := ksOf iv cf with hksd
  set Ja := SI.pt (J0Q iv + hQ iv) with hJad
  set d := (unpackI iv.grid)[i]! with hd
  have hdn : (0 : ℤ) ≤ d := unpackI_nonneg iv.grid hsg i
  have hd0 : (0 : ℝ) ≤ (d : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast hdn) h2Q.le
  have hkaptR0 : 0 ≤ kConc 3 (iv.L + 1) Jh * ((kmaxOf cf ks : ℝ) / 2 ^ Q) :=
    mul_nonneg (kConc3_nonneg hJh.le _) (div_nonneg hkm0 h2Q.le)
  have hS0 : S0op 3 J x = Top 3 J x := by
    unfold S0op
    rw [ContinuousLinearMap.comp_apply, PH_of_mem x hx]
  -- the state sum
  have hGj : ∀ j : Fin m, Real.sqrt (kS 3 J (e j)) * Real.exp (((d : ℝ) / 2 ^ Q) * Psi (e j)) ≤
      (((ctG cf ks st d)[j.val]! : ℤ) : ℝ) / 2 ^ Q := by
    intro j
    obtain ⟨hjt, _, _, hej⟩ := hSt j
    have hin : e j ∈ admBox iv.L := (hE.2 (e j)).mpr ⟨j, rfl⟩
    have hbox : e j ∈ G2S4a.box iv.L := (Finset.mem_filter.mp hin).1
    rw [mem_box_iff] at hbox
    rw [hej] at hbox
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hbox
    have hksL : ∀ l ≤ cf.LL, (ks[l]!).Mem (kConc 3 l Jh) := fun l hl => hks l (by omega)
    have hg := ctG_ge3 (cf := cf) (ks := ks) (st := st) (d := d) hJh.le hksL hjt (by omega) (by omega) (by omega)
    rw [← hej] at hg
    have hmono : Real.sqrt (kS 3 J (e j)) ≤ Real.sqrt (kS 3 Jh (e j)) :=
      Real.sqrt_le_sqrt (kS_mono3 hJ0.le hJJ (e j))
    exact le_trans (mul_le_mul_of_nonneg_right hmono (Real.exp_pos _).le) hg
  have hsum := state_sum_le3 hE hJ0.le hGj hxa
  have hsq : Real.sqrt (∑ s ∈ admBox iv.L, Real.exp (2 * ((d : ℝ) / 2 ^ Q) * Psi s) * kS 3 J s * ⟪eS 3 s, x⟫_ℝ ^ 2) ≤
      ((ceilSqrt (sumSq (ctG cf ks st d) xa) : ℕ) : ℝ) / (2 ^ Q * 2 ^ P) := by
    have h1 := Real.sqrt_le_sqrt hsum
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by positivity)] at h1
    exact le_trans h1 (div_le_div_of_nonneg_right (SI.sqrt_le_ceilSqrt _) (by positivity))
  -- the main bound: d = 0 by norm_QL_Top_vec0, d ≠ 0 by norm_QL_Top_vec3
  have hmain : ‖QL 3 iv.L (S0op 3 J x)‖ ≤ ((ctCon 3 cf ks (tcOf iv cf).kapt Ja d : ℤ) : ℝ) / 2 ^ Q *
      (((ceilSqrt (sumSq (ctG cf ks st d) xa) : ℕ) : ℝ) / (2 ^ Q * 2 ^ P)) := by
    rw [hS0]
    by_cases hdz : d = 0
    · have hv0 : ctValid 3 cf Ja 0 = true := by rw [← hdz]; exact hvi
      have hc := con0_ge (cf := cf) (ks := ks) (L := iv.L) hv0 hkapt hkaptR0 hkapQ hJa hJJ
      rw [← hdz] at hc
      have hT0 := norm_QL_Top_vec0 (N := 3) (by norm_num) hJ0
        (hAdmVanish_of_hRecoupling3 G2Num.Link.sixjR G2Num.Link.three0R hR3) iv.L x hx
      have hK := norm_Khalf_PL3 hR3 hJ0 iv.L x hx hPx
      have hsq0 : Real.sqrt (∑ s ∈ admBox iv.L, kS 3 J s * ⟪eS 3 s, x⟫_ℝ ^ 2) ≤
          ((ceilSqrt (sumSq (ctG cf ks st d) xa) : ℕ) : ℝ) / (2 ^ Q * 2 ^ P) := by
        have e0 : ∀ s : Fin 3 → ℕ, Real.exp (2 * ((d : ℝ) / 2 ^ Q) * Psi s) * kS 3 J s * ⟪eS 3 s, x⟫_ℝ ^ 2 =
            kS 3 J s * ⟪eS 3 s, x⟫_ℝ ^ 2 := by
          intro s; rw [hdz]; simp
        simp only [e0] at hsq
        exact hsq
      have hc0 : 0 ≤ ((ctCon 3 cf ks (tcOf iv cf).kapt Ja d : ℤ) : ℝ) / 2 ^ Q :=
        le_trans (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) hc
      rw [hK] at hT0
      exact le_trans hT0 (mul_le_mul hc hsq0 (Real.sqrt_nonneg _) hc0)
    · have hdpos : 0 < (d : ℝ) / 2 ^ Q := by
        have : (0 : ℤ) < d := lt_of_le_of_ne hdn (Ne.symm hdz)
        exact div_pos (by exact_mod_cast this) h2Q
      have hflag : (ctQQ 3 cf Ja (expI (SI.smulN 2 (SI.pt d)))).hi < SQ := by
        unfold ctValid at hvi
        have := (Bool.and_eq_true _ _).mp hvi
        exact of_decide_eq_true this.1
      have he2 : (expI (SI.smulN 2 (SI.pt d))).Mem (Real.exp (2 * ((d : ℝ) / 2 ^ Q))) := by
        have := mem_expI (SI.mem_smulN 2 (SI.mem_pt d))
        push_cast at this
        exact this
      have hq := ctQQ_mem3 (cf := cf) hJa he2
      have hq1 := lt_one_of_mem hq hflag
      have hq0 : 0 ≤ (2 * (cf.PE : ℝ) + 3) / (2 * (cf.PE : ℝ) + 1) * Jh / (2 * (cf.PE : ℝ) + 2) *
          Real.exp (2 * ((d : ℝ) / 2 ^ Q)) := by
        have := (Real.exp_pos (2 * ((d : ℝ) / 2 ^ Q))).le
        have := hJh.le
        positivity
      have hksPE : ∀ p ≤ cf.PE, (ks[p]!).Mem (kConc 3 p Jh) := fun p hp => hks p (by omega)
      have hlam := ctLamT_mem3 (cf := cf) (ks := ks) (d := d) hJa hksPE hflag
      have hrat : ∀ l, cf.PE ≤ l → ctA3 (Real.exp (2 * ((d : ℝ) / 2 ^ Q))) Jh (l + 1) ≤
          ((2 * (cf.PE : ℝ) + 3) / (2 * (cf.PE : ℝ) + 1) * Jh / (2 * (cf.PE : ℝ) + 2) *
            Real.exp (2 * ((d : ℝ) / 2 ^ Q))) * ctA3 (Real.exp (2 * ((d : ℝ) / 2 ^ Q))) Jh l :=
        fun l hl => ctA3_ratio hJh (Real.exp_pos _).le hl
      have hΛ := lam_partial_le3 (J := J) hJ0 hJJ hq0 hq1 hrat
      have hlamR0 : 0 ≤ ∑ p ∈ range (cf.PE + 1), ctA3 (Real.exp (2 * ((d : ℝ) / 2 ^ Q))) Jh p +
          ctA3 (Real.exp (2 * ((d : ℝ) / 2 ^ Q))) Jh cf.PE *
            ((2 * (cf.PE : ℝ) + 3) / (2 * (cf.PE : ℝ) + 1) * Jh / (2 * (cf.PE : ℝ) + 2) *
              Real.exp (2 * ((d : ℝ) / 2 ^ Q))) /
            (1 - (2 * (cf.PE : ℝ) + 3) / (2 * (cf.PE : ℝ) + 1) * Jh / (2 * (cf.PE : ℝ) + 2) *
              Real.exp (2 * ((d : ℝ) / 2 ^ Q))) := by
        have h1 : 0 ≤ ∑ p ∈ range (cf.PE + 1), ctA3 (Real.exp (2 * ((d : ℝ) / 2 ^ Q))) Jh p :=
          Finset.sum_nonneg (fun p _ => ctA3_nonneg (Real.exp_pos _).le hJh.le p)
        have h2 := ctA3_nonneg (Real.exp_pos (2 * ((d : ℝ) / 2 ^ Q))).le hJh.le cf.PE
        have h3 : 0 < 1 - (2 * (cf.PE : ℝ) + 3) / (2 * (cf.PE : ℝ) + 1) * Jh / (2 * (cf.PE : ℝ) + 2) *
            Real.exp (2 * ((d : ℝ) / 2 ^ Q)) := sub_pos.mpr hq1
        exact add_nonneg h1 (div_nonneg (mul_nonneg h2 hq0) h3.le)
      have hcon := GQ_lam_le_con3 (J := J) (L := iv.L) hLL hvi hdz hkapt hkaptR0 hkapQ hlam hlamR0 le_rfl
      have hTop := norm_QL_Top_vec3 G2Num.Link.sixjR G2Num.Link.three0R hR3 h3 hJ0 hdpos iv.L _ hΛ x hx hPx
      have hGQ0 : 0 ≤ GQ 3 J ((d : ℝ) / 2 ^ Q) iv.L *
          ((∑ p ∈ range (cf.PE + 1), ctA3 (Real.exp (2 * ((d : ℝ) / 2 ^ Q))) Jh p +
            ctA3 (Real.exp (2 * ((d : ℝ) / 2 ^ Q))) Jh cf.PE *
              ((2 * (cf.PE : ℝ) + 3) / (2 * (cf.PE : ℝ) + 1) * Jh / (2 * (cf.PE : ℝ) + 2) *
                Real.exp (2 * ((d : ℝ) / 2 ^ Q))) /
              (1 - (2 * (cf.PE : ℝ) + 3) / (2 * (cf.PE : ℝ) + 1) * Jh / (2 * (cf.PE : ℝ) + 2) *
                Real.exp (2 * ((d : ℝ) / 2 ^ Q)))) ^ 2 / (1 - Real.exp (-(2 * ((d : ℝ) / 2 ^ Q))))) := by
        have hD : 0 < 1 - Real.exp (-(2 * ((d : ℝ) / 2 ^ Q))) := by
          have h := Real.exp_lt_exp.mpr (show -(2 * ((d : ℝ) / 2 ^ Q)) < 0 by linarith)
          rw [Real.exp_zero] at h
          linarith
        exact mul_nonneg (GQ_nonneg 3 J _ iv.L) (div_nonneg (sq_nonneg _) hD.le)
      exact le_trans hTop (mul_le_mul hcon hsq (Real.sqrt_nonneg _) (le_trans hGQ0 hcon))
  have hcd := le_cdiv (ctCon 3 cf ks (tcOf iv cf).kapt Ja d * ((ceilSqrt (sumSq (ctG cf ks st d) xa) : ℕ) : ℤ)) (SQ * SP)
    (mul_pos SQ_pos SP_pos)
  have hfin : ((ctCon 3 cf ks (tcOf iv cf).kapt Ja d : ℤ) : ℝ) / 2 ^ Q *
      (((ceilSqrt (sumSq (ctG cf ks st d) xa) : ℕ) : ℝ) / (2 ^ Q * 2 ^ P)) =
      (((ctCon 3 cf ks (tcOf iv cf).kapt Ja d * ((ceilSqrt (sumSq (ctG cf ks st d) xa) : ℕ) : ℤ) : ℤ) : ℝ) /
        ((SQ * SP : ℤ) : ℝ)) / 2 ^ Q := by
    push_cast
    rw [SQ_cast, SP_cast]
    ring
  rw [hfin] at hmain
  exact le_trans hmain (div_le_div_of_nonneg_right hcd h2Q.le)

end G2Num.L5

#print axioms G2Num.L5.norm_Khalf_PL3
#print axioms G2Num.L5.betaV3_holds
