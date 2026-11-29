/-
G2Num.L5QbH (kernel-only; L5.4 for core 5c, model 4, Qb, part H): `Qb_holds : stmt_Qb`. Over the interval the admissible boundary
term at J is at most its value at J0 + h (Wterm_mono); inside the cube [0, ME]³ it is at most the core's b2/2^Q (cube_term_le), outside
it splits into the three product pieces (split_pieces), whose sums give the region value of the low and tail sums (hasSum_pieces).
The low sums are enclosed by the core's folds, the tails by gtail (tail ratio < 1 by the flags of ok), so ‖Q_L b‖² is at most a
value enclosed by s0 + region(Fx, Gx, Fx), and ‖Q_L b‖ by its square root.
-/
import G2Num.L5QbG

noncomputable section

namespace G2Num.L5

open G2S4a G2Kernel G2Num.PilotF5c Finset

theorem ite_nonneg_of {p : Prop} [Decidable p] {a : ℝ} (h : p → 0 ≤ a) : 0 ≤ (if p then a else 0) := by
  by_cases hp : p
  · simp only [hp, if_true]; exact h hp
  · simp only [hp, if_false, le_refl]

/-- the cube term of the core's s0 as a real number -/
def cubeF (cf : Cfg) (ks : Array SI) (t h b : ℕ) : ℝ :=
  if condC cf t h b = true then ((b2C cf ks t h b : ℤ) : ℝ) / 2 ^ Q else 0

theorem cubeF_nonneg {cf : Cfg} {ks : Array SI} {J Jh : ℝ} (hJ : 0 ≤ J) (hJJ : J ≤ Jh)
    (hks : ∀ l ≤ cf.ME, (ks[l]!).Mem (kConc 4 l Jh)) {t h b : ℕ} (ht : t ≤ cf.ME) (hh : h ≤ cf.ME) (hb : b ≤ cf.ME) :
    0 ≤ cubeF cf ks t h b := by
  unfold cubeF
  exact ite_nonneg_of (fun _ => le_trans (Wterm_nonneg hJ _) (cube_term_le hJ hJJ hks ht hh hb))

/-- the pointwise bound of the admissible boundary term: cube part plus the three pieces at J0 + h -/
theorem bvec_pt {cf : Cfg} {ks : Array SI} {J Jh : ℝ} {L : ℕ} (hJ : 0 < J) (hJJ : J ≤ Jh) (hLL : cf.LL = L)
    (hks : ∀ l ≤ cf.ME, (ks[l]!).Mem (kConc 4 l Jh)) (s : Fin 3 → ℕ) :
    (if s ∈ G2S4a.box L ∨ ¬ adm (s 0) (s 1) (s 2) then 0 else Wterm J s) ≤
      (if s 0 ≤ cf.ME ∧ s 1 ≤ cf.ME ∧ s 2 ≤ cf.ME then cubeF cf ks (s 0) (s 1) (s 2) else 0) +
        (highI (K3R Jh) cf.ME (s 0) * K1R Jh (s 1) * K3R Jh (s 2) +
          lowI (K3R Jh) cf.ME (s 0) * highI (K1R Jh) cf.ME (s 1) * K3R Jh (s 2) +
          lowI (K3R Jh) cf.ME (s 0) * lowI (K1R Jh) cf.ME (s 1) * highI (K3R Jh) cf.ME (s 2)) := by
  have hJh : 0 ≤ Jh := le_trans hJ.le hJJ
  have hc0 : 0 ≤ (if s 0 ≤ cf.ME ∧ s 1 ≤ cf.ME ∧ s 2 ≤ cf.ME then cubeF cf ks (s 0) (s 1) (s 2) else 0) :=
    ite_nonneg_of (fun hc => cubeF_nonneg hJ.le hJJ hks hc.1 hc.2.1 hc.2.2)
  have hp0 := pieces_nonneg (K3R_nonneg hJh) (K1R_nonneg hJh) (K3R_nonneg hJh) cf.ME s
  by_cases hin : s ∈ G2S4a.box L ∨ ¬ adm (s 0) (s 1) (s 2)
  · rw [if_pos hin]; linarith
  · rw [if_neg hin]
    have hnb : s ∉ G2S4a.box L := fun h => hin (Or.inl h)
    have hadm : adm (s 0) (s 1) (s 2) := by
      by_contra h
      exact hin (Or.inr h)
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
      have e : cubeF cf ks (s 0) (s 1) (s 2) = ((b2C cf ks (s 0) (s 1) (s 2) : ℤ) : ℝ) / 2 ^ Q := by
        unfold cubeF; rw [if_pos hcond]
      have hs3 : (![s 0, s 1, s 2] : Fin 3 → ℕ) = s := by funext i; fin_cases i <;> rfl
      have h1 := cube_term_le hJ.le hJJ hks hc.1 hc.2.1 hc.2.2
      rw [hs3] at h1
      rw [e]; linarith
    · rw [if_neg hc]
      have hW := Wterm_mono hJ.le hJJ s
      rw [Wterm_eq Jh s, split_pieces (K3R Jh) (K1R Jh) (K3R Jh) cf.ME s hc] at hW
      linarith

/-- the three pieces of a product of nonnegative summable sequences sum to the region value of their low and tail sums -/
theorem hasSum_pieces {A B C : ℕ → ℝ} (hA : ∀ l, 0 ≤ A l) (hB : ∀ l, 0 ≤ B l) (hC : ∀ l, 0 ≤ C l)
    (sA : Summable A) (sB : Summable B) (sC : Summable C) (ME : ℕ) :
    HasSum (fun s : Fin 3 → ℕ => highI A ME (s 0) * B (s 1) * C (s 2) + lowI A ME (s 0) * highI B ME (s 1) * C (s 2) +
        lowI A ME (s 0) * lowI B ME (s 1) * highI C ME (s 2))
      (regionR (∑ l ∈ range (ME + 1), A l) (∑' n, A (ME + 1 + n)) (∑ l ∈ range (ME + 1), B l) (∑' n, B (ME + 1 + n))
        (∑ l ∈ range (ME + 1), C l) (∑' n, C (ME + 1 + n))) := by
  have hP1 := hasSum_prod3 (summable_highI hA sA ME) sB sC (highI_nonneg hA ME) hB hC
  have hP2 := hasSum_prod3 (summable_lowI hA sA ME) (summable_highI hB sB ME) sC (lowI_nonneg hA ME)
    (highI_nonneg hB ME) hC
  have hP3 := hasSum_prod3 (summable_lowI hA sA ME) (summable_lowI hB sB ME) (summable_highI hC sC ME)
    (lowI_nonneg hA ME) (lowI_nonneg hB ME) (highI_nonneg hC ME)
  have h := (hP1.add hP2).add hP3
  convert h using 1
  rw [tsum_split hB sB ME, tsum_split hC sC ME, tsum_lowI A ME, tsum_lowI B ME, tsum_lowI C ME, tsum_highI sA ME,
    tsum_highI sB ME, tsum_highI sC ME]
  unfold regionR; ring

/-- the real bound: ‖Q_L b‖² ≤ the cube sum + the region value of the low and tail sums at J0 + h -/
theorem bvec_sq_le {cf : Cfg} {ks : Array SI} {J Jh : ℝ} {L : ℕ} (hJ : 0 < J) (hJJ : J ≤ Jh) (hLL : cf.LL = L)
    (hks : ∀ l ≤ cf.ME, (ks[l]!).Mem (kConc 4 l Jh)) (hs3 : Summable (K3R Jh)) (hs1 : Summable (K1R Jh)) :
    ‖QL 4 L (bvec 4 J)‖ ^ 2 ≤
      (∑ t ∈ range (cf.ME + 1), ∑ h ∈ range (cf.ME + 1), ∑ b ∈ range (cf.ME + 1), cubeF cf ks t h b) +
        regionR (∑ l ∈ range (cf.ME + 1), K3R Jh l) (∑' n, K3R Jh (cf.ME + 1 + n))
          (∑ l ∈ range (cf.ME + 1), K1R Jh l) (∑' n, K1R Jh (cf.ME + 1 + n))
          (∑ l ∈ range (cf.ME + 1), K3R Jh l) (∑' n, K3R Jh (cf.ME + 1 + n)) := by
  have hJh : 0 ≤ Jh := le_trans hJ.le hJJ
  have hC : HasSum (fun s : Fin 3 → ℕ => if s 0 ≤ cf.ME ∧ s 1 ≤ cf.ME ∧ s 2 ≤ cf.ME then cubeF cf ks (s 0) (s 1) (s 2) else 0)
      (∑ t ∈ range (cf.ME + 1), ∑ h ∈ range (cf.ME + 1), ∑ b ∈ range (cf.ME + 1), cubeF cf ks t h b) :=
    hasSum_cube (fun s => cubeF cf ks (s 0) (s 1) (s 2)) cf.ME
  have hP := hasSum_pieces (K3R_nonneg hJh) (K1R_nonneg hJh) (K3R_nonneg hJh) hs3 hs1 hs3 cf.ME
  have hG := hC.add hP
  have hF := norm_QL_bvec_sq_adm4 hJ L
  exact hasSum_le (bvec_pt hJ hJJ hLL hks) hF hG

/-! ### the SI sums -/

theorem FxM_eq (cf : Cfg) (ks : Array SI) (Ja : SI) : FxM 4 cf ks Ja = sumsxC cf (k3M 4 ks) (qFM cf Ja) := rfl
theorem GxM_eq (cf : Cfg) (ks : Array SI) (Ja : SI) : GxM 4 cf ks Ja = sumsxC cf (k1M 4 ks) (qGM cf Ja) := rfl

theorem sumsxC_lo (cf : Cfg) (wf : ℕ → SI) (q : SI) :
    (sumsxC cf wf q).1.1 = (Array.range (cf.ME + 1)).foldl (fun acc l => acc + wf l) SI.zero := rfl

theorem sumsxC_tl (cf : Cfg) (wf : ℕ → SI) (q : SI) :
    (sumsxC cf wf q).1.2 = (gtail ((Array.range (cf.AEX - cf.ME)).map (fun i => wf (cf.ME + 1 + i))) q).1 := rfl

/-- the core's sums with a geometric tail: the sequence is summable, the fold encloses its low sum, and gtail encloses a value at
least its tail beyond ME -/
theorem sumsx_bound {cf : Cfg} {wf : ℕ → SI} {q : SI} {a : ℕ → ℝ} {qr : ℝ} (hME : cf.ME < cf.AEX)
    (ha : ∀ l, 0 ≤ a l) (hw : ∀ l ≤ cf.AEX, (wf l).Mem (a l)) (hq : q.Mem qr) (hflag : q.hi < SQ) (hq0 : 0 ≤ qr)
    (hr : ∀ l, cf.AEX ≤ l → a (l + 1) ≤ qr * a l) :
    Summable a ∧ (sumsxC cf wf q).1.1.Mem (∑ l ∈ range (cf.ME + 1), a l) ∧
      ∃ X2 : ℝ, (sumsxC cf wf q).1.2.Mem X2 ∧ ∑' n, a (cf.ME + 1 + n) ≤ X2 := by
  have hq1 := lt_one_of_mem hq hflag
  obtain ⟨hs, htl, -⟩ := tail_bound (a := a) (q := qr) hME ha hq0 hq1 hr
  refine ⟨hs, ?_, ?_⟩
  · rw [sumsxC_lo]
    exact mem_range_fold (cf.ME + 1) wf a (fun l hl => hw l (by omega))
  · have hm : 0 < cf.AEX - cf.ME := by omega
    have hg := mem_gtail hm (fun i => wf (cf.ME + 1 + i)) (fun i => a (cf.ME + 1 + i)) (fun i hi => hw _ (by omega)) hq hflag
    refine ⟨∑ i ∈ range (cf.AEX - cf.ME), a (cf.ME + 1 + i) + a (cf.ME + 1 + (cf.AEX - cf.ME - 1)) * qr / (1 - qr), ?_, ?_⟩
    · rw [sumsxC_tl]; exact hg
    · rw [show cf.ME + 1 + (cf.AEX - cf.ME - 1) = cf.AEX by omega, mul_div_assoc]; exact htl

/-! ### L5.4: Qb -/

theorem Qb_holds : stmt_Qb := by
  intro iv cf hH hok J hJ
  obtain ⟨hJh, hJ0, hJJ, -, -, -, -, -⟩ := trunc_common hH hJ
  have hks := ks_holds iv cf hH
  have hH' := hH
  obtain ⟨hmod, ⟨⟨he, hhe, _, _⟩, _, _, _⟩, _, _, _, hcf⟩ := hH'
  have hLL : cf.LL = iv.L := by unfold Cfg.LL; exact hcf
  have hME : cf.ME = iv.L + 30 := by unfold Cfg.ME; omega
  have hAEX : cf.AEX = iv.L + 89 := by unfold Cfg.AEX; omega
  have hMEA : cf.ME < cf.AEX := by omega
  have hcl := J0Q_cast iv he
  have hch := hQ_cast iv hhe
  have hJa : (SI.pt (J0Q iv + hQ iv)).Mem (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv) := by
    have := SI.mem_pt (J0Q iv + hQ iv)
    have e : ((J0Q iv + hQ iv : ℤ) : ℝ) / 2 ^ Q = G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv := by
      push_cast; rw [hcl, hch]; field_simp
    rwa [e] at this
  unfold tcOf at hok ⊢
  rw [hmod] at hok ⊢
  obtain ⟨hqF, -⟩ := tc_ok4_flagsF _ _ _ _ _ hok
  obtain ⟨hqG, -⟩ := tc_ok4_flagsG _ _ _ _ _ hok
  rw [tc_Qb4]
  set Jh := G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv with hJhd
  set ks := ksOf iv cf with hksd
  set Ja := SI.pt (J0Q iv + hQ iv) with hJad
  set Jl := SI.pt (J0Q iv - hQ iv) with hJld
  -- the tail ratios
  have hm2 := mem_m2xM cf
  have hkr := mem_krxM cf hJa
  have hm2R : 0 ≤ m2R cf.AEX := by unfold m2R; positivity
  have hkrR : 0 ≤ krR cf.AEX Jh := by unfold krR; have := hJh.le; positivity
  have hqFm : (qFM cf Ja).Mem (m2R cf.AEX * krR cf.AEX Jh * krR cf.AEX Jh * krR cf.AEX Jh) := by
    unfold qFM; exact SI.mem_mul (SI.mem_mul (SI.mem_mul hm2 hkr) hkr) hkr
  have hqGm : (qGM cf Ja).Mem (m2R cf.AEX * krR cf.AEX Jh) := by
    unfold qGM; exact SI.mem_mul hm2 hkr
  obtain ⟨hs3, hX1, X2, hX2m, hX2le⟩ := sumsx_bound (cf := cf) (wf := k3M 4 ks) (q := qFM cf Ja) (a := K3R Jh)
    hMEA (K3R_nonneg hJh.le) (fun l hl => mem_k3M (hks l hl)) hqFm (of_decide_eq_true hqF)
    (mul_nonneg (mul_nonneg (mul_nonneg hm2R hkrR) hkrR) hkrR) (fun l hl => K3R_ratio (A := cf.AEX) hJh le_rfl hl)
  obtain ⟨hs1, hY1, Y2, hY2m, hY2le⟩ := sumsx_bound (cf := cf) (wf := k1M 4 ks) (q := qGM cf Ja) (a := K1R Jh)
    hMEA (K1R_nonneg hJh.le) (fun l hl => mem_k1M (hks l hl)) hqGm (of_decide_eq_true hqG)
    (mul_nonneg hm2R hkrR) (fun l hl => K1R_ratio (A := cf.AEX) hJh le_rfl hl)
  -- the real bound
  have hb := bvec_sq_le (cf := cf) (ks := ks) hJ0 hJJ hLL (fun l hl => hks l (by omega)) hs3 hs1
  have hcube : (∑ t ∈ range (cf.ME + 1), ∑ h ∈ range (cf.ME + 1), ∑ b ∈ range (cf.ME + 1), cubeF cf ks t h b) =
      ((s01Of 4 cf ks Jl).1 : ℝ) / 2 ^ Q := (s0_cast cf ks Jl).symm
  rw [hcube] at hb
  have hT3 : 0 ≤ ∑' n, K3R Jh (cf.ME + 1 + n) := tsum_nonneg (fun n => K3R_nonneg hJh.le _)
  have hT1 : 0 ≤ ∑' n, K1R Jh (cf.ME + 1 + n) := tsum_nonneg (fun n => K1R_nonneg hJh.le _)
  have hX10 : 0 ≤ ∑ l ∈ range (cf.ME + 1), K3R Jh l := Finset.sum_nonneg (fun l _ => K3R_nonneg hJh.le l)
  have hY10 : 0 ≤ ∑ l ∈ range (cf.ME + 1), K1R Jh l := Finset.sum_nonneg (fun l _ => K1R_nonneg hJh.le l)
  have hmono := regionR_mono hX10 hT3 hY10 hT1 hX10 hT3 le_rfl hX2le le_rfl hY2le le_rfl hX2le
  have hle := le_trans hb (add_le_add le_rfl hmono)
  -- the SI enclosure
  have hreg : (region (FxM 4 cf ks Ja).1 (GxM 4 cf ks Ja).1 (FxM 4 cf ks Ja).1).Mem
      (regionR (∑ l ∈ range (cf.ME + 1), K3R Jh l) X2 (∑ l ∈ range (cf.ME + 1), K1R Jh l) Y2
        (∑ l ∈ range (cf.ME + 1), K3R Jh l) X2) := by
    rw [FxM_eq, GxM_eq]
    unfold region regionR
    exact SI.mem_add (SI.mem_add (SI.mem_mul (SI.mem_mul hX2m (SI.mem_add hY1 hY2m)) (SI.mem_add hX1 hX2m))
      (SI.mem_mul (SI.mem_mul hX1 hY2m) (SI.mem_add hX1 hX2m))) (SI.mem_mul (SI.mem_mul hX1 hY1) hX2m)
  have hV := SI.mem_add (SI.mem_pt (s01Of 4 cf ks Jl).1) hreg
  have hV0 := le_trans (sq_nonneg _) hle
  have hhi := le_hi_of_mem (SI.mem_sqrt hV hV0)
  calc ‖QL 4 iv.L (bvec 4 J)‖ = Real.sqrt (‖QL 4 iv.L (bvec 4 J)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ _ := Real.sqrt_le_sqrt hle
    _ ≤ _ := hhi

end G2Num.L5
