/-
G2NumX.S4cQb (L5.4 op mode for the small-J core c, Qb and RQb): `QbS_holds`, `RQbS_holds`. In op mode the labels > L
carry the whole boundary vector (no finite part). Every admissible term outside box L splits at the cut L into the three product
pieces of L5QbG/L5QbI (split_pieces, piecesF), whose sums are the region values of the low sums (l ≤ L) and the tails
(l > L). The low sums are enclosed by the core's folds; the tails by gtail, with the tail ratios of K3R_ratio, K1R_ratio,
rrK3_ratio, rrK1_ratio at A = AE = L + 20 and tail_bound, the ratios being < 1 by four of the eight conjuncts of ok (peel8b).
For RQb the r-weights r_l² ≤ (l/J_lo + 1)² (rate_sq_le), and the third region equals the first (regS_swap).
-/
import G2NumX.S4cTailsB
import G2Num.L5QbI

set_option autoImplicit false
set_option exponentiation.threshold 1024

noncomputable section

namespace G2Num.L5S

open G2S4a G2Kernel G2Num.PilotS4c

/-! ### the core's Qb, RQb and the four flags -/

theorem tc_QbS (cf : Cfg) (ks : Array SI) (BI : BTab) (Ja Jl : SI) :
    (truncConstsOp cf ks BI Ja Jl).Qb =
      (SI.sqrt (region (sumsS cf (k3S ks) (m2S cf * krS cf Ja * krS cf Ja * krS cf Ja)).1
        (sumsS cf (k1S ks) (m2S cf * krS cf Ja)).1
        (sumsS cf (k3S ks) (m2S cf * krS cf Ja * krS cf Ja * krS cf Ja)).1)).hi := rfl

theorem tc_RQbS (cf : Cfg) (ks : Array SI) (BI : BTab) (Ja Jl : SI) :
    (truncConstsOp cf ks BI Ja Jl).RQb =
      (SI.sqrt (SI.smulN 2 (region
          (sumsS cf (fun l => rrS Jl l * k3S ks l) (rqS cf * m2S cf * krS cf Ja * krS cf Ja * krS cf Ja)).1
          (sumsS cf (k1S ks) (m2S cf * krS cf Ja)).1
          (sumsS cf (k3S ks) (m2S cf * krS cf Ja * krS cf Ja * krS cf Ja)).1) +
        region (sumsS cf (k3S ks) (m2S cf * krS cf Ja * krS cf Ja * krS cf Ja)).1
          (sumsS cf (fun l => rrS Jl l * k1S ks l) (rqS cf * m2S cf * krS cf Ja)).1
          (sumsS cf (k3S ks) (m2S cf * krS cf Ja * krS cf Ja * krS cf Ja)).1)).hi := rfl

theorem peel8b {o1 o2 o3 o4 o5 o6 d1 d2 : Bool} (h : (o1 && o2 && o3 && o4 && o5 && o6 && d1 && d2) = true) :
    o3 = true ∧ o4 = true ∧ o5 = true ∧ o6 = true := by
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2⟩

theorem tc_okS_qb (cf : Cfg) (ks : Array SI) (BI : BTab) (Ja Jl : SI) (h : (truncConstsOp cf ks BI Ja Jl).ok = true) :
    (m2S cf * krS cf Ja * krS cf Ja * krS cf Ja).hi < SQ ∧ (m2S cf * krS cf Ja).hi < SQ ∧
      (rqS cf * m2S cf * krS cf Ja * krS cf Ja * krS cf Ja).hi < SQ ∧ (rqS cf * m2S cf * krS cf Ja).hi < SQ := by
  obtain ⟨h3, h4, h5, h6⟩ := peel8b h
  exact ⟨of_decide_eq_true h3, of_decide_eq_true h4, of_decide_eq_true h5, of_decide_eq_true h6⟩

/-! ### the SI side: folds, weights, ratios -/

theorem mem_range_foldS (n : ℕ) (wf : ℕ → SI) (x : ℕ → ℝ) (hw : ∀ l < n, (wf l).Mem (x l)) :
    ((Array.range n).foldl (fun acc l => acc + wf l) SI.zero).Mem (∑ l ∈ Finset.range n, x l) := by
  have h := mem_foldl_addS wf x n hw
  rw [Array.foldl_map] at h
  exact h

theorem lt_one_ofS {q : SI} {qr : ℝ} (hq : q.Mem qr) (h : q.hi < SQ) : qr < 1 := by
  have h2Q : (0 : ℝ) < 2 ^ Q := by positivity
  have h3 : (q.hi : ℝ) < 2 ^ Q := by rw [← SQ_cast]; exact_mod_cast h
  exact (mul_lt_iff_lt_one_left h2Q).mp (lt_of_le_of_lt hq.2 h3)

theorem mem_k3S {ks : Array SI} {J : ℝ} {l : ℕ} (hk : (ks[l]!).Mem (kConc 4 l J)) : (k3S ks l).Mem (L5.K3R J l) := by
  have h := SI.mem_smulN ((l + 1 : Nat) : Int) (SI.mem_mul (SI.mem_mul hk hk) hk)
  have e : ((((l + 1 : Nat) : Int)) : ℝ) * (kConc 4 l J * kConc 4 l J * kConc 4 l J) = L5.K3R J l := by
    unfold L5.K3R; push_cast; ring
  rw [e] at h
  exact h

theorem mem_k1S {ks : Array SI} {J : ℝ} {l : ℕ} (hk : (ks[l]!).Mem (kConc 4 l J)) : (k1S ks l).Mem (L5.K1R J l) := by
  have h := SI.mem_smulN ((l + 1 : Nat) : Int) hk
  have e : ((((l + 1 : Nat) : Int)) : ℝ) * kConc 4 l J = L5.K1R J l := by
    unfold L5.K1R; push_cast; ring
  rw [e] at h
  exact h

theorem mem_rrS {Jl : SI} {Jlr : ℝ} (hJ : Jl.Mem Jlr) (hlo : 0 < Jl.lo) (l : ℕ) : (rrS Jl l).Mem (L5.rrR Jlr l) := by
  unfold rrS L5.rrR
  have h1 : (SI.ofInt (l : ℤ)).Mem (l : ℝ) := by have := SI.mem_ofInt (l : ℤ); push_cast at this; exact this
  have hv := SI.mem_add (SI.mem_div h1 hJ (Or.inl hlo)) mem_oneS
  have := SI.mem_mul hv hv
  rw [show ((l : ℝ) / Jlr + 1) ^ 2 = ((l : ℝ) / Jlr + 1) * ((l : ℝ) / Jlr + 1) by ring]
  exact this

theorem mem_m2S (cf : Cfg) : (m2S cf).Mem (L5.m2R cf.AE) := by
  unfold m2S L5.m2R
  have hpos : 0 < (SI.ofInt ((cf.AE : ℤ) + 1)).lo := by
    show 0 < ((cf.AE : ℤ) + 1) * SQ; exact mul_pos (by positivity) SQ_pos
  have h1 : (SI.ofInt ((cf.AE : ℤ) + 2)).Mem ((cf.AE : ℝ) + 2) := by
    have := SI.mem_ofInt ((cf.AE : ℤ) + 2); push_cast at this; exact this
  have h2 : (SI.ofInt ((cf.AE : ℤ) + 1)).Mem ((cf.AE : ℝ) + 1) := by
    have := SI.mem_ofInt ((cf.AE : ℤ) + 1); push_cast at this; exact this
  exact SI.mem_div h1 h2 (Or.inl hpos)

theorem mem_krS (cf : Cfg) {Ja : SI} {Jar : ℝ} (hJ : Ja.Mem Jar) : (krS cf Ja).Mem (L5.krR cf.AE Jar) := by
  unfold krS L5.krR
  have hpos : 0 < (SI.ofInt (2 * (cf.AE : ℤ) + 3)).lo := by
    show 0 < (2 * (cf.AE : ℤ) + 3) * SQ; exact mul_pos (by positivity) SQ_pos
  have h2 : (SI.ofInt (2 * (cf.AE : ℤ) + 3)).Mem (2 * (cf.AE : ℝ) + 3) := by
    have := SI.mem_ofInt (2 * (cf.AE : ℤ) + 3); push_cast at this; exact this
  exact SI.mem_div hJ h2 (Or.inl hpos)

theorem mem_rqS (cf : Cfg) (hA : 0 < cf.AE) : (rqS cf).Mem (L5.rqR cf.AE) := by
  unfold rqS rq1S L5.rqR
  have hpos : 0 < (SI.ofInt (cf.AE : ℤ)).lo := by
    show 0 < (cf.AE : ℤ) * SQ; exact mul_pos (by exact_mod_cast hA) SQ_pos
  have h1 : (SI.ofInt ((cf.AE : ℤ) + 1)).Mem ((cf.AE : ℝ) + 1) := by
    have := SI.mem_ofInt ((cf.AE : ℤ) + 1); push_cast at this; exact this
  have h2 : (SI.ofInt (cf.AE : ℤ)).Mem (cf.AE : ℝ) := by
    have := SI.mem_ofInt (cf.AE : ℤ); push_cast at this; exact this
  have hd := SI.mem_div h1 h2 (Or.inl hpos)
  exact SI.mem_mul hd hd

theorem sumsS_lo (cf : Cfg) (wf : ℕ → SI) (q : SI) :
    (sumsS cf wf q).1.1 = (Array.range (cf.LL + 1)).foldl (fun acc l => acc + wf l) SI.zero := rfl

theorem sumsS_tl (cf : Cfg) (wf : ℕ → SI) (q : SI) :
    (sumsS cf wf q).1.2 = (gtail ((Array.range (cf.AE - cf.LL)).map (fun i => wf (cf.LL + 1 + i))) q).1 := rfl

/-- the core's sums at the cut L with a geometric tail: the sequence is summable, the fold encloses its low sum, and gtail
encloses a value at least its tail beyond L -/
theorem sumsS_bound {cf : Cfg} {wf : ℕ → SI} {q : SI} {a : ℕ → ℝ} {qr : ℝ} (hLA : cf.LL < cf.AE)
    (ha : ∀ l, 0 ≤ a l) (hw : ∀ l ≤ cf.AE, (wf l).Mem (a l)) (hq : q.Mem qr) (hflag : q.hi < SQ) (hq0 : 0 ≤ qr)
    (hr : ∀ l, cf.AE ≤ l → a (l + 1) ≤ qr * a l) :
    Summable a ∧ (sumsS cf wf q).1.1.Mem (∑ l ∈ Finset.range (cf.LL + 1), a l) ∧
      ∃ X2 : ℝ, (sumsS cf wf q).1.2.Mem X2 ∧ ∑' n, a (cf.LL + 1 + n) ≤ X2 := by
  have hq1 := lt_one_ofS hq hflag
  obtain ⟨hs, htl, -⟩ := L5.tail_bound (a := a) (q := qr) hLA ha hq0 hq1 hr
  refine ⟨hs, ?_, ?_⟩
  · rw [sumsS_lo]
    exact mem_range_foldS (cf.LL + 1) wf a (fun l hl => hw l (by omega))
  · have hm : 0 < cf.AE - cf.LL := by omega
    have hg := mem_gtailS hm (fun i => wf (cf.LL + 1 + i)) (fun i => a (cf.LL + 1 + i)) (fun i hi => hw _ (by omega)) hq
      hflag
    refine ⟨∑ i ∈ Finset.range (cf.AE - cf.LL), a (cf.LL + 1 + i) +
      a (cf.LL + 1 + (cf.AE - cf.LL - 1)) * (qr / (1 - qr)), ?_, ?_⟩
    · rw [sumsS_tl]; exact hg
    · rw [show cf.LL + 1 + (cf.AE - cf.LL - 1) = cf.AE by omega]; exact htl

theorem ptJl_mem {iv : IvData} {cf : Cfg} (hH : HypS iv cf) :
    (SI.pt (J0Qs iv - hQs iv)).Mem (G2Num.Link5c.J0S iv - G2Num.Link5c.hS iv) := by
  obtain ⟨_, _, _, _, _, he, hhe, _, _⟩ := hH
  have := SI.mem_pt (J0Qs iv - hQs iv)
  have e : ((J0Qs iv - hQs iv : ℤ) : ℝ) / 2 ^ Q = G2Num.Link5c.J0S iv - G2Num.Link5c.hS iv := by
    push_cast; rw [J0Qs_cast iv he, hQs_cast iv hhe, QS_eq]; field_simp
  rwa [e] at this

/-! ### the real bounds at the cut L -/

/-- the pointwise bound of the boundary term outside box L: the three pieces at J0 + h -/
theorem bvecS_pt {J Jh : ℝ} {L : ℕ} (hJ : 0 < J) (hJJ : J ≤ Jh) (s : Fin 3 → ℕ) :
    (if s ∈ G2S4a.box L ∨ ¬ adm (s 0) (s 1) (s 2) then 0 else L5.Wterm J s) ≤
      L5.piecesF (L5.K3R Jh) (L5.K1R Jh) (L5.K3R Jh) L s := by
  have hJh : 0 ≤ Jh := le_trans hJ.le hJJ
  have hp0 := L5.piecesF_nonneg (L5.K3R_nonneg hJh) (L5.K1R_nonneg hJh) (L5.K3R_nonneg hJh) L s
  by_cases hin : s ∈ G2S4a.box L ∨ ¬ adm (s 0) (s 1) (s 2)
  · rw [ite_eq_left hin]; exact hp0
  · rw [ite_eq_right hin]
    have hnb : ¬ (s 0 ≤ L ∧ s 1 ≤ L ∧ s 2 ≤ L) := fun h => hin (Or.inl ((L5.mem_box_iff L s).mpr h))
    have hW := L5.Wterm_mono hJ.le hJJ s
    rw [L5.Wterm_eq Jh s, L5.piecesF_eq (A := L5.K3R Jh) (B := L5.K1R Jh) (C := L5.K3R Jh) L s hnb] at hW
    exact hW

/-- ‖Q_L b‖² ≤ the region value of the low sums and tails of (l+1) k_l³, (l+1) k_l at J0 + h, cut at L -/
theorem bvecS_sq_le {J Jh : ℝ} {L : ℕ} (hJ : 0 < J) (hJJ : J ≤ Jh) (hs3 : Summable (L5.K3R Jh))
    (hs1 : Summable (L5.K1R Jh)) :
    ‖QL 4 L (bvec 4 J)‖ ^ 2 ≤ L5.regS (L5.K3R Jh) (L5.K1R Jh) (L5.K3R Jh) L := by
  have hJh : 0 ≤ Jh := le_trans hJ.le hJJ
  have hP := L5.hasSum_piecesF (L5.K3R_nonneg hJh) (L5.K1R_nonneg hJh) (L5.K3R_nonneg hJh) hs3 hs1 hs3 L
  have hF := norm_QL_bvec_sq_adm4 hJ L
  exact hasSum_le (fun s => bvecS_pt (L := L) hJ hJJ s) hF hP

/-- the pointwise bound of the τ-summed r-weighted boundary terms outside box L -/
theorem rkvS_pt {J Jh Jlr : ℝ} {L : ℕ} (hJ : 0 < J) (hJJ : J ≤ Jh) (hJl0 : 0 < Jlr) (hJlJ : Jlr ≤ J)
    (s : Fin 3 → ℕ) :
    (if s ∈ G2S4a.box L ∨ ¬ adm (s 0) (s 1) (s 2) then 0 else
        rate 4 (s 0) J ^ 2 * kS 4 J s * (kConc 4 (s 0) J * kConc 4 (s 2) J) ^ 2 *
          (((s 0 : ℝ) + 1) * ((s 1 : ℝ) + 1) * ((s 2 : ℝ) + 1))) +
      (if s ∈ G2S4a.box L ∨ ¬ adm (s 0) (s 1) (s 2) then 0 else
        rate 4 (s 1) J ^ 2 * kS 4 J s * (kConc 4 (s 0) J * kConc 4 (s 2) J) ^ 2 *
          (((s 0 : ℝ) + 1) * ((s 1 : ℝ) + 1) * ((s 2 : ℝ) + 1))) +
      (if s ∈ G2S4a.box L ∨ ¬ adm (s 0) (s 1) (s 2) then 0 else
        rate 4 (s 2) J ^ 2 * kS 4 J s * (kConc 4 (s 0) J * kConc 4 (s 2) J) ^ 2 *
          (((s 0 : ℝ) + 1) * ((s 1 : ℝ) + 1) * ((s 2 : ℝ) + 1))) ≤
      L5.piecesF (L5.RK3 Jlr Jh) (L5.K1R Jh) (L5.K3R Jh) L s + L5.piecesF (L5.K3R Jh) (L5.RK1 Jlr Jh) (L5.K3R Jh) L s +
        L5.piecesF (L5.K3R Jh) (L5.K1R Jh) (L5.RK3 Jlr Jh) L s := by
  have hJh : 0 ≤ Jh := le_trans hJ.le hJJ
  have hp0 : 0 ≤ L5.piecesF (L5.RK3 Jlr Jh) (L5.K1R Jh) (L5.K3R Jh) L s +
      L5.piecesF (L5.K3R Jh) (L5.RK1 Jlr Jh) (L5.K3R Jh) L s + L5.piecesF (L5.K3R Jh) (L5.K1R Jh) (L5.RK3 Jlr Jh) L s :=
    add_nonneg (add_nonneg (L5.piecesF_nonneg (L5.RK3_nonneg hJh) (L5.K1R_nonneg hJh) (L5.K3R_nonneg hJh) L s)
      (L5.piecesF_nonneg (L5.K3R_nonneg hJh) (L5.RK1_nonneg hJh) (L5.K3R_nonneg hJh) L s))
      (L5.piecesF_nonneg (L5.K3R_nonneg hJh) (L5.K1R_nonneg hJh) (L5.RK3_nonneg hJh) L s)
  by_cases hin : s ∈ G2S4a.box L ∨ ¬ adm (s 0) (s 1) (s 2)
  · rw [ite_eq_left hin, ite_eq_left hin, ite_eq_left hin]; linarith
  · rw [ite_eq_right hin, ite_eq_right hin, ite_eq_right hin]
    have hnb : ¬ (s 0 ≤ L ∧ s 1 ≤ L ∧ s 2 ≤ L) := fun h => hin (Or.inl ((L5.mem_box_iff L s).mpr h))
    have eF : rate 4 (s 0) J ^ 2 * kS 4 J s * (kConc 4 (s 0) J * kConc 4 (s 2) J) ^ 2 *
          (((s 0 : ℝ) + 1) * ((s 1 : ℝ) + 1) * ((s 2 : ℝ) + 1)) +
        rate 4 (s 1) J ^ 2 * kS 4 J s * (kConc 4 (s 0) J * kConc 4 (s 2) J) ^ 2 *
          (((s 0 : ℝ) + 1) * ((s 1 : ℝ) + 1) * ((s 2 : ℝ) + 1)) +
        rate 4 (s 2) J ^ 2 * kS 4 J s * (kConc 4 (s 0) J * kConc 4 (s 2) J) ^ 2 *
          (((s 0 : ℝ) + 1) * ((s 1 : ℝ) + 1) * ((s 2 : ℝ) + 1)) =
        (rate 4 (s 0) J ^ 2 + rate 4 (s 1) J ^ 2 + rate 4 (s 2) J ^ 2) * L5.Wterm J s := by
      unfold L5.Wterm; ring
    rw [eF]
    have hr : rate 4 (s 0) J ^ 2 + rate 4 (s 1) J ^ 2 + rate 4 (s 2) J ^ 2 ≤
        L5.rrR Jlr (s 0) + L5.rrR Jlr (s 1) + L5.rrR Jlr (s 2) :=
      add_le_add (add_le_add (L5.rate_sq_le hJl0 hJlJ _) (L5.rate_sq_le hJl0 hJlJ _)) (L5.rate_sq_le hJl0 hJlJ _)
    have hrr0 : 0 ≤ L5.rrR Jlr (s 0) + L5.rrR Jlr (s 1) + L5.rrR Jlr (s 2) :=
      add_nonneg (add_nonneg (L5.rrR_nonneg Jlr _) (L5.rrR_nonneg Jlr _)) (L5.rrR_nonneg Jlr _)
    have hmain : (rate 4 (s 0) J ^ 2 + rate 4 (s 1) J ^ 2 + rate 4 (s 2) J ^ 2) * L5.Wterm J s ≤
        (L5.rrR Jlr (s 0) + L5.rrR Jlr (s 1) + L5.rrR Jlr (s 2)) * L5.Wterm Jh s :=
      mul_le_mul hr (L5.Wterm_mono hJ.le hJJ s) (L5.Wterm_nonneg hJ.le s) hrr0
    have eW : (L5.rrR Jlr (s 0) + L5.rrR Jlr (s 1) + L5.rrR Jlr (s 2)) * L5.Wterm Jh s =
        L5.RK3 Jlr Jh (s 0) * L5.K1R Jh (s 1) * L5.K3R Jh (s 2) + L5.K3R Jh (s 0) * L5.RK1 Jlr Jh (s 1) * L5.K3R Jh (s 2) +
          L5.K3R Jh (s 0) * L5.K1R Jh (s 1) * L5.RK3 Jlr Jh (s 2) := by
      rw [L5.Wterm_eq]; unfold L5.RK3 L5.RK1; ring
    rw [eW, L5.piecesF_eq (A := L5.RK3 Jlr Jh) (B := L5.K1R Jh) (C := L5.K3R Jh) L s hnb,
      L5.piecesF_eq (A := L5.K3R Jh) (B := L5.RK1 Jlr Jh) (C := L5.K3R Jh) L s hnb,
      L5.piecesF_eq (A := L5.K3R Jh) (B := L5.K1R Jh) (C := L5.RK3 Jlr Jh) L s hnb] at hmain
    exact hmain

/-- Σ_τ ‖Q_L R_τ K^{1/2} V 1‖² ≤ the three region values at the cut L -/
theorem rkvS_sq_le {J Jh Jlr : ℝ} {L : ℕ} (hJ : 0 < J) (hJJ : J ≤ Jh) (hJl0 : 0 < Jlr) (hJlJ : Jlr ≤ J)
    (hs3 : Summable (L5.K3R Jh)) (hs1 : Summable (L5.K1R Jh)) (hr3 : Summable (L5.RK3 Jlr Jh))
    (hr1 : Summable (L5.RK1 Jlr Jh)) :
    ∑ τ : Fin 3, ‖QL 4 L (RKhalf 4 J τ (Vop 4 J (one 4)))‖ ^ 2 ≤
      L5.regS (L5.RK3 Jlr Jh) (L5.K1R Jh) (L5.K3R Jh) L + L5.regS (L5.K3R Jh) (L5.RK1 Jlr Jh) (L5.K3R Jh) L +
        L5.regS (L5.K3R Jh) (L5.K1R Jh) (L5.RK3 Jlr Jh) L := by
  have hJh : 0 ≤ Jh := le_trans hJ.le hJJ
  have hPA := L5.hasSum_piecesF (L5.RK3_nonneg hJh) (L5.K1R_nonneg hJh) (L5.K3R_nonneg hJh) hr3 hs1 hs3 L
  have hPB := L5.hasSum_piecesF (L5.K3R_nonneg hJh) (L5.RK1_nonneg hJh) (L5.K3R_nonneg hJh) hs3 hr1 hs3 L
  have hPC := L5.hasSum_piecesF (L5.K3R_nonneg hJh) (L5.K1R_nonneg hJh) (L5.RK3_nonneg hJh) hs3 hs1 hr3 L
  have hF := ((norm_QL_RKhalf_V_sq_adm4 hJ L 0).add (norm_QL_RKhalf_V_sq_adm4 hJ L 1)).add
    (norm_QL_RKhalf_V_sq_adm4 hJ L 2)
  rw [Fin.sum_univ_three]
  exact hasSum_le (rkvS_pt (L := L) hJ hJJ hJl0 hJlJ) hF ((hPA.add hPB).add hPC)

/-! ### L5.4 op mode: Qb and RQb -/

theorem QbS_holds : stmt_QbS := by
  intro iv cf hH hok J hJ
  obtain ⟨hJh, hJ0, hJJ, -, -, -⟩ := truncS_common hH hJ
  have hks := ksS_holds iv cf hH
  have hJa := ptJa_mem hH
  obtain ⟨_, _, _, _, _, _, _, _, hcf⟩ := hH
  have hLL : cf.LL = iv.L := by unfold Cfg.LL; exact hcf
  have hAE : cf.AE = iv.L + 20 := by unfold Cfg.AE; omega
  have hLA : cf.LL < cf.AE := by omega
  rw [← hLL]
  unfold tcOfS at hok ⊢
  obtain ⟨hqF, hqG, -, -⟩ := tc_okS_qb _ _ _ _ _ hok
  rw [tc_QbS]
  set Jh := G2Num.Link5c.J0S iv + G2Num.Link5c.hS iv with hJhd
  set ks := ksOfS iv cf with hksd
  set Ja := SI.pt (J0Qs iv + hQs iv) with hJad
  have hm2 := mem_m2S cf
  have hkr := mem_krS cf hJa
  have hm2R : 0 ≤ L5.m2R cf.AE := by unfold L5.m2R; positivity
  have hkrR : 0 ≤ L5.krR cf.AE Jh := by unfold L5.krR; exact div_nonneg hJh.le (by positivity)
  have hqFm : (m2S cf * krS cf Ja * krS cf Ja * krS cf Ja).Mem
      (L5.m2R cf.AE * L5.krR cf.AE Jh * L5.krR cf.AE Jh * L5.krR cf.AE Jh) :=
    SI.mem_mul (SI.mem_mul (SI.mem_mul hm2 hkr) hkr) hkr
  have hqGm : (m2S cf * krS cf Ja).Mem (L5.m2R cf.AE * L5.krR cf.AE Jh) := SI.mem_mul hm2 hkr
  obtain ⟨hs3, hX1, X2, hX2m, hX2le⟩ := sumsS_bound (cf := cf) (wf := k3S ks) (a := L5.K3R Jh) hLA
    (L5.K3R_nonneg hJh.le) (fun l hl => mem_k3S (hks l (by omega))) hqFm hqF
    (mul_nonneg (mul_nonneg (mul_nonneg hm2R hkrR) hkrR) hkrR) (fun l hl => L5.K3R_ratio (A := cf.AE) hJh le_rfl hl)
  obtain ⟨hs1, hY1, Y2, hY2m, hY2le⟩ := sumsS_bound (cf := cf) (wf := k1S ks) (a := L5.K1R Jh) hLA
    (L5.K1R_nonneg hJh.le) (fun l hl => mem_k1S (hks l (by omega))) hqGm hqG
    (mul_nonneg hm2R hkrR) (fun l hl => L5.K1R_ratio (A := cf.AE) hJh le_rfl hl)
  have hb := bvecS_sq_le (L := cf.LL) hJ0 hJJ hs3 hs1
  have hX10 : 0 ≤ ∑ l ∈ Finset.range (cf.LL + 1), L5.K3R Jh l := Finset.sum_nonneg (fun l _ => L5.K3R_nonneg hJh.le l)
  have hY10 : 0 ≤ ∑ l ∈ Finset.range (cf.LL + 1), L5.K1R Jh l := Finset.sum_nonneg (fun l _ => L5.K1R_nonneg hJh.le l)
  have hT3 : 0 ≤ ∑' n, L5.K3R Jh (cf.LL + 1 + n) := tsum_nonneg (fun n => L5.K3R_nonneg hJh.le _)
  have hT1 : 0 ≤ ∑' n, L5.K1R Jh (cf.LL + 1 + n) := tsum_nonneg (fun n => L5.K1R_nonneg hJh.le _)
  have hmono : L5.regS (L5.K3R Jh) (L5.K1R Jh) (L5.K3R Jh) cf.LL ≤
      L5.regionR (∑ l ∈ Finset.range (cf.LL + 1), L5.K3R Jh l) X2 (∑ l ∈ Finset.range (cf.LL + 1), L5.K1R Jh l) Y2
        (∑ l ∈ Finset.range (cf.LL + 1), L5.K3R Jh l) X2 :=
    L5.regionR_mono hX10 hT3 hY10 hT1 hX10 hT3 le_rfl hX2le le_rfl hY2le le_rfl hX2le
  have hle := le_trans hb hmono
  have hreg : (region (sumsS cf (k3S ks) (m2S cf * krS cf Ja * krS cf Ja * krS cf Ja)).1
      (sumsS cf (k1S ks) (m2S cf * krS cf Ja)).1 (sumsS cf (k3S ks) (m2S cf * krS cf Ja * krS cf Ja * krS cf Ja)).1).Mem
      (L5.regionR (∑ l ∈ Finset.range (cf.LL + 1), L5.K3R Jh l) X2 (∑ l ∈ Finset.range (cf.LL + 1), L5.K1R Jh l) Y2
        (∑ l ∈ Finset.range (cf.LL + 1), L5.K3R Jh l) X2) := by
    unfold region L5.regionR
    exact SI.mem_add (SI.mem_add (SI.mem_mul (SI.mem_mul hX2m (SI.mem_add hY1 hY2m)) (SI.mem_add hX1 hX2m))
      (SI.mem_mul (SI.mem_mul hX1 hY2m) (SI.mem_add hX1 hX2m))) (SI.mem_mul (SI.mem_mul hX1 hY1) hX2m)
  have hV0 := le_trans (sq_nonneg _) hle
  have hhi := le_hi_of_memS (SI.mem_sqrt hreg hV0)
  calc ‖QL 4 cf.LL (bvec 4 J)‖ = Real.sqrt (‖QL 4 cf.LL (bvec 4 J)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ _ := Real.sqrt_le_sqrt hle
    _ ≤ _ := hhi

theorem RQbS_holds : stmt_RQbS := by
  intro iv cf hH hok J hJ
  obtain ⟨hJh, hJ0, hJJ, -, -, -⟩ := truncS_common hH hJ
  have hks := ksS_holds iv cf hH
  have hJa := ptJa_mem hH
  have hJlm := ptJl_mem hH
  obtain ⟨_, _, _, _, _, he, hhe, hpos, hcf⟩ := hH
  obtain ⟨hJl0, -⟩ := endpointsS_pos he hhe hpos
  have hJlJ : G2Num.Link5c.J0S iv - G2Num.Link5c.hS iv ≤ J := hJ.1
  have hlo : 0 < (SI.pt (J0Qs iv - hQs iv)).lo := hpos
  have hLL : cf.LL = iv.L := by unfold Cfg.LL; exact hcf
  have hAE : cf.AE = iv.L + 20 := by unfold Cfg.AE; omega
  have hLA : cf.LL < cf.AE := by omega
  have hA1 : 1 ≤ cf.AE := by omega
  rw [← hLL]
  unfold tcOfS at hok ⊢
  obtain ⟨hqF, hqG, hqFr, hqGr⟩ := tc_okS_qb _ _ _ _ _ hok
  rw [tc_RQbS]
  set Jh := G2Num.Link5c.J0S iv + G2Num.Link5c.hS iv with hJhd
  set Jlr := G2Num.Link5c.J0S iv - G2Num.Link5c.hS iv with hJlrd
  set ks := ksOfS iv cf with hksd
  set Ja := SI.pt (J0Qs iv + hQs iv) with hJad
  set Jl := SI.pt (J0Qs iv - hQs iv) with hJld
  have hm2 := mem_m2S cf
  have hkr := mem_krS cf hJa
  have hrq := mem_rqS cf (by omega)
  have hm2R : 0 ≤ L5.m2R cf.AE := by unfold L5.m2R; positivity
  have hkrR : 0 ≤ L5.krR cf.AE Jh := by unfold L5.krR; exact div_nonneg hJh.le (by positivity)
  have hrqR : 0 ≤ L5.rqR cf.AE := by unfold L5.rqR; positivity
  have hqFm : (m2S cf * krS cf Ja * krS cf Ja * krS cf Ja).Mem
      (L5.m2R cf.AE * L5.krR cf.AE Jh * L5.krR cf.AE Jh * L5.krR cf.AE Jh) :=
    SI.mem_mul (SI.mem_mul (SI.mem_mul hm2 hkr) hkr) hkr
  have hqGm : (m2S cf * krS cf Ja).Mem (L5.m2R cf.AE * L5.krR cf.AE Jh) := SI.mem_mul hm2 hkr
  have hqFrm : (rqS cf * m2S cf * krS cf Ja * krS cf Ja * krS cf Ja).Mem
      (L5.rqR cf.AE * L5.m2R cf.AE * L5.krR cf.AE Jh * L5.krR cf.AE Jh * L5.krR cf.AE Jh) :=
    SI.mem_mul (SI.mem_mul (SI.mem_mul (SI.mem_mul hrq hm2) hkr) hkr) hkr
  have hqGrm : (rqS cf * m2S cf * krS cf Ja).Mem (L5.rqR cf.AE * L5.m2R cf.AE * L5.krR cf.AE Jh) :=
    SI.mem_mul (SI.mem_mul hrq hm2) hkr
  obtain ⟨hs3, hX1, X2, hX2m, hX2le⟩ := sumsS_bound (cf := cf) (wf := k3S ks) (a := L5.K3R Jh) hLA
    (L5.K3R_nonneg hJh.le) (fun l hl => mem_k3S (hks l (by omega))) hqFm hqF
    (mul_nonneg (mul_nonneg (mul_nonneg hm2R hkrR) hkrR) hkrR) (fun l hl => L5.K3R_ratio (A := cf.AE) hJh le_rfl hl)
  obtain ⟨hs1, hY1, Y2, hY2m, hY2le⟩ := sumsS_bound (cf := cf) (wf := k1S ks) (a := L5.K1R Jh) hLA
    (L5.K1R_nonneg hJh.le) (fun l hl => mem_k1S (hks l (by omega))) hqGm hqG
    (mul_nonneg hm2R hkrR) (fun l hl => L5.K1R_ratio (A := cf.AE) hJh le_rfl hl)
  obtain ⟨hr3, hXR1, XR2, hXR2m, hXR2le⟩ := sumsS_bound (cf := cf) (wf := fun l => rrS Jl l * k3S ks l)
    (a := L5.RK3 Jlr Jh) hLA (L5.RK3_nonneg hJh.le)
    (fun l hl => SI.mem_mul (mem_rrS hJlm hlo l) (mem_k3S (hks l (by omega)))) hqFrm hqFr
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hrqR hm2R) hkrR) hkrR) hkrR)
    (fun l hl => L5.rrK3_ratio (A := cf.AE) hJh le_rfl hJl0 hA1 hl)
  obtain ⟨hr1, hYR1, YR2, hYR2m, hYR2le⟩ := sumsS_bound (cf := cf) (wf := fun l => rrS Jl l * k1S ks l)
    (a := L5.RK1 Jlr Jh) hLA (L5.RK1_nonneg hJh.le)
    (fun l hl => SI.mem_mul (mem_rrS hJlm hlo l) (mem_k1S (hks l (by omega)))) hqGrm hqGr
    (mul_nonneg (mul_nonneg hrqR hm2R) hkrR) (fun l hl => L5.rrK1_ratio (A := cf.AE) hJh le_rfl hJl0 hA1 hl)
  have hb := rkvS_sq_le (L := cf.LL) hJ0 hJJ hJl0 hJlJ hs3 hs1 hr3 hr1
  rw [L5.regS_swap (L5.K3R Jh) (L5.K1R Jh) (L5.RK3 Jlr Jh) cf.LL] at hb
  have hX10 : 0 ≤ ∑ l ∈ Finset.range (cf.LL + 1), L5.K3R Jh l := Finset.sum_nonneg (fun l _ => L5.K3R_nonneg hJh.le l)
  have hY10 : 0 ≤ ∑ l ∈ Finset.range (cf.LL + 1), L5.K1R Jh l := Finset.sum_nonneg (fun l _ => L5.K1R_nonneg hJh.le l)
  have hXR10 : 0 ≤ ∑ l ∈ Finset.range (cf.LL + 1), L5.RK3 Jlr Jh l :=
    Finset.sum_nonneg (fun l _ => L5.RK3_nonneg hJh.le l)
  have hYR10 : 0 ≤ ∑ l ∈ Finset.range (cf.LL + 1), L5.RK1 Jlr Jh l :=
    Finset.sum_nonneg (fun l _ => L5.RK1_nonneg hJh.le l)
  have hT3 : 0 ≤ ∑' n, L5.K3R Jh (cf.LL + 1 + n) := tsum_nonneg (fun n => L5.K3R_nonneg hJh.le _)
  have hT1 : 0 ≤ ∑' n, L5.K1R Jh (cf.LL + 1 + n) := tsum_nonneg (fun n => L5.K1R_nonneg hJh.le _)
  have hTR3 : 0 ≤ ∑' n, L5.RK3 Jlr Jh (cf.LL + 1 + n) := tsum_nonneg (fun n => L5.RK3_nonneg hJh.le _)
  have hTR1 : 0 ≤ ∑' n, L5.RK1 Jlr Jh (cf.LL + 1 + n) := tsum_nonneg (fun n => L5.RK1_nonneg hJh.le _)
  have hmA : L5.regS (L5.RK3 Jlr Jh) (L5.K1R Jh) (L5.K3R Jh) cf.LL ≤
      L5.regionR (∑ l ∈ Finset.range (cf.LL + 1), L5.RK3 Jlr Jh l) XR2 (∑ l ∈ Finset.range (cf.LL + 1), L5.K1R Jh l) Y2
        (∑ l ∈ Finset.range (cf.LL + 1), L5.K3R Jh l) X2 :=
    L5.regionR_mono hXR10 hTR3 hY10 hT1 hX10 hT3 le_rfl hXR2le le_rfl hY2le le_rfl hX2le
  have hmB : L5.regS (L5.K3R Jh) (L5.RK1 Jlr Jh) (L5.K3R Jh) cf.LL ≤
      L5.regionR (∑ l ∈ Finset.range (cf.LL + 1), L5.K3R Jh l) X2 (∑ l ∈ Finset.range (cf.LL + 1), L5.RK1 Jlr Jh l) YR2
        (∑ l ∈ Finset.range (cf.LL + 1), L5.K3R Jh l) X2 :=
    L5.regionR_mono hX10 hT3 hYR10 hTR1 hX10 hT3 le_rfl hX2le le_rfl hYR2le le_rfl hX2le
  have hle : ∑ τ : Fin 3, ‖QL 4 cf.LL (RKhalf 4 J τ (Vop 4 J (one 4)))‖ ^ 2 ≤
      2 * L5.regionR (∑ l ∈ Finset.range (cf.LL + 1), L5.RK3 Jlr Jh l) XR2
          (∑ l ∈ Finset.range (cf.LL + 1), L5.K1R Jh l) Y2 (∑ l ∈ Finset.range (cf.LL + 1), L5.K3R Jh l) X2 +
        L5.regionR (∑ l ∈ Finset.range (cf.LL + 1), L5.K3R Jh l) X2 (∑ l ∈ Finset.range (cf.LL + 1), L5.RK1 Jlr Jh l) YR2
          (∑ l ∈ Finset.range (cf.LL + 1), L5.K3R Jh l) X2 := by
    linarith
  have hregA : (region
      (sumsS cf (fun l => rrS Jl l * k3S ks l) (rqS cf * m2S cf * krS cf Ja * krS cf Ja * krS cf Ja)).1
      (sumsS cf (k1S ks) (m2S cf * krS cf Ja)).1
      (sumsS cf (k3S ks) (m2S cf * krS cf Ja * krS cf Ja * krS cf Ja)).1).Mem
      (L5.regionR (∑ l ∈ Finset.range (cf.LL + 1), L5.RK3 Jlr Jh l) XR2 (∑ l ∈ Finset.range (cf.LL + 1), L5.K1R Jh l) Y2
        (∑ l ∈ Finset.range (cf.LL + 1), L5.K3R Jh l) X2) := by
    unfold region L5.regionR
    exact SI.mem_add (SI.mem_add (SI.mem_mul (SI.mem_mul hXR2m (SI.mem_add hY1 hY2m)) (SI.mem_add hX1 hX2m))
      (SI.mem_mul (SI.mem_mul hXR1 hY2m) (SI.mem_add hX1 hX2m))) (SI.mem_mul (SI.mem_mul hXR1 hY1) hX2m)
  have hregB : (region (sumsS cf (k3S ks) (m2S cf * krS cf Ja * krS cf Ja * krS cf Ja)).1
      (sumsS cf (fun l => rrS Jl l * k1S ks l) (rqS cf * m2S cf * krS cf Ja)).1
      (sumsS cf (k3S ks) (m2S cf * krS cf Ja * krS cf Ja * krS cf Ja)).1).Mem
      (L5.regionR (∑ l ∈ Finset.range (cf.LL + 1), L5.K3R Jh l) X2 (∑ l ∈ Finset.range (cf.LL + 1), L5.RK1 Jlr Jh l) YR2
        (∑ l ∈ Finset.range (cf.LL + 1), L5.K3R Jh l) X2) := by
    unfold region L5.regionR
    exact SI.mem_add (SI.mem_add (SI.mem_mul (SI.mem_mul hX2m (SI.mem_add hYR1 hYR2m)) (SI.mem_add hX1 hX2m))
      (SI.mem_mul (SI.mem_mul hX1 hYR2m) (SI.mem_add hX1 hX2m))) (SI.mem_mul (SI.mem_mul hX1 hYR1) hX2m)
  have hV := SI.mem_add (SI.mem_smulN 2 hregA) hregB
  have e2 : ((2 : ℤ) : ℝ) = 2 := by norm_num
  rw [e2] at hV
  have hV0 := le_trans (Finset.sum_nonneg (fun τ _ => sq_nonneg ‖QL 4 cf.LL (RKhalf 4 J τ (Vop 4 J (one 4)))‖)) hle
  have hhi := le_hi_of_memS (SI.mem_sqrt hV hV0)
  exact le_trans (Real.sqrt_le_sqrt hle) hhi

end G2Num.L5S
