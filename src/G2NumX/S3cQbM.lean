/-
G2NumX.S3cQb (L5.4 op mode for the small-J N = 3 core, Qb and RQb): `QbS3_holds`, `RQbS3_holds`. The boundary terms
vanish on box L = [0, L]³, so G2NumX.N3Qb's outside_le applies with the cut ME = L and no cube part: Qb once (a = c = k³, middle
weight k_h ≤ k_0, ≤ k_{L+1} beyond L), RQb three times (N3RQb's gR and gR_le; τ = 0, 2 with rr k³, the core's Fr; τ = 1 with
r_h² k_h ≤ m_all, ≤ m_Q beyond L, from the core's folds up to AE and the decrease of rr(l) k_l beyond AE, N3RQb's u_dec3 with
okm). The sums F, Fr are enclosed by the core's folds and gtail (sumsS_bound, at A = AE with K3T_ratio and rrR_ratio).
-/
import G2NumX.S3cTailsBM

set_option autoImplicit false
set_option exponentiation.threshold 1024

noncomputable section

namespace G2Num.L5S3

open G2S4a G2Kernel G2Num.PilotS3c

/-! ### the core's Qb, RQb and flags (truncConstsOp3's lets, verbatim) -/

def k3S (ks : Array SI) (l : ℕ) : SI := SI.smulN ((2 * l + 1 : Nat) : Int) (ks[l]! * ks[l]! * ks[l]!)
def rrS (Jl : SI) (l : ℕ) : SI := (SI.ofInt l / Jl + SI.one) * (SI.ofInt l / Jl + SI.one)
def rqS (cf : Cfg) : SI := rq1S cf * rq1S cf
def sumsS (cf : Cfg) (wf : ℕ → SI) (q : SI) : (SI × SI) × Bool :=
  (((Array.range (cf.LL + 1)).foldl (fun acc l => acc + wf l) SI.zero, (gtail (tlS cf wf) q).1), (gtail (tlS cf wf) q).2)
def mAllS (cf : Cfg) (ks : Array SI) (Jl : SI) : ℤ := (Array.range (cf.AE + 1)).foldl (fun a l => max a (rrS Jl l * ks[l]!).hi) 0
def mQS (cf : Cfg) (ks : Array SI) (Jl : SI) : ℤ :=
  (Array.range (cf.AE - cf.LL)).foldl (fun a i => max a (rrS Jl (cf.LL + 1 + i) * ks[cf.LL + 1 + i]!).hi) 0
def vxS (cf : Cfg) (Ja : SI) : SI := (SI.ofInt (cf.AE + 1) + Ja) / SI.ofInt cf.AE

theorem tc_QbS (cf : Cfg) (ks : Array SI) (BI : BTab) (Ja Jl : SI) :
    (truncConstsOp3 cf ks BI Ja Jl).Qb =
      (SI.sqrt (ks[0]! * (sumsS cf (k3S ks) (m2S cf * krS cf Ja * krS cf Ja * krS cf Ja)).1.2 *
        (SI.smulN 2 (sumsS cf (k3S ks) (m2S cf * krS cf Ja * krS cf Ja * krS cf Ja)).1.1 +
          (sumsS cf (k3S ks) (m2S cf * krS cf Ja * krS cf Ja * krS cf Ja)).1.2) +
        ks[cf.LL + 1]! * (sumsS cf (k3S ks) (m2S cf * krS cf Ja * krS cf Ja * krS cf Ja)).1.1 *
          (sumsS cf (k3S ks) (m2S cf * krS cf Ja * krS cf Ja * krS cf Ja)).1.1)).hi := rfl

theorem tc_RQbS (cf : Cfg) (ks : Array SI) (BI : BTab) (Ja Jl : SI) :
    (truncConstsOp3 cf ks BI Ja Jl).RQb =
      (SI.sqrt (SI.smulN 2 (ks[0]! *
          ((sumsS cf (fun l => rrS Jl l * k3S ks l) (rqS cf * m2S cf * krS cf Ja * krS cf Ja * krS cf Ja)).1.2 *
            ((sumsS cf (k3S ks) (m2S cf * krS cf Ja * krS cf Ja * krS cf Ja)).1.1 +
              (sumsS cf (k3S ks) (m2S cf * krS cf Ja * krS cf Ja * krS cf Ja)).1.2) +
          (sumsS cf (fun l => rrS Jl l * k3S ks l) (rqS cf * m2S cf * krS cf Ja * krS cf Ja * krS cf Ja)).1.1 *
            (sumsS cf (k3S ks) (m2S cf * krS cf Ja * krS cf Ja * krS cf Ja)).1.2)) +
        SI.pt (mAllS cf ks Jl) * (sumsS cf (k3S ks) (m2S cf * krS cf Ja * krS cf Ja * krS cf Ja)).1.2 *
          (SI.smulN 2 (sumsS cf (k3S ks) (m2S cf * krS cf Ja * krS cf Ja * krS cf Ja)).1.1 +
            (sumsS cf (k3S ks) (m2S cf * krS cf Ja * krS cf Ja * krS cf Ja)).1.2) +
        SI.smulN 2 (ks[cf.LL + 1]! *
          (sumsS cf (fun l => rrS Jl l * k3S ks l) (rqS cf * m2S cf * krS cf Ja * krS cf Ja * krS cf Ja)).1.1 *
          (sumsS cf (k3S ks) (m2S cf * krS cf Ja * krS cf Ja * krS cf Ja)).1.1) +
        SI.pt (mQS cf ks Jl) * (sumsS cf (k3S ks) (m2S cf * krS cf Ja * krS cf Ja * krS cf Ja)).1.1 *
          (sumsS cf (k3S ks) (m2S cf * krS cf Ja * krS cf Ja * krS cf Ja)).1.1)).hi := rfl

theorem tc_okS_qb (cf : Cfg) (ks : Array SI) (BI : BTab) (Ja Jl : SI) (h : (truncConstsOp3 cf ks BI Ja Jl).ok = true) :
    (m2S cf * krS cf Ja * krS cf Ja * krS cf Ja).hi < SQ ∧ (rqS cf * m2S cf * krS cf Ja * krS cf Ja * krS cf Ja).hi < SQ ∧
      (vxS cf Ja * vxS cf Ja * Ja / SI.ofInt (2 * cf.AE + 2)).hi < SQ := by
  obtain ⟨-, -, h3, h4, hm⟩ := peel7 h
  exact ⟨of_decide_eq_true h3, of_decide_eq_true h4, of_decide_eq_true hm⟩

/-! ### the S3c sums -/

theorem mem_k3S {ks : Array SI} {J : ℝ} {l : ℕ} (hk : (ks[l]!).Mem (kConc 3 l J)) : (k3S ks l).Mem (L5.K3T J l) := by
  have h := SI.mem_smulN ((2 * l + 1 : Nat) : Int) (SI.mem_mul (SI.mem_mul hk hk) hk)
  have e : ((((2 * l + 1 : Nat) : Int)) : ℝ) * (kConc 3 l J * kConc 3 l J * kConc 3 l J) = L5.K3T J l := by
    unfold L5.K3T; push_cast; ring
  rw [e] at h
  exact h

theorem mem_rrS {Jl : SI} {Jlr : ℝ} (hJ : Jl.Mem Jlr) (hlo : 0 < Jl.lo) (l : ℕ) : (rrS Jl l).Mem (L5.rrR Jlr l) := by
  unfold rrS L5.rrR
  have h1 : (SI.ofInt (l : ℤ)).Mem (l : ℝ) := by have := SI.mem_ofInt (l : ℤ); push_cast at this; exact this
  have hv := SI.mem_add (SI.mem_div h1 hJ (Or.inl hlo)) mem_oneS
  rw [show ((l : ℝ) / Jlr + 1) ^ 2 = ((l : ℝ) / Jlr + 1) * ((l : ℝ) / Jlr + 1) by ring]
  exact SI.mem_mul hv hv

theorem sumsS_bound {cf : Cfg} {wf : ℕ → SI} {q : SI} {a : ℕ → ℝ} {qr : ℝ} (hLA : cf.LL < cf.AE)
    (ha : ∀ l, 0 ≤ a l) (hw : ∀ l ≤ cf.AE, (wf l).Mem (a l)) (hq : q.Mem qr) (hflag : q.hi < SQ) (hq0 : 0 ≤ qr)
    (hr : ∀ l, cf.AE ≤ l → a (l + 1) ≤ qr * a l) :
    Summable a ∧ (sumsS cf wf q).1.1.Mem (L5.lowS a cf.LL) ∧
      ∃ X2 : ℝ, (sumsS cf wf q).1.2.Mem X2 ∧ ∑' n, a (cf.LL + 1 + n) ≤ X2 := by
  obtain ⟨hs, htl, -⟩ := L5.tail_bound (a := a) (q := qr) hLA ha hq0 (lt_one_ofS hq hflag) hr
  refine ⟨hs, ?_, ?_⟩
  · have h := mem_foldl_addS wf a (cf.LL + 1) (fun l hl => hw l (by omega))
    rw [Array.foldl_map] at h
    exact h
  · have hm : 0 < cf.AE - cf.LL := by omega
    have hg := mem_gtailS hm (fun i => wf (cf.LL + 1 + i)) (fun i => a (cf.LL + 1 + i)) (fun i hi => hw _ (by omega)) hq
      hflag
    refine ⟨∑ i ∈ Finset.range (cf.AE - cf.LL), a (cf.LL + 1 + i) +
      a (cf.LL + 1 + (cf.AE - cf.LL - 1)) * (qr / (1 - qr)), hg, ?_⟩
    rw [show cf.LL + 1 + (cf.AE - cf.LL - 1) = cf.AE by omega]; exact htl

/-- the common setting: interval facts, the F sums (with ratio m2 kr³) and the k table -/
theorem qbS_env {iv : IvData} {cf : Cfg} (hH : HypS3 iv cf) (hok : (tcOfS3 iv cf).ok = true) :
    let Jh := G2Num.LinkS3c.J0S3 iv + G2Num.LinkS3c.hS3 iv
    let Ja := SI.pt (J0Qs3 iv + hQs3 iv)
    0 < Jh ∧ Ja.Mem Jh ∧ cf.LL = iv.L ∧ cf.LL < cf.AE ∧ 1 ≤ cf.AE ∧
      (∀ l ≤ cf.AE + 1, ((ksOfS3 iv cf)[l]!).Mem (kConc 3 l Jh)) ∧
      Summable (L5.K3T Jh) ∧ (sumsS cf (k3S (ksOfS3 iv cf)) (m2S cf * krS cf Ja * krS cf Ja * krS cf Ja)).1.1.Mem
        (L5.lowS (L5.K3T Jh) cf.LL) ∧
      ∃ X2 : ℝ, (sumsS cf (k3S (ksOfS3 iv cf)) (m2S cf * krS cf Ja * krS cf Ja * krS cf Ja)).1.2.Mem X2 ∧
        ∑' n, L5.K3T Jh (cf.LL + 1 + n) ≤ X2 := by
  intro Jh Ja
  have hks := ksS3_holds iv cf hH
  have hJa := ptJa_mem hH
  obtain ⟨_, _, _, _, _, he, hhe, hpos, hcf⟩ := hH
  have hLL : cf.LL = iv.L := by unfold Cfg.LL; exact hcf
  have hAE : cf.AE = iv.L + 20 := by unfold Cfg.AE; omega
  obtain ⟨_, hJh⟩ := endpointsS3_pos he hhe hpos
  unfold tcOfS3 at hok
  obtain ⟨hqF, -, -⟩ := tc_okS_qb _ _ _ _ _ hok
  obtain ⟨hm2, hkr, -⟩ := mem_ratios cf (by omega) hJa
  have hm20 : 0 ≤ L5.m2R3 cf.AE := by unfold L5.m2R3; positivity
  have hkr0 : 0 ≤ L5.krR3 cf.AE Jh := by unfold L5.krR3; exact div_nonneg hJh.le (by positivity)
  obtain ⟨hs3, hX1, X2, hX2m, hX2le⟩ := sumsS_bound (cf := cf) (wf := k3S (ksOfS3 iv cf)) (a := L5.K3T Jh) (by omega)
    (L5.K3T_nonneg hJh.le) (fun l hl => mem_k3S (hks l (by omega))) (SI.mem_mul (SI.mem_mul (SI.mem_mul hm2 hkr) hkr) hkr)
    hqF (mul_nonneg (mul_nonneg (mul_nonneg hm20 hkr0) hkr0) hkr0) (fun l hl => L5.K3T_ratio hJh hl)
  exact ⟨hJh, hJa, hLL, by omega, by omega, hks, hs3, hX1, X2, hX2m, hX2le⟩

/-! ### L5.4 op mode, model 3: Qb -/

theorem QbS3_holds : stmt_QbS3 := by
  intro iv cf hH hok J hJ
  obtain ⟨hJh, -, hLL, hLA, -, hks, hs3, hX1, X2, hX2m, hX2le⟩ := qbS_env hH hok
  obtain ⟨_, _, _, _, _, he, hhe, hpos, _⟩ := hH
  obtain ⟨hJl, _⟩ := endpointsS3_pos he hhe hpos
  have hJ0 : 0 < J := lt_of_lt_of_le hJl hJ.1
  have hJJ : J ≤ G2Num.LinkS3c.J0S3 iv + G2Num.LinkS3c.hS3 iv := hJ.2
  rw [← hLL]
  unfold tcOfS3
  rw [tc_QbS]
  set Jh := G2Num.LinkS3c.J0S3 iv + G2Num.LinkS3c.hS3 iv with hJhd
  set ks := ksOfS3 iv cf with hksd
  set Ja := SI.pt (J0Qs3 iv + hQs3 iv) with hJad
  have nh := fun l => L5.kConc3_nonneg hJh.le l
  have hout := L5.outside_le (f := fun s => if s ∈ G2S4a.box cf.LL then 0 else
      kS 3 J s * (kConc 3 (s 0) J * kConc 3 (s 2) J) ^ 2 * Theta 3 s) (norm_QL_bvec_sq (by norm_num) hJ0 cf.LL)
    (ME := cf.LL) (a := fun l => kConc 3 l Jh ^ 3) (w := fun h => kConc 3 h J) (c := fun l => kConc 3 l Jh ^ 3)
    (AD := L5.K3T Jh) (CD := L5.K3T Jh) (W0 := kConc 3 0 Jh) (W1 := kConc 3 (cf.LL + 1) Jh)
    (fun s => by
      show 0 ≤ (if s ∈ G2S4a.box cf.LL then 0 else kS 3 J s * (kConc 3 (s 0) J * kConc 3 (s 2) J) ^ 2 * Theta 3 s)
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (mul_nonneg (kS_nonneg (by norm_num) hJ0.le _) (sq_nonneg _)) (Theta_nonneg _))
    (fun l => pow_nonneg (nh l) 3) (fun l => pow_nonneg (nh l) 3) (nh 0) (nh _) (fun l => rfl) (fun l => rfl)
    (fun s h0 h1 h2 => by
      show (if s ∈ G2S4a.box cf.LL then 0 else kS 3 J s * (kConc 3 (s 0) J * kConc 3 (s 2) J) ^ 2 * Theta 3 s) = 0
      exact ite_eq_left ((L5.mem_box_iff cf.LL s).mpr ⟨h0, h1, h2⟩))
    (fun s => by
      show (if s ∈ G2S4a.box cf.LL then 0 else kS 3 J s * (kConc 3 (s 0) J * kConc 3 (s 2) J) ^ 2 * Theta 3 s) ≤
        kConc 3 (s 0) Jh ^ 3 * kConc 3 (s 1) J * kConc 3 (s 2) Jh ^ 3 * Theta 3 s
      have hT := Theta_nonneg (N := 3) s
      have m := fun l => kConc_mono (N := 3) (by norm_num) l hJ0.le hJJ
      have nJ := fun l => L5.kConc3_nonneg hJ0.le l
      have hR0 : 0 ≤ kConc 3 (s 0) Jh ^ 3 * kConc 3 (s 1) J * kConc 3 (s 2) Jh ^ 3 * Theta 3 s :=
        mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (nh _) 3) (nJ _)) (pow_nonneg (nh _) 3)) hT
      split_ifs
      · exact hR0
      · have e : kS 3 J s * (kConc 3 (s 0) J * kConc 3 (s 2) J) ^ 2 =
            kConc 3 (s 0) J ^ 3 * kConc 3 (s 1) J * kConc 3 (s 2) J ^ 3 := by
          unfold kS; rw [Fin.prod_univ_three]; ring
        rw [e]
        refine mul_le_mul_of_nonneg_right ?_ hT
        exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (nJ _) (m _) 3) (nJ _))
          (pow_le_pow_left₀ (nJ _) (m _) 3) (pow_nonneg (nJ _) 3) (mul_nonneg (pow_nonneg (nh _) 3) (nJ _)))
    (fun h => (L5.kw3 hJ0 hJJ cf.LL h).1) (fun h hh => (L5.kw3 hJ0 hJJ cf.LL h).2 hh) hs3 hs3 hX2le hX2le
  have hle : ‖QL 3 cf.LL (bvec 3 J)‖ ^ 2 ≤ kConc 3 0 Jh * X2 * (2 * L5.lowS (L5.K3T Jh) cf.LL + X2) +
      kConc 3 (cf.LL + 1) Jh * L5.lowS (L5.K3T Jh) cf.LL * L5.lowS (L5.K3T Jh) cf.LL := by
    have e : kConc 3 0 Jh * ((L5.lowS (L5.K3T Jh) cf.LL + X2) * (L5.lowS (L5.K3T Jh) cf.LL + X2) -
        L5.lowS (L5.K3T Jh) cf.LL * L5.lowS (L5.K3T Jh) cf.LL) +
        kConc 3 (cf.LL + 1) Jh * (L5.lowS (L5.K3T Jh) cf.LL * L5.lowS (L5.K3T Jh) cf.LL) =
        kConc 3 0 Jh * X2 * (2 * L5.lowS (L5.K3T Jh) cf.LL + X2) +
          kConc 3 (cf.LL + 1) Jh * L5.lowS (L5.K3T Jh) cf.LL * L5.lowS (L5.K3T Jh) cf.LL := by ring
    rw [e] at hout
    exact hout
  have hV := SI.mem_add (SI.mem_mul (SI.mem_mul (hks 0 (by omega)) hX2m) (SI.mem_add (SI.mem_smulN 2 hX1) hX2m))
    (SI.mem_mul (SI.mem_mul (hks (cf.LL + 1) (by omega)) hX1) hX1)
  have e2 : ((2 : ℤ) : ℝ) = 2 := by norm_num
  rw [e2] at hV
  have hV0 := le_trans (sq_nonneg _) hle
  have hhi := le_hi_of_memS (SI.mem_sqrt hV hV0)
  calc ‖QL 3 cf.LL (bvec 3 J)‖ = Real.sqrt (‖QL 3 cf.LL (bvec 3 J)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ _ := Real.sqrt_le_sqrt hle
    _ ≤ _ := hhi

/-! ### L5.4 op mode, model 3: RQb -/

theorem RQbS3_holds : stmt_RQbS3 := by
  intro iv cf hH hok J hJ
  obtain ⟨hJh, hJa, hLL, hLA, hA1, hks, hs3, hX1, X2, hX2m, hX2le⟩ := qbS_env hH hok
  have hJlm := ptJl_mem hH
  obtain ⟨_, _, _, _, _, he, hhe, hpos, hcf⟩ := hH
  obtain ⟨hJl0, _⟩ := endpointsS3_pos he hhe hpos
  have hJ0 : 0 < J := lt_of_lt_of_le hJl0 hJ.1
  have hJJ : J ≤ G2Num.LinkS3c.J0S3 iv + G2Num.LinkS3c.hS3 iv := hJ.2
  have hJlJ : G2Num.LinkS3c.J0S3 iv - G2Num.LinkS3c.hS3 iv ≤ J := hJ.1
  have hlo : 0 < (SI.pt (J0Qs3 iv - hQs3 iv)).lo := hpos
  rw [← hLL]
  unfold tcOfS3 at hok ⊢
  obtain ⟨-, hqFr, hqm⟩ := tc_okS_qb _ _ _ _ _ hok
  rw [tc_RQbS]
  set Jh := G2Num.LinkS3c.J0S3 iv + G2Num.LinkS3c.hS3 iv with hJhd
  set Jlr := G2Num.LinkS3c.J0S3 iv - G2Num.LinkS3c.hS3 iv with hJlrd
  set ks := ksOfS3 iv cf with hksd
  set Ja := SI.pt (J0Qs3 iv + hQs3 iv) with hJad
  set Jl := SI.pt (J0Qs3 iv - hQs3 iv) with hJld
  have nh := fun l => L5.kConc3_nonneg hJh.le l
  have h2Q : (0 : ℝ) < 2 ^ Q := by positivity
  -- the Fr sums: rr(l) K3T(l), ratio rqR m2R3 krR3³
  obtain ⟨hm2, hkr, hrq1⟩ := mem_ratios cf (by omega) hJa
  have hrq0 : 0 ≤ L5.rqR cf.AE := by unfold L5.rqR; positivity
  have hm20 : 0 ≤ L5.m2R3 cf.AE := by unfold L5.m2R3; positivity
  have hkr0 : 0 ≤ L5.krR3 cf.AE Jh := by unfold L5.krR3; exact div_nonneg hJh.le (by positivity)
  have hrq : (rqS cf).Mem (L5.rqR cf.AE) := SI.mem_mul hrq1 hrq1
  obtain ⟨hr3, hXR1, XR2, hXR2m, hXR2le⟩ := sumsS_bound (cf := cf) (wf := fun l => rrS Jl l * k3S ks l)
    (a := fun l => L5.rrR Jlr l * L5.K3T Jh l) hLA (fun l => mul_nonneg (L5.rrR_nonneg _ _) (L5.K3T_nonneg hJh.le l))
    (fun l hl => SI.mem_mul (mem_rrS hJlm hlo l) (mem_k3S (hks l (by omega))))
    (SI.mem_mul (SI.mem_mul (SI.mem_mul (SI.mem_mul hrq hm2) hkr) hkr) hkr) hqFr
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hrq0 hm20) hkr0) hkr0) hkr0)
    (fun l hl => show L5.rrR Jlr (l + 1) * L5.K3T Jh (l + 1) ≤ (L5.rqR cf.AE * L5.m2R3 cf.AE * L5.krR3 cf.AE Jh *
        L5.krR3 cf.AE Jh * L5.krR3 cf.AE Jh) * (L5.rrR Jlr l * L5.K3T Jh l) by
      calc L5.rrR Jlr (l + 1) * L5.K3T Jh (l + 1) ≤ (L5.rqR cf.AE * L5.rrR Jlr l) *
            ((L5.m2R3 cf.AE * L5.krR3 cf.AE Jh * L5.krR3 cf.AE Jh * L5.krR3 cf.AE Jh) * L5.K3T Jh l) :=
          mul_le_mul (L5.rrR_ratio hJl0 hA1 hl) (L5.K3T_ratio hJh hl) (L5.K3T_nonneg hJh.le _)
            (mul_nonneg hrq0 (L5.rrR_nonneg _ _))
        _ = (L5.rqR cf.AE * L5.m2R3 cf.AE * L5.krR3 cf.AE Jh * L5.krR3 cf.AE Jh * L5.krR3 cf.AE Jh) *
            (L5.rrR Jlr l * L5.K3T Jh l) := by ring)
  -- okm: rr(l) k_l(Jh) decreases beyond AE
  have hq : ((cf.AE : ℝ) + 1 + Jh) / cf.AE * (((cf.AE : ℝ) + 1 + Jh) / cf.AE) * Jh / (2 * (cf.AE : ℝ) + 2) < 1 := by
    have hp : ∀ z : ℤ, 0 < z → 0 < (SI.ofInt z).lo := fun z hz => by show 0 < z * SQ; exact mul_pos hz SQ_pos
    have hvx := SI.mem_div (SI.mem_add (SI.mem_ofInt ((cf.AE : ℤ) + 1)) hJa) (SI.mem_ofInt (cf.AE : ℤ))
      (Or.inl (hp _ (by omega)))
    have h := lt_one_ofS (SI.mem_div (SI.mem_mul (SI.mem_mul hvx hvx) hJa) (SI.mem_ofInt (2 * (cf.AE : ℤ) + 2))
      (Or.inl (hp _ (by omega)))) hqm
    push_cast at h
    exact h
  have hdec : ∀ l, cf.AE ≤ l → L5.rrR Jlr l * kConc 3 l Jh ≤ L5.rrR Jlr cf.AE * kConc 3 cf.AE Jh := fun l hl => by
    have := L5.u_dec3 hJh hJl0 hA1 hq (l - cf.AE)
    rwa [show cf.AE + (l - cf.AE) = l by omega] at this
  have hcap : ∀ (W : ℝ) (lo : ℕ), lo ≤ cf.AE → (∀ l, lo ≤ l → l ≤ cf.AE → L5.rrR Jlr l * kConc 3 l Jh ≤ W) →
      ∀ h, lo ≤ h → rate 3 h J ^ 2 * kConc 3 h J ≤ W := fun W lo hlo' hW h hh => by
    have h1 : rate 3 h J ^ 2 * kConc 3 h J ≤ L5.rrR Jlr h * kConc 3 h Jh :=
      mul_le_mul (L5.rate_sq_le3 hJl0 hJlJ h) (kConc_mono (N := 3) (by norm_num) h hJ0.le hJJ) (L5.kConc3_nonneg hJ0.le h)
        (L5.rrR_nonneg _ _)
    by_cases hA : h ≤ cf.AE
    · exact le_trans h1 (hW h hh hA)
    · exact le_trans h1 (le_trans (hdec h (by omega)) (hW _ hlo' le_rfl))
  have hku : ∀ l ≤ cf.AE, L5.rrR Jlr l * kConc 3 l Jh ≤ ((rrS Jl l * ks[l]!).hi : ℝ) / 2 ^ Q := fun l hl =>
    le_hi_of_memS (SI.mem_mul (mem_rrS hJlm hlo l) (hks l (by omega)))
  obtain ⟨hmu0, hmu⟩ := L5.foldmax_ge (fun l => (rrS Jl l * ks[l]!).hi) (cf.AE + 1)
  obtain ⟨hmQ0, hmQ⟩ := L5.foldmax_ge (fun i => (rrS Jl (cf.LL + 1 + i) * ks[cf.LL + 1 + i]!).hi) (cf.AE - cf.LL)
  have hW0 := hcap ((mAllS cf ks Jl : ℝ) / 2 ^ Q) 0 (Nat.zero_le _) (fun l _ hl => le_trans (hku l hl)
    (div_le_div_of_nonneg_right (by exact_mod_cast (hmu l (by omega) : (rrS Jl l * ks[l]!).hi ≤ mAllS cf ks Jl)) h2Q.le))
  have hW1 := hcap ((mQS cf ks Jl : ℝ) / 2 ^ Q) (cf.LL + 1) (by omega) (fun l hl1 hl2 => by
    have h3 := (hmQ (l - cf.LL - 1) (by omega) :
      (rrS Jl (cf.LL + 1 + (l - cf.LL - 1)) * ks[cf.LL + 1 + (l - cf.LL - 1)]!).hi ≤ mQS cf ks Jl)
    rw [show cf.LL + 1 + (l - cf.LL - 1) = l by omega] at h3
    exact le_trans (hku l hl2) (div_le_div_of_nonneg_right (by exact_mod_cast h3) h2Q.le))
  -- the three τ-sums (outside_le at the cut L: gR vanishes on box L)
  have hgR : ∀ τ : Fin 3, HasSum (L5.gR J cf.LL τ) (‖QL 3 cf.LL (RKhalf 3 J τ (Vop 3 J (one 3)))‖ ^ 2) := fun τ =>
    norm_QL_RKhalf_V_sq (by norm_num) hJ0 cf.LL τ
  have hz : ∀ (τ : Fin 3) (s : Fin 3 → ℕ), s 0 ≤ cf.LL → s 1 ≤ cf.LL → s 2 ≤ cf.LL → L5.gR J cf.LL τ s = 0 :=
    fun τ s h0 h1 h2 => by unfold L5.gR; exact ite_eq_left ((L5.mem_box_iff cf.LL s).mpr ⟨h0, h1, h2⟩)
  have hR : ∀ s : Fin 3 → ℕ, 0 ≤ kConc 3 (s 0) Jh ^ 3 * kConc 3 (s 1) J * kConc 3 (s 2) Jh ^ 3 * Theta 3 s := fun s =>
    mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (nh _) 3) (L5.kConc3_nonneg hJ0.le _)) (pow_nonneg (nh _) 3)) (Theta_nonneg _)
  have hO0 := L5.outside_le (hgR 0) (fun s => (L5.gR_le hJ0 hJJ cf.LL 0 s).1) (ME := cf.LL)
    (a := fun l => L5.rrR Jlr l * kConc 3 l Jh ^ 3) (w := fun h => kConc 3 h J) (c := fun l => kConc 3 l Jh ^ 3)
    (AD := fun l => L5.rrR Jlr l * L5.K3T Jh l) (CD := L5.K3T Jh) (W0 := kConc 3 0 Jh) (W1 := kConc 3 (cf.LL + 1) Jh)
    (fun l => mul_nonneg (L5.rrR_nonneg _ _) (pow_nonneg (nh l) 3)) (fun l => pow_nonneg (nh l) 3) (nh 0) (nh _)
    (fun l => show (2 * (l : ℝ) + 1) * (L5.rrR Jlr l * kConc 3 l Jh ^ 3) = L5.rrR Jlr l * L5.K3T Jh l by unfold L5.K3T; ring)
    (fun l => rfl) (hz 0)
    (fun s => show L5.gR J cf.LL 0 s ≤ L5.rrR Jlr (s 0) * kConc 3 (s 0) Jh ^ 3 * kConc 3 (s 1) J * kConc 3 (s 2) Jh ^ 3 *
        Theta 3 s by
      calc L5.gR J cf.LL 0 s
          ≤ rate 3 (s 0) J ^ 2 * (kConc 3 (s 0) Jh ^ 3 * kConc 3 (s 1) J * kConc 3 (s 2) Jh ^ 3 * Theta 3 s) :=
            (L5.gR_le hJ0 hJJ cf.LL 0 s).2
        _ ≤ L5.rrR Jlr (s 0) * (kConc 3 (s 0) Jh ^ 3 * kConc 3 (s 1) J * kConc 3 (s 2) Jh ^ 3 * Theta 3 s) :=
            mul_le_mul_of_nonneg_right (L5.rate_sq_le3 hJl0 hJlJ _) (hR s)
        _ = _ := by ring)
    (fun h => (L5.kw3 hJ0 hJJ cf.LL h).1) (fun h hh => (L5.kw3 hJ0 hJJ cf.LL h).2 hh) hr3 hs3 hXR2le hX2le
  have hO2 := L5.outside_le (hgR 2) (fun s => (L5.gR_le hJ0 hJJ cf.LL 2 s).1) (ME := cf.LL)
    (a := fun l => kConc 3 l Jh ^ 3) (w := fun h => kConc 3 h J) (c := fun l => L5.rrR Jlr l * kConc 3 l Jh ^ 3)
    (AD := L5.K3T Jh) (CD := fun l => L5.rrR Jlr l * L5.K3T Jh l) (W0 := kConc 3 0 Jh) (W1 := kConc 3 (cf.LL + 1) Jh)
    (fun l => pow_nonneg (nh l) 3) (fun l => mul_nonneg (L5.rrR_nonneg _ _) (pow_nonneg (nh l) 3)) (nh 0) (nh _)
    (fun l => rfl)
    (fun l => show (2 * (l : ℝ) + 1) * (L5.rrR Jlr l * kConc 3 l Jh ^ 3) = L5.rrR Jlr l * L5.K3T Jh l by unfold L5.K3T; ring)
    (hz 2)
    (fun s => show L5.gR J cf.LL 2 s ≤ kConc 3 (s 0) Jh ^ 3 * kConc 3 (s 1) J * (L5.rrR Jlr (s 2) * kConc 3 (s 2) Jh ^ 3) *
        Theta 3 s by
      calc L5.gR J cf.LL 2 s
          ≤ rate 3 (s 2) J ^ 2 * (kConc 3 (s 0) Jh ^ 3 * kConc 3 (s 1) J * kConc 3 (s 2) Jh ^ 3 * Theta 3 s) :=
            (L5.gR_le hJ0 hJJ cf.LL 2 s).2
        _ ≤ L5.rrR Jlr (s 2) * (kConc 3 (s 0) Jh ^ 3 * kConc 3 (s 1) J * kConc 3 (s 2) Jh ^ 3 * Theta 3 s) :=
            mul_le_mul_of_nonneg_right (L5.rate_sq_le3 hJl0 hJlJ _) (hR s)
        _ = _ := by ring)
    (fun h => (L5.kw3 hJ0 hJJ cf.LL h).1) (fun h hh => (L5.kw3 hJ0 hJJ cf.LL h).2 hh) hs3 hr3 hX2le hXR2le
  have hO1 := L5.outside_le (hgR 1) (fun s => (L5.gR_le hJ0 hJJ cf.LL 1 s).1) (ME := cf.LL)
    (a := fun l => kConc 3 l Jh ^ 3) (w := fun h => rate 3 h J ^ 2 * kConc 3 h J) (c := fun l => kConc 3 l Jh ^ 3)
    (AD := L5.K3T Jh) (CD := L5.K3T Jh) (W0 := (mAllS cf ks Jl : ℝ) / 2 ^ Q) (W1 := (mQS cf ks Jl : ℝ) / 2 ^ Q)
    (fun l => pow_nonneg (nh l) 3) (fun l => pow_nonneg (nh l) 3)
    (div_nonneg (by exact_mod_cast (hmu0 : 0 ≤ mAllS cf ks Jl)) h2Q.le)
    (div_nonneg (by exact_mod_cast (hmQ0 : 0 ≤ mQS cf ks Jl)) h2Q.le) (fun l => rfl) (fun l => rfl) (hz 1)
    (fun s => show L5.gR J cf.LL 1 s ≤ kConc 3 (s 0) Jh ^ 3 * (rate 3 (s 1) J ^ 2 * kConc 3 (s 1) J) *
        kConc 3 (s 2) Jh ^ 3 * Theta 3 s from le_trans (L5.gR_le hJ0 hJJ cf.LL 1 s).2 (le_of_eq (by ring)))
    (fun h => hW0 h (Nat.zero_le h)) (fun h hh => hW1 h hh) hs3 hs3 hX2le hX2le
  -- the real bound and the SI enclosure
  have hle : ∑ τ : Fin 3, ‖QL 3 cf.LL (RKhalf 3 J τ (Vop 3 J (one 3)))‖ ^ 2 ≤
      2 * (kConc 3 0 Jh * (XR2 * (L5.lowS (L5.K3T Jh) cf.LL + X2) +
        L5.lowS (fun l => L5.rrR Jlr l * L5.K3T Jh l) cf.LL * X2)) +
      (mAllS cf ks Jl : ℝ) / 2 ^ Q * X2 * (2 * L5.lowS (L5.K3T Jh) cf.LL + X2) +
      2 * (kConc 3 (cf.LL + 1) Jh * L5.lowS (fun l => L5.rrR Jlr l * L5.K3T Jh l) cf.LL * L5.lowS (L5.K3T Jh) cf.LL) +
      (mQS cf ks Jl : ℝ) / 2 ^ Q * L5.lowS (L5.K3T Jh) cf.LL * L5.lowS (L5.K3T Jh) cf.LL := by
    rw [Fin.sum_univ_three]
    linarith
  have hV := SI.mem_add (SI.mem_add (SI.mem_add
    (SI.mem_smulN 2 (SI.mem_mul (hks 0 (by omega)) (SI.mem_add (SI.mem_mul hXR2m (SI.mem_add hX1 hX2m))
      (SI.mem_mul hXR1 hX2m))))
    (SI.mem_mul (SI.mem_mul (SI.mem_pt (mAllS cf ks Jl)) hX2m) (SI.mem_add (SI.mem_smulN 2 hX1) hX2m)))
    (SI.mem_smulN 2 (SI.mem_mul (SI.mem_mul (hks (cf.LL + 1) (by omega)) hXR1) hX1)))
    (SI.mem_mul (SI.mem_mul (SI.mem_pt (mQS cf ks Jl)) hX1) hX1)
  have e2 : ((2 : ℤ) : ℝ) = 2 := by norm_num
  rw [e2] at hV
  have hV0 := le_trans (Finset.sum_nonneg (fun τ _ => sq_nonneg ‖QL 3 cf.LL (RKhalf 3 J τ (Vop 3 J (one 3)))‖)) hle
  exact le_trans (Real.sqrt_le_sqrt hle) (le_hi_of_memS (SI.mem_sqrt hV hV0))

end G2Num.L5S3
