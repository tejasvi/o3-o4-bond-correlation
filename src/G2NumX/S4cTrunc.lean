/-
G2NumX.S4cTrunc (L5.4 op mode for the small-J core c, first part): `tauInfS_holds`, `cQS_holds`, `rQS_holds`.
expI of the small-J core maps under φ onto core 5c's expI (the Taylor loop and the squaring loop by List.foldl_hom), so 
mem_expI applies. τ∞ and c bound e^{2J} κ_Q^op and e^{2J} (k_0³ κ_Q^op)^{1/2} with κ_Q^op = k_{L+1} k_0² from the k table at J0 + h
(ksS_holds; k increasing in J). r_Q: the running maximum over L + 1 ≤ l ≤ AE = L + 20 (bessel_rS_holds, bessel_kS_holds) and the
decrease of r_l (k_l/k_{L+1})^{1/2} beyond AE (N = 4 lemmas g_tail, tail_ratio_le), with qr5 checked by ok.
-/
import G2NumX.S4cBessel
import G2Num.L5TruncR

set_option autoImplicit false
set_option exponentiation.threshold 1024

noncomputable section

namespace G2Num.L5S

open G2S4a G2Kernel G2Num.PilotS4c

/-! ### expI under the field map -/

def expStepS (y : SI) (s : SI × SI) (m : ℕ) : SI × SI := ((s.1 * y).divN (m : Int), s.2 + (s.1 * y).divN (m : Int))

theorem expSmallS_spec (y : SI) : expSmall y = ((List.range' 1 100).foldl (expStepS y) (SI.one, SI.one)).2.addRad 2 := by
  simp only [expSmall, Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    add_tsub_cancel_right, Nat.div_one, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure]
  rfl

/-- the halving exponent of the small-J expPt -/
def expKS (x : ℤ) : ℕ := if x.natAbs ≤ SQ.toNat / 2 then 0 else Nat.log2 (x.natAbs / (SQ.toNat / 2)) + 1

theorem expPtS_spec (x : ℤ) : expPt x = (List.range' 0 (expKS x)).foldl (fun e _ => e * e)
    (expSmall ⟨fdiv x ((2 ^ expKS x : ℕ) : ℤ), cdiv x ((2 ^ expKS x : ℕ) : ℤ)⟩) := by
  simp only [expPt, Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, tsub_zero,
    add_tsub_cancel_right, Nat.div_one, List.forIn_pure_yield_eq_foldl]
  rfl

theorem phi_divN (a : SI) (n : ℤ) : phiSI (SI.divN a n) = G2Num.PilotF5c.SI.divN (phiSI a) n := rfl
theorem phi_addRad (a : SI) (r : ℤ) : phiSI (SI.addRad a r) = G2Num.PilotF5c.SI.addRad (phiSI a) r := rfl
theorem phi_SIone : phiSI SI.one = G2Num.PilotF5c.SI.one := rfl
theorem expK_eq (x : ℤ) : expKS x = G2Num.PilotF5c.expK x := rfl

theorem phi_expSmall (y : SI) : phiSI (expSmall y) = G2Num.PilotF5c.expSmall (phiSI y) := by
  rw [expSmallS_spec, G2Num.PilotF5c.expSmall_spec, phi_addRad]
  have h := List.foldl_hom (fun s : SI × SI => (phiSI s.1, phiSI s.2)) (g₁ := expStepS y)
    (g₂ := G2Num.PilotF5c.expStep (phiSI y)) (l := List.range' 1 100) (init := (SI.one, SI.one)) (fun s m => by
      simp only [expStepS, G2Num.PilotF5c.expStep]
      rw [phi_divN, phi_add, phi_divN, phi_mul])
  rw [phi_SIone] at h
  rw [h]

theorem phi_expPt (x : ℤ) : phiSI (expPt x) = G2Num.PilotF5c.expPt x := by
  rw [expPtS_spec, G2Num.PilotF5c.expPt_spec, expK_eq,
    ← List.foldl_hom phiSI (g₁ := fun e _ => e * e) (g₂ := fun e _ => e * e) (fun e _ => (phi_mul e e).symm),
    phi_expSmall]
  rfl

theorem phi_expI (a : SI) : phiSI (expI a) = G2Num.PilotF5c.expI (phiSI a) := by
  have h1 : (expPt a.lo).lo = (G2Num.PilotF5c.expPt a.lo).lo := congrArg G2Num.PilotF5c.SI.lo (phi_expPt a.lo)
  have h2 : (expPt a.hi).hi = (G2Num.PilotF5c.expPt a.hi).hi := congrArg G2Num.PilotF5c.SI.hi (phi_expPt a.hi)
  show (⟨(expPt a.lo).lo, (expPt a.hi).hi⟩ : G2Num.PilotF5c.SI) =
    ⟨(G2Num.PilotF5c.expPt a.lo).lo, (G2Num.PilotF5c.expPt a.hi).hi⟩
  rw [h1, h2]

theorem mem_expIS {a : SI} {z : ℝ} (ha : a.Mem z) : (expI a).Mem (Real.exp z) := by
  rw [phi_mem, phi_expI]
  exact G2Num.PilotF5c.mem_expI ((phi_mem a z).1 ha)

theorem le_hi_of_memS {A : SI} {x : ℝ} (h : A.Mem x) : x ≤ (A.hi : ℝ) / 2 ^ Q := by
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  rw [le_div_iff₀ hQ]; exact h.2

/-! ### τ∞ and c, op mode -/

theorem tc_tauInfS (cf : Cfg) (ks : Array SI) (BI : BTab) (Ja Jl : SI) :
    (truncConstsOp cf ks BI Ja Jl).tauInf = (expI (SI.smulN 2 Ja) * (ks[cf.LL + 1]! * ks[0]! * ks[0]!)).hi := rfl

theorem tc_cQS (cf : Cfg) (ks : Array SI) (BI : BTab) (Ja Jl : SI) :
    (truncConstsOp cf ks BI Ja Jl).cQ =
      (expI (SI.smulN 2 Ja) * SI.sqrt (ks[0]! * ks[0]! * ks[0]! * (ks[cf.LL + 1]! * ks[0]! * ks[0]!))).hi := rfl

/-- the common bounds of τ∞ and c: the endpoints, e^{2 Jh} and the k table entries 0 and L + 1 -/
theorem truncS_common {iv : IvData} {cf : Cfg} (hH : HypS iv cf) {J : ℝ} (hJ : J ∈ IvlS iv) :
    0 < G2Num.Link5c.J0S iv + G2Num.Link5c.hS iv ∧ 0 < J ∧ J ≤ G2Num.Link5c.J0S iv + G2Num.Link5c.hS iv ∧
    (expI (SI.smulN 2 (SI.pt (J0Qs iv + hQs iv)))).Mem (Real.exp (2 * (G2Num.Link5c.J0S iv + G2Num.Link5c.hS iv))) ∧
    ((ksOfS iv cf)[cf.LL + 1]!).Mem (kConc 4 (iv.L + 1) (G2Num.Link5c.J0S iv + G2Num.Link5c.hS iv)) ∧
    ((ksOfS iv cf)[0]!).Mem (kConc 4 0 (G2Num.Link5c.J0S iv + G2Num.Link5c.hS iv)) := by
  have hks := ksS_holds iv cf hH
  obtain ⟨_, _, _, _, _, he, hhe, hpos, hcf⟩ := hH
  have hLL : cf.LL = iv.L := by unfold Cfg.LL; exact hcf
  have hcl := J0Qs_cast iv he
  have hch := hQs_cast iv hhe
  obtain ⟨hJl, hJh⟩ := endpointsS_pos he hhe hpos
  have hJ0 : 0 < J := lt_of_lt_of_le hJl hJ.1
  have hJa : (SI.pt (J0Qs iv + hQs iv)).Mem (G2Num.Link5c.J0S iv + G2Num.Link5c.hS iv) := by
    have := SI.mem_pt (J0Qs iv + hQs iv)
    have e : ((J0Qs iv + hQs iv : ℤ) : ℝ) / 2 ^ Q = G2Num.Link5c.J0S iv + G2Num.Link5c.hS iv := by
      push_cast; rw [hcl, hch, QS_eq]; field_simp
    rwa [e] at this
  have hE := mem_expIS (SI.mem_smulN 2 hJa)
  push_cast at hE
  have hAE : cf.AE = iv.L + 20 := by unfold Cfg.AE; omega
  refine ⟨hJh, hJ0, hJ.2, hE, ?_, hks 0 (by omega)⟩
  rw [hLL]; exact hks (iv.L + 1) (by omega)

theorem tauInfS_holds : stmt_tauInfS := by
  intro iv cf hH _ J hJ
  obtain ⟨hJh, hJ0, hJJ, hE, hkL, hk0⟩ := truncS_common hH hJ
  have hm := le_hi_of_memS (SI.mem_mul hE (SI.mem_mul (SI.mem_mul hkL hk0) hk0))
  unfold tcOfS
  rw [tc_tauInfS]
  have hexp : Real.exp (2 * J) ≤ Real.exp (2 * (G2Num.Link5c.J0S iv + G2Num.Link5c.hS iv)) :=
    Real.exp_le_exp.mpr (by linarith)
  have mL := kConc_mono (N := 4) (by norm_num) (iv.L + 1) hJ0.le hJJ
  have m0 := kConc_mono (N := 4) (by norm_num) 0 hJ0.le hJJ
  have pL := kConc_nonneg' (N := 4) (by norm_num) (iv.L + 1) hJ0.le
  have p0 := kConc_nonneg' (N := 4) (by norm_num) 0 hJ0.le
  have hk2 : kConc 4 (iv.L + 1) J * kConc 4 0 J ^ 2 ≤
      kConc 4 (iv.L + 1) (G2Num.Link5c.J0S iv + G2Num.Link5c.hS iv) * kConc 4 0 (G2Num.Link5c.J0S iv + G2Num.Link5c.hS iv) *
        kConc 4 0 (G2Num.Link5c.J0S iv + G2Num.Link5c.hS iv) := by
    rw [sq, ← mul_assoc]
    exact mul_le_mul (mul_le_mul mL m0 p0 (le_trans pL mL)) m0 p0 (mul_nonneg (kConc_nonneg' (N := 4) (by norm_num) (iv.L + 1) hJh.le) (kConc_nonneg' (N := 4) (by norm_num) 0 hJh.le))
  calc Real.exp (2 * J) * (kConc 4 (iv.L + 1) J * kConc 4 0 J ^ 2)
      ≤ Real.exp (2 * (G2Num.Link5c.J0S iv + G2Num.Link5c.hS iv)) *
          (kConc 4 (iv.L + 1) (G2Num.Link5c.J0S iv + G2Num.Link5c.hS iv) *
            kConc 4 0 (G2Num.Link5c.J0S iv + G2Num.Link5c.hS iv) * kConc 4 0 (G2Num.Link5c.J0S iv + G2Num.Link5c.hS iv)) :=
        mul_le_mul hexp hk2 (mul_nonneg pL (pow_nonneg p0 2)) (Real.exp_pos _).le
    _ ≤ _ := hm

theorem cQS_holds : stmt_cQS := by
  intro iv cf hH _ J hJ
  obtain ⟨hJh, hJ0, hJJ, hE, hkL, hk0⟩ := truncS_common hH hJ
  have p0h := kConc_nonneg' (N := 4) (by norm_num) 0 hJh.le
  have pLh := kConc_nonneg' (N := 4) (by norm_num) (iv.L + 1) hJh.le
  have hprod := SI.mem_mul (SI.mem_mul (SI.mem_mul hk0 hk0) hk0) (SI.mem_mul (SI.mem_mul hkL hk0) hk0)
  have hsq := SI.mem_sqrt hprod (mul_nonneg (mul_nonneg (mul_nonneg p0h p0h) p0h) (mul_nonneg (mul_nonneg pLh p0h) p0h))
  have hm := le_hi_of_memS (SI.mem_mul hE hsq)
  unfold tcOfS
  rw [tc_cQS]
  have hexp : Real.exp (2 * J) ≤ Real.exp (2 * (G2Num.Link5c.J0S iv + G2Num.Link5c.hS iv)) :=
    Real.exp_le_exp.mpr (by linarith)
  have mL := kConc_mono (N := 4) (by norm_num) (iv.L + 1) hJ0.le hJJ
  have m0 := kConc_mono (N := 4) (by norm_num) 0 hJ0.le hJJ
  have pL := kConc_nonneg' (N := 4) (by norm_num) (iv.L + 1) hJ0.le
  have p0 := kConc_nonneg' (N := 4) (by norm_num) 0 hJ0.le
  set k0 := kConc 4 0 (G2Num.Link5c.J0S iv + G2Num.Link5c.hS iv) with hk0d
  set kL := kConc 4 (iv.L + 1) (G2Num.Link5c.J0S iv + G2Num.Link5c.hS iv) with hkLd
  have hin : kConc 4 0 J ^ 3 * (kConc 4 (iv.L + 1) J * kConc 4 0 J ^ 2) ≤ k0 * k0 * k0 * (kL * k0 * k0) := by
    have h3 : kConc 4 0 J ^ 3 ≤ k0 * k0 * k0 := by
      calc kConc 4 0 J ^ 3 ≤ k0 ^ 3 := pow_le_pow_left₀ p0 m0 3
        _ = k0 * k0 * k0 := by ring
    have h2 : kConc 4 (iv.L + 1) J * kConc 4 0 J ^ 2 ≤ kL * k0 * k0 := by
      rw [sq, ← mul_assoc]
      exact mul_le_mul (mul_le_mul mL m0 p0 (le_trans pL mL)) m0 p0 (mul_nonneg pLh p0h)
    exact mul_le_mul h3 h2 (mul_nonneg pL (pow_nonneg p0 2)) (mul_nonneg (mul_nonneg p0h p0h) p0h)
  calc Real.exp (2 * J) * Real.sqrt (kConc 4 0 J ^ 3 * (kConc 4 (iv.L + 1) J * kConc 4 0 J ^ 2))
      ≤ Real.exp (2 * (G2Num.Link5c.J0S iv + G2Num.Link5c.hS iv)) * Real.sqrt (k0 * k0 * k0 * (kL * k0 * k0)) :=
        mul_le_mul hexp (Real.sqrt_le_sqrt hin) (Real.sqrt_nonneg _) (Real.exp_pos _).le
    _ ≤ _ := hm

/-! ### r_Q, op mode -/

/-- the running maximum rQ of truncConstsOp (the core's loop, verbatim) -/
def rQOfS (cf : Cfg) (BI : BTab) : ℤ := Id.run do
  let mut rQ := BI.r[cf.LL + 1]!.hi
  for l in [cf.LL + 2:cf.AE + 1] do
    rQ := max rQ (BI.r[l]! * SI.sqrt (BI.k[l]! / SI.pt BI.k[cf.LL + 1]!.lo)).hi
  return rQ

theorem rQOfS_eq (cf : Cfg) (BI : BTab) : rQOfS cf BI = (List.range' (cf.LL + 2) (cf.AE + 1 - (cf.LL + 2))).foldl
    (fun m l => max m (BI.r[l]! * SI.sqrt (BI.k[l]! / SI.pt BI.k[cf.LL + 1]!.lo)).hi) BI.r[cf.LL + 1]!.hi := by
  simp only [rQOfS, Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size,
    add_tsub_cancel_right, Nat.div_one, List.forIn_pure_yield_eq_foldl]
  rfl

theorem tc_rQS (cf : Cfg) (ks : Array SI) (BI : BTab) (Ja Jl : SI) : (truncConstsOp cf ks BI Ja Jl).rQ = rQOfS cf BI := rfl

/-- the tail ratio of truncConstsOp -/
def qr5OfS (cf : Cfg) (Ja : SI) : SI :=
  (SI.ofInt (cf.AE + 1) + Ja) / SI.ofInt cf.AE * ((SI.ofInt (cf.AE + 1) + Ja) / SI.ofInt cf.AE) * Ja / SI.ofInt (2 * cf.AE + 3)

set_option maxRecDepth 16384 in
theorem tc_okS_tail (cf : Cfg) (ks : Array SI) (BI : BTab) (Ja Jl : SI) (h : (truncConstsOp cf ks BI Ja Jl).ok = true) :
    decide ((qr5OfS cf Ja).hi < SQ) = true ∧ decide ((SI.pt BI.k[cf.LL + 1]!.lo).lo > 0) = true := by
  have h1 := (Bool.and_eq_true _ _).mp h
  have h2 := (Bool.and_eq_true _ _).mp h1.1
  exact ⟨h2.2, h1.2⟩

theorem rQS_holds : stmt_rQS := by
  intro iv cf hH hok J hJ l hl
  have hH' := hH
  obtain ⟨_, _, _, _, _, he, hhe, hpos, hcf⟩ := hH'
  have hLL : cf.LL = iv.L := by unfold Cfg.LL; exact hcf
  have hAE : cf.AE = iv.L + 20 := by unfold Cfg.AE; omega
  have hcl := J0Qs_cast iv he
  have hch := hQs_cast iv hhe
  have h2Q : (0 : ℝ) < 2 ^ Q := by positivity
  obtain ⟨hJl, _⟩ := endpointsS_pos he hhe hpos
  have hJ0 : 0 < J := lt_of_lt_of_le hJl hJ.1
  have hJJ : J ≤ G2Num.Link5c.J0S iv + G2Num.Link5c.hS iv := hJ.2
  unfold tcOfS at hok ⊢
  obtain ⟨hq5, hkl⟩ := tc_okS_tail _ _ _ _ _ hok
  rw [tc_rQS, rQOfS_eq]
  have hr : ∀ m ≤ cf.AE, ((BIofS iv cf).r[m]!).Mem (rate 4 m J) := fun m hm => (bessel_rS_holds iv cf hH m hm J hJ).1
  have hk : ∀ m ≤ cf.AE, ((BIofS iv cf).k[m]!).Mem (kConc 4 m J) := fun m hm => bessel_kS_holds iv cf hH m hm J hJ
  have hkL := hk (cf.LL + 1) (by omega)
  have hc0 : 0 < ((BIofS iv cf).k[cf.LL + 1]!.lo) := of_decide_eq_true hkl
  have hcpos : (0 : ℝ) < ((BIofS iv cf).k[cf.LL + 1]!.lo : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hc0) h2Q
  have hck : ((BIofS iv cf).k[cf.LL + 1]!.lo : ℝ) / 2 ^ Q ≤ kConc 4 (cf.LL + 1) J := by
    rw [div_le_iff₀ h2Q]; exact hkL.1
  have hpt := SI.mem_pt ((BIofS iv cf).k[cf.LL + 1]!.lo)
  have hfin : ∀ m, m ≤ cf.AE → rate 4 m J * Real.sqrt (kConc 4 m J / kConc 4 (cf.LL + 1) J) ≤
      (((BIofS iv cf).r[m]! * SI.sqrt ((BIofS iv cf).k[m]! / SI.pt (BIofS iv cf).k[cf.LL + 1]!.lo)).hi : ℝ) / 2 ^ Q := by
    intro m hm
    have hkm0 := kConc_nonneg' (N := 4) (by norm_num) m hJ0.le
    have hdiv := SI.mem_div (hk m hm) hpt (Or.inl (by show 0 < (BIofS iv cf).k[cf.LL + 1]!.lo; exact hc0))
    have hsq := SI.mem_sqrt hdiv (div_nonneg hkm0 hcpos.le)
    have hle := le_hi_of_memS (SI.mem_mul (hr m hm) hsq)
    have hrate := (G2Num.L5.rate_pos' m hJ0).le
    calc rate 4 m J * Real.sqrt (kConc 4 m J / kConc 4 (cf.LL + 1) J)
        ≤ rate 4 m J * Real.sqrt (kConc 4 m J / (((BIofS iv cf).k[cf.LL + 1]!.lo : ℝ) / 2 ^ Q)) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hkm0 hcpos hck)) hrate
      _ ≤ _ := hle
  obtain ⟨hinit, hmax⟩ := G2Num.L5.foldl_max_ge
    (fun m => ((BIofS iv cf).r[m]! * SI.sqrt ((BIofS iv cf).k[m]! / SI.pt (BIofS iv cf).k[cf.LL + 1]!.lo)).hi)
    (List.range' (cf.LL + 2) (cf.AE + 1 - (cf.LL + 2))) (BIofS iv cf).r[cf.LL + 1]!.hi
  have hle_rQ : ∀ m, cf.LL + 2 ≤ m → m ≤ cf.AE →
      (((BIofS iv cf).r[m]! * SI.sqrt ((BIofS iv cf).k[m]! / SI.pt (BIofS iv cf).k[cf.LL + 1]!.lo)).hi : ℝ) / 2 ^ Q ≤
      (((List.range' (cf.LL + 2) (cf.AE + 1 - (cf.LL + 2))).foldl
        (fun m l => max m ((BIofS iv cf).r[l]! * SI.sqrt ((BIofS iv cf).k[l]! / SI.pt (BIofS iv cf).k[cf.LL + 1]!.lo)).hi)
        (BIofS iv cf).r[cf.LL + 1]!.hi : ℤ) : ℝ) / 2 ^ Q := by
    intro m hm1 hm2
    apply div_le_div_of_nonneg_right _ h2Q.le
    exact_mod_cast hmax m (by rw [List.mem_range'_1]; omega)
  have hJa : (SI.pt (J0Qs iv + hQs iv)).Mem (G2Num.Link5c.J0S iv + G2Num.Link5c.hS iv) := by
    have := SI.mem_pt (J0Qs iv + hQs iv)
    have e : ((J0Qs iv + hQs iv : ℤ) : ℝ) / 2 ^ Q = G2Num.Link5c.J0S iv + G2Num.Link5c.hS iv := by
      push_cast; rw [hcl, hch, QS_eq]; field_simp
    rwa [e] at this
  have hA0pos : (0 : ℝ) < (cf.AE : ℝ) := by rw [hAE]; positivity
  have hA1 : (SI.ofInt ((cf.AE : ℤ) + 1)).Mem ((cf.AE : ℝ) + 1) := by
    have := SI.mem_ofInt ((cf.AE : ℤ) + 1); push_cast at this; exact this
  have hA0 : (SI.ofInt (cf.AE : ℤ)).Mem (cf.AE : ℝ) := by
    have := SI.mem_ofInt (cf.AE : ℤ); push_cast at this; exact this
  have hB : (SI.ofInt (2 * (cf.AE : ℤ) + 3)).Mem (2 * (cf.AE : ℝ) + 3) := by
    have := SI.mem_ofInt (2 * (cf.AE : ℤ) + 3); push_cast at this; exact this
  have hlo0 : 0 < (SI.ofInt (cf.AE : ℤ)).lo := by
    show 0 < (cf.AE : ℤ) * SQ; exact mul_pos (by rw [hAE]; positivity) SQ_pos
  have hloB : 0 < (SI.ofInt (2 * (cf.AE : ℤ) + 3)).lo := by
    have h23 : (0 : ℤ) < 2 * (cf.AE : ℤ) + 3 := by omega
    show 0 < (2 * (cf.AE : ℤ) + 3) * SQ; exact mul_pos h23 SQ_pos
  have hv := SI.mem_div (SI.mem_add hA1 hJa) hA0 (Or.inl hlo0)
  have hq5m := SI.mem_div (SI.mem_mul (SI.mem_mul hv hv) hJa) hB (Or.inl hloB)
  have hq5lt : ((cf.AE : ℝ) + 1 + (G2Num.Link5c.J0S iv + G2Num.Link5c.hS iv)) / (cf.AE : ℝ) *
      (((cf.AE : ℝ) + 1 + (G2Num.Link5c.J0S iv + G2Num.Link5c.hS iv)) / (cf.AE : ℝ)) *
      (G2Num.Link5c.J0S iv + G2Num.Link5c.hS iv) / (2 * (cf.AE : ℝ) + 3) < 1 := by
    have h1 := hq5m.2
    have h2 : (qr5OfS cf (SI.pt (J0Qs iv + hQs iv))).hi < SQ := of_decide_eq_true hq5
    have h3 : ((qr5OfS cf (SI.pt (J0Qs iv + hQs iv))).hi : ℝ) < 2 ^ Q := by
      rw [← SQ_cast]; exact_mod_cast h2
    have h4 := lt_of_le_of_lt h1 h3
    exact (mul_lt_iff_lt_one_left h2Q).mp h4
  have hqm : ∀ m, cf.AE ≤ m → ((J + m + 1) / m) ^ 2 * (J / (2 * (m : ℝ) + 3)) ≤ 1 := by
    intro m hm
    have hmR : (cf.AE : ℝ) ≤ m := by exact_mod_cast hm
    exact le_trans (G2Num.L5.tail_ratio_le hJ0 hJJ hA0pos hmR) hq5lt.le
  rw [hLL] at hfin hle_rQ ⊢
  rcases (show l = iv.L + 1 ∨ (iv.L + 2 ≤ l ∧ l ≤ cf.AE) ∨ cf.AE < l by omega) with h1 | h2 | h3
  · subst h1
    rw [div_self (kConc_pos (N := 4) (by norm_num) (iv.L + 1) hJ0).ne', Real.sqrt_one, mul_one]
    have := le_hi_of_memS (hr (iv.L + 1) (by omega))
    rw [hLL] at hinit
    calc rate 4 (iv.L + 1) J ≤ ((BIofS iv cf).r[iv.L + 1]!.hi : ℝ) / 2 ^ Q := this
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hinit) h2Q.le
  · exact le_trans (hfin l h2.2) (hle_rQ l h2.1 h2.2)
  · have htail := G2Num.L5.g_tail (L := iv.L) (A := cf.AE) hJ0 (by omega) hqm (l - cf.AE)
    rw [show cf.AE + (l - cf.AE) = l by omega] at htail
    exact le_trans htail (le_trans (hfin cf.AE le_rfl) (hle_rQ cf.AE (by omega) le_rfl))

end G2Num.L5S
