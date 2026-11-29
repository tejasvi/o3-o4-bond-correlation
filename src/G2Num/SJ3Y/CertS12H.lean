/- patched from CertS12H.lean 7e6f8c62 with (7 replacements) -/
/- generated from G2Num.SJ4.CertS12H 4348dacb (N = 4 -> N = 3 renames in code; comments are the N = 4 text; tier T1) -/
/- generated (mode x2h) from CertS12.lean 9a67b4e3 -/
/- patched from CertS12.lean 03649c3d with (1 replacements) -/
/- generated (mode s8b2sj4b) from CertS12.lean 911b4d46 -/
/-
G2NumX.CertS12 (kernel-only): stage 12 of cert_of_verdict for core 5c, model 4, (C6) at the core's thresholds:
  S12_c62_of : stmt_stRep_isEnum → stmt_S12_c62.
A pair d below its threshold has d.m < mthC d ≤ m0 ≤ 1, so d.m = 0 and its classes X, Y have pairOf.m = 1 > 0; the pair loop then
puts (iX, iY, mXY) into need, the verdict's c6Of need = some true forces mXY ≤ 4 (so mXY = 1, base > 0) and every entry's
negativity count to stay 0 (the count only grows, foldlM_zero), and at the one step mm = 0 of a valid pair the core evaluates
mn = lower(A·Dd - B·Cc) > 0. With the class vectors of ClassVecFacts, each of A, B, Cc, Dd encloses the matching inner product of
μ_X L1/LE and μ_Y L1/LE up to its addball radius (inner_dev), so mn/2^Q ≤ μ_X² μ_Y² pDet and pDet > 0; det := pDet.
-/
import G2Num.SJ3Y.CertS11bH

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.P14

open G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 MeasureTheory Finset
open scoped InnerProductSpace

/-! ### enclosures with a frozen deviation -/

theorem encl_addball_shift {h : ℤ} {f : TM} {φ : ℝ → ℝ} {r : ℤ} (hf : f.Encl h φ) {c : ℝ}
    (hc : |c| * 2 ^ Q ≤ r) : (TM.addball f r).Encl h (fun t => φ t + c) := by
  obtain ⟨α0, α1, α2, h0, h1, h2, hr⟩ := hf
  refine ⟨α0 + c, α1, α2, ?_, h1, h2, fun t ht => ?_⟩
  · obtain ⟨l, u⟩ := h0
    have hc' := abs_le.mp (show |c * 2 ^ Q| ≤ (r : ℝ) by rw [abs_mul, abs_of_pos twoQ_pos]; exact hc)
    show ((f.a0.lo - r : ℤ) : ℝ) ≤ (α0 + c) * 2 ^ Q ∧ (α0 + c) * 2 ^ Q ≤ ((f.a0.hi + r : ℤ) : ℝ)
    push_cast
    constructor <;> linarith [hc'.1, hc'.2]
  · obtain ⟨ρ, hρ, e⟩ := hr t ht
    exact ⟨ρ, hρ, by show φ t + c = α0 + c + α1 * t + α2 * t ^ 2 + ρ * t ^ 3; rw [e]; ring⟩

theorem inner_dev {U u V v : Lp ℝ 2 (mu3 3)} {du nu dv nv : ℝ}
    (hU : ‖U - u‖ ≤ du) (hu : ‖u‖ ≤ nu) (hV : ‖V - v‖ ≤ dv) (hv : ‖v‖ ≤ nv) :
    |⟪U, V⟫_ℝ - ⟪u, v⟫_ℝ| ≤ du * nv + nu * dv + du * dv := by
  have e : ⟪U, V⟫_ℝ - ⟪u, v⟫_ℝ = ⟪U - u, V⟫_ℝ + ⟪u, V - v⟫_ℝ := by
    rw [inner_sub_left, inner_sub_right]; ring
  have hVn : ‖V‖ ≤ nv + dv := by
    calc ‖V‖ = ‖(V - v) + v‖ := by rw [sub_add_cancel]
      _ ≤ ‖V - v‖ + ‖v‖ := norm_add_le _ _
      _ ≤ nv + dv := by linarith
  have hdu : 0 ≤ du := (norm_nonneg _).trans hU
  have hnu : 0 ≤ nu := (norm_nonneg _).trans hu
  rw [e]
  calc |⟪U - u, V⟫_ℝ + ⟪u, V - v⟫_ℝ| ≤ |⟪U - u, V⟫_ℝ| + |⟪u, V - v⟫_ℝ| := abs_add_le _ _
    _ ≤ ‖U - u‖ * ‖V‖ + ‖u‖ * ‖V - v‖ := add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ du * (nv + dv) + nu * dv :=
        add_le_add (mul_le_mul hU hVn (norm_nonneg _) hdu) (mul_le_mul hu hV (norm_nonneg _) hnu)
    _ = du * nv + nu * dv + du * dv := by ring

theorem norm_emb_le {iv : IvData} (hR3 : hRecoupling3 sixjR three0R iv.L) (hE : IsEnum iv.L (stE iv)) {v : VT} {φ : ℝ → ℕ → ℝ}
    (hv : VT.Encl ((s0Of iv).hq) v (nSt iv) φ) {t : ℝ} (hI : InI iv t) :
    ‖embS3 (stE iv) (vecAt (nSt iv) φ t)‖ ≤ (vnorm (ctxOf iv) v : ℝ) / 2 ^ Q := by
  rw [norm_embS3 sixjR three0R hR3 hE, EuclideanSpace.norm_eq, le_div_iff₀ twoQ_pos]
  have e : ∑ i : Fin (nSt iv), ‖(vecAt (nSt iv) φ t) i‖ ^ 2 = ∑ i ∈ range (nSt iv), φ t i ^ 2 := by
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Real.norm_eq_abs, sq_abs]; rfl
  rw [e]
  exact vnorm_ge hv hI

theorem inner_emb_eq {iv : IvData} (hR3 : hRecoupling3 sixjR three0R iv.L) (hE : IsEnum iv.L (stE iv)) (φ ψ : ℝ → ℕ → ℝ)
    (t : ℝ) :
    ⟪embS3 (stE iv) (vecAt (nSt iv) φ t), embS3 (stE iv) (vecAt (nSt iv) ψ t)⟫_ℝ =
      ∑ i ∈ range (nSt iv), φ t i * ψ t i := by
  rw [inner_embS_embS hR3 hE, inner_eucl, Finset.sum_range]; rfl

/-! ### the (C6) evaluation -/

/-- the (C6) minor the core computes at one step (c6StepOf) -/
def mnC (iv : IvData) (data : Array CData) (iX iY : ℕ) (dX1 dXE : Int) (r1 rE : VT) (n1 nE d1c dEc : Int) : Int :=
  let c := ctxOf iv
  let lX1 := data[iX]!.L1
  let lXE := data[iX]!.LE
  let nl1X := vnorm c lX1
  let nlEX := vnorm c lXE
  let A := TM.addball (vdot c lXE rE) (umul dXE nE + umul nlEX dEc + umul dXE dEc)
  let B := TM.addball (vdot c lXE r1) (umul dXE n1 + umul nlEX d1c + umul dXE d1c)
  let Cc := TM.addball (vdot c lX1 rE) (umul dX1 nE + umul nl1X dEc + umul dX1 dEc)
  let Dd := TM.addball (vdot c lX1 r1) (umul dX1 n1 + umul nl1X d1c + umul dX1 d1c)
  TM.lower c (TM.mul c A Dd - TM.mul c B Cc)

theorem c6Step_mono {iv : IvData} {data : Array CData} {iX iY : ℕ} {dX1 dXE : Int} {stt stt' : C6St} {mm : ℕ}
    (h : c6StepOf iv data iX iY dX1 dXE stt mm = some stt') : stt.2.2.2.2.2.2 ≤ stt'.2.2.2.2.2.2 := by
  obtain ⟨r1, rE, n1, nE, d1c, dEc, neg⟩ := stt
  unfold c6StepOf c6StepS at h
  simp only at h
  split at h
  · exact absurd h (by simp)
  · split at h
    · simp only [Option.some.injEq] at h
      subst h
      dsimp only
      split <;> omega
    · simp only [Option.some.injEq] at h
      subst h
      exact le_refl _

theorem foldlM_c6_mono {iv : IvData} {data : Array CData} {iX iY : ℕ} {dX1 dXE : Int} :
    ∀ (l : List ℕ) (st stt : C6St), l.foldlM (c6StepOf iv data iX iY dX1 dXE) st = some stt →
      st.2.2.2.2.2.2 ≤ stt.2.2.2.2.2.2
  | [], st, stt, h => by
    simp only [List.foldlM_nil] at h
    cases h
    exact le_refl _
  | mm :: l, st, stt, h => by
    rw [List.foldlM_cons] at h
    cases hs : c6StepOf iv data iX iY dX1 dXE st mm with
    | none => rw [hs] at h; exact absurd h (by simp)
    | some st1 =>
      rw [hs] at h
      exact (c6Step_mono hs).trans (foldlM_c6_mono l st1 stt h)

theorem foldlM_zero {E : Type} (f : ℕ → E → Option ℕ) :
    ∀ (l : List E), (∀ e ∈ l, ∀ n n', f n e = some n' → n ≤ n') → ∀ n : ℕ, l.foldlM f n = some 0 →
      n = 0 ∧ ∀ e ∈ l, f 0 e = some 0
  | [], _, n, h => by
    simp only [List.foldlM_nil] at h
    cases h
    exact ⟨rfl, fun e he => absurd he List.not_mem_nil⟩
  | e :: l, hm, n, h => by
    rw [List.foldlM_cons] at h
    cases hf : f n e with
    | none => rw [hf] at h; exact absurd h (by simp)
    | some n' =>
      rw [hf] at h
      obtain ⟨hn', hl⟩ := foldlM_zero f l (fun e' he' => hm e' (List.mem_cons_of_mem _ he')) n' h
      have hle := hm e List.mem_cons_self n n' hf
      have hn : n = 0 := by omega
      subst hn
      subst hn'
      exact ⟨rfl, fun e' he' => (List.mem_cons.mp he').elim (fun h' => h' ▸ hf) (hl e')⟩

theorem c6Step0_pos {iv : IvData} {data : Array CData} {iX iY : ℕ} {dX1 dXE : Int} {r1 rE : VT}
    {n1 nE d1c dEc : Int} {stt : C6St} (h : c6StepOf iv data iX iY dX1 dXE (r1, rE, n1, nE, d1c, dEc, 0) 0 = some stt)
    (h0 : stt.2.2.2.2.2.2 = 0) (hty : ¬ (data[iX]!.typ = data[iY]!.typ ∧ data[iX]!.typ ≤ 2)) :
    0 < mnC iv data iX iY dX1 dXE r1 rE n1 nE d1c dEc := by
  unfold c6StepOf c6StepS at h
  simp only [gt_iff_lt, Nat.lt_irrefl, decide_false, Bool.false_eq_true, if_false] at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq] at h
    subst h
    simp only at h0
    split at h0
    · omega
    · rename_i hmn
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt, not_le] at hmn
      exact hmn
  · rename_i hc
    exfalso
    apply hty
    simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, true_and]
      at hc
    exact hc

theorem mnC_le {iv : IvData} (hR3 : hRecoupling3 sixjR three0R iv.L) (hE : IsEnum iv.L (stE iv)) {t : ℝ} (hI : InI iv t) {data : Array CData} {iX iY : ℕ}
    {X Y : CData} (hXd : data[iX]! = X) (hYd : data[iY]! = Y) {dX1 dXE d1Y dEY : ℤ}
    {φ1X φEX φ1Y φEY : ℝ → ℕ → ℝ} {U1 UE V1 VE : Lp ℝ 2 (mu3 3)}
    (hX1 : VT.Encl ((s0Of iv).hq) X.L1 (nSt iv) φ1X) (hXE : VT.Encl ((s0Of iv).hq) X.LE (nSt iv) φEX)
    (hY1 : VT.Encl ((s0Of iv).hq) Y.L1 (nSt iv) φ1Y) (hYE : VT.Encl ((s0Of iv).hq) Y.LE (nSt iv) φEY)
    (dU1 : ‖U1 - embS3 (stE iv) (vecAt (nSt iv) φ1X t)‖ ≤ (dX1 : ℝ) / 2 ^ Q)
    (dUE : ‖UE - embS3 (stE iv) (vecAt (nSt iv) φEX t)‖ ≤ (dXE : ℝ) / 2 ^ Q)
    (dV1 : ‖V1 - embS3 (stE iv) (vecAt (nSt iv) φ1Y t)‖ ≤ (d1Y : ℝ) / 2 ^ Q)
    (dVE : ‖VE - embS3 (stE iv) (vecAt (nSt iv) φEY t)‖ ≤ (dEY : ℝ) / 2 ^ Q) :
    (mnC iv data iX iY dX1 dXE Y.L1 Y.LE (vnorm (ctxOf iv) Y.L1) (vnorm (ctxOf iv) Y.LE) d1Y dEY : ℝ) / 2 ^ Q ≤
      ⟪UE, VE⟫_ℝ * ⟪U1, V1⟫_ℝ - ⟪UE, V1⟫_ℝ * ⟪U1, VE⟫_ℝ := by
  unfold mnC
  rw [hXd]
  -- the embedded class vectors and their norms
  have nx1 := norm_emb_le hR3 hE hX1 hI
  have nxE := norm_emb_le hR3 hE hXE hI
  have ny1 := norm_emb_le hR3 hE hY1 hI
  have nyE := norm_emb_le hR3 hE hYE hI
  -- the radii bound the deviations
  have rad : ∀ {Uu Vv uu vv : Lp ℝ 2 (mu3 3)} {du nu dv nv : ℤ}, ‖Uu - uu‖ ≤ (du : ℝ) / 2 ^ Q →
      ‖uu‖ ≤ (nu : ℝ) / 2 ^ Q → ‖Vv - vv‖ ≤ (dv : ℝ) / 2 ^ Q → ‖vv‖ ≤ (nv : ℝ) / 2 ^ Q →
      |⟪Uu, Vv⟫_ℝ - ⟪uu, vv⟫_ℝ| * 2 ^ Q ≤ ((umul du nv + umul nu dv + umul du dv : ℤ) : ℝ) := by
    intro Uu Vv uu vv du nu dv nv h1 h2 h3 h4
    have hd := inner_dev h1 h2 h3 h4
    have k1 := umul_ge du nv
    have k2 := umul_ge nu dv
    have k3 := umul_ge du dv
    rw [← le_div_iff₀ twoQ_pos]
    push_cast
    rw [add_div, add_div]
    linarith
  have eA := encl_addball_shift (encl_vdot hXE hYE) (c := ⟪UE, VE⟫_ℝ -
    ⟪embS3 (stE iv) (vecAt (nSt iv) φEX t), embS3 (stE iv) (vecAt (nSt iv) φEY t)⟫_ℝ) (rad dUE nxE dVE nyE)
  have eB := encl_addball_shift (encl_vdot hXE hY1) (c := ⟪UE, V1⟫_ℝ -
    ⟪embS3 (stE iv) (vecAt (nSt iv) φEX t), embS3 (stE iv) (vecAt (nSt iv) φ1Y t)⟫_ℝ) (rad dUE nxE dV1 ny1)
  have eC := encl_addball_shift (encl_vdot hX1 hYE) (c := ⟪U1, VE⟫_ℝ -
    ⟪embS3 (stE iv) (vecAt (nSt iv) φ1X t), embS3 (stE iv) (vecAt (nSt iv) φEY t)⟫_ℝ) (rad dU1 nx1 dVE nyE)
  have eD := encl_addball_shift (encl_vdot hX1 hY1) (c := ⟪U1, V1⟫_ℝ -
    ⟪embS3 (stE iv) (vecAt (nSt iv) φ1X t), embS3 (stE iv) (vecAt (nSt iv) φ1Y t)⟫_ℝ) (rad dU1 nx1 dV1 ny1)
  have h := lower_div_le (TM.encl_sub (TM.encl_mul eA eD) (TM.encl_mul eB eC)) hI
  refine h.trans (le_of_eq ?_)
  rw [← inner_emb_eq hR3 hE φEX φEY t, ← inner_emb_eq hR3 hE φEX φ1Y t, ← inner_emb_eq hR3 hE φ1X φEY t,
    ← inner_emb_eq hR3 hE φ1X φ1Y t]
  ring

/-! ### the need entries of the pair loop -/

theorem pairLoop_need (iv : IvData) (s : ItSt) (data : Array CData) {iX iY : ℕ} (hX : iX < data.size)
    (hY : iY < data.size) (hm : 0 < (pairOf iv s data data[iX]! data[iY]!).m) :
    (iX, iY, if (pairOf iv s data data[iX]! data[iY]!).base > 0 then (pairOf iv s data data[iX]! data[iY]!).m else 99) ∈
      (pairLoopOf iv s data).2.2.2.2 := by
  let R : PAcc → PAcc → Prop := fun a b => ∀ e ∈ a.2.2.2.2, e ∈ b.2.2.2.2
  have hstep : ∀ (jX : ℕ) (a : PAcc) (jY : ℕ),
      R a (let pr := pairOf iv s data data[jX]! data[jY]!
        let (wF0, wpp, wsame, m0, need) := a
        let wF0 := if pr.opp then min wF0 pr.F0 else wF0
        let wpp := if pr.opp then min wpp pr.pp else wpp
        let wsame := if pr.opp then wsame else min wsame pr.base
        (wF0, wpp, wsame, max m0 pr.m, if pr.m > 0 then need.push (jX, jY, if pr.base > 0 then pr.m else 99) else need)) ∧
      (0 < (pairOf iv s data data[jX]! data[jY]!).m →
        (jX, jY, if (pairOf iv s data data[jX]! data[jY]!).base > 0 then (pairOf iv s data data[jX]! data[jY]!).m else 99) ∈
          (let pr := pairOf iv s data data[jX]! data[jY]!
            let (wF0, wpp, wsame, m0, need) := a
            let wF0 := if pr.opp then min wF0 pr.F0 else wF0
            let wpp := if pr.opp then min wpp pr.pp else wpp
            let wsame := if pr.opp then wsame else min wsame pr.base
            (wF0, wpp, wsame, max m0 pr.m,
              if pr.m > 0 then need.push (jX, jY, if pr.base > 0 then pr.m else 99) else need)).2.2.2.2) := by
    intro jX a jY
    obtain ⟨w1, w2, w3, w4, w5⟩ := a
    by_cases hp : (pairOf iv s data data[jX]! data[jY]!).m > 0
    · simp only [hp, if_true]
      exact ⟨fun e he => Array.mem_push.mpr (Or.inl he), fun _ => Array.mem_push.mpr (Or.inr rfl)⟩
    · simp only [hp, if_false]
      exact ⟨fun e he => he, fun h => h.elim⟩
  unfold pairLoopOf
  refine foldl_mem _ R (fun jX a => ∀ jY < data.size, 0 < (pairOf iv s data data[jX]! data[jY]!).m →
      (jX, jY, if (pairOf iv s data data[jX]! data[jY]!).base > 0 then (pairOf iv s data data[jX]! data[jY]!).m else 99) ∈
        a.2.2.2.2)
    (fun a e he => he) (fun a b c h1 h2 e he => h2 e (h1 e he)) ?_ ?_ ?_ _ _ iX
    (List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩) iY hY hm
  · intro a jX
    exact foldl_mono _ R (fun a e he => he) (fun a b c h1 h2 e he => h2 e (h1 e he)) (fun a jY => (hstep jX a jY).1) _ _
  · intro a jX jY hjY hpm
    exact foldl_mem _ R (fun jY a => 0 < (pairOf iv s data data[jX]! data[jY]!).m →
        (jX, jY, if (pairOf iv s data data[jX]! data[jY]!).base > 0 then (pairOf iv s data data[jX]! data[jY]!).m else 99) ∈
          a.2.2.2.2)
      (fun a e he => he) (fun a b c h1 h2 e he => h2 e (h1 e he)) (fun a jY => (hstep jX a jY).1)
      (fun a jY => (hstep jX a jY).2) (fun _ _ _ h hR hp => hR _ (h hp)) _ _ jY
      (List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩) hpm
  · intro jX a a' hP hR jY hjY hpm
    exact hR _ (hP jY hjY hpm)

end G2Num.CertSJ3Y.P14
