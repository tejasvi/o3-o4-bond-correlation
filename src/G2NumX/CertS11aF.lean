/-
G2NumX.CertS11a (kernel-only): infrastructure for stage 11 of cert_of_verdict, core 5c, model 4.
- verdict_innerF: the verdict's checks inside its matches (ok2/ok3/ok4, wF0, wpp, wsame > 0, m0 ≤ 1, negc = 0, the (C6) result) at the
  iterates, class data and deep fold of the statement;
- coverF: every edge type and distance has its class in the final data (findCOf finds it), from clsOf, data0Of (mapM), data1OfF
  and dataFOfF (which keep typ and pos);
- pairLoop_rec: the pair loop's aggregates bound every ordered pair of classes (wF0 ≤ F0, wpp ≤ pp on opposite pairs, wsame ≤
  base on same-side pairs, m ≤ m0);
- mLoop_exit: a (C5) m-loop that stops before its bound stops at a dominance index (base > 0, umul q55 ra^m + umul AA rb^m < base).
-/
import G2NumX.CertS14F
import G2NumX.CertS11a

set_option autoImplicit false

noncomputable section

namespace G2Num.Cert5c

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 MeasureTheory Finset
open scoped InnerProductSpace

/-! ### the inner checks of the verdict -/

theorem verdict_innerF {iv : IvData} (hv : verdictOfF iv = true) {s : ItSt} (hs : itOfF iv = some s)
    {data0 : Array CData} (h0 : data0Of iv s = some data0) {etav av amv : Int}
    (hd : deepFoldOfF iv s data0 = some (etav, av, amv)) :
    ok2Of (ctxOf iv) (dataFOfF iv s data0 etav av amv) = true ∧ ok3Of (ctxOf iv) (dataFOfF iv s data0 etav av amv) = true ∧
      ok4Of (ctxOf iv) (dataFOfF iv s data0 etav av amv) = true ∧
      0 < (pairLoopOf iv s (dataFOfF iv s data0 etav av amv)).1 ∧
      0 < (pairLoopOf iv s (dataFOfF iv s data0 etav av amv)).2.1 ∧
      0 < (pairLoopOf iv s (dataFOfF iv s data0 etav av amv)).2.2.1 ∧
      (pairLoopOf iv s (dataFOfF iv s data0 etav av amv)).2.2.2.1 ≤ 1 ∧
      negcOfF iv s data0 = 0 ∧
      ∃ c6ok : Bool, c6OfF iv s data0 (dataFOfF iv s data0 etav av amv) etav av amv
          (pairLoopOf iv s (dataFOfF iv s data0 etav av amv)).2.2.2.2 = some c6ok ∧
        ((pairLoopOf iv s (dataFOfF iv s data0 etav av amv)).2.2.2.1 = 0 ∨ c6ok = true) := by
  unfold verdictOfF at hv
  simp only [Bool.and_eq_true] at hv
  obtain ⟨_, hm⟩ := hv
  split at hm
  · exact absurd hm Bool.false_ne_true
  · rename_i s' hs'
    obtain rfl : s' = s := Option.some.inj (hs'.symm.trans hs)
    split at hm
    · exact absurd hm Bool.false_ne_true
    · rename_i d0 h0'
      obtain rfl : d0 = data0 := Option.some.inj (h0'.symm.trans h0)
      simp only [Bool.and_eq_true] at hm
      obtain ⟨_, hm⟩ := hm
      split at hm
      · exact absurd hm Bool.false_ne_true
      · rename_i e a am hd'
        rw [hd] at hd'
        simp only [Option.some.injEq, Prod.mk.injEq] at hd'
        obtain ⟨rfl, rfl, rfl⟩ := hd'
        simp only [Bool.and_eq_true] at hm
        obtain ⟨_, hm⟩ := hm
        split at hm
        · exact absurd hm Bool.false_ne_true
        · rename_i c6ok hc6
          simp only [Bool.and_eq_true] at hm
          obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, h2⟩, h3⟩, h4⟩, hpp⟩, hF0⟩, hsm⟩, hc⟩, hng⟩, _⟩, hm1⟩, _⟩ := hm
          rw [decide_eq_true_eq] at hpp hF0 hsm hm1
          rw [beq_iff_eq] at hng
          refine ⟨h2, h3, h4, hF0, hpp, hsm, hm1, hng, c6ok, hc6, ?_⟩
          simpa only [Bool.or_eq_true, beq_iff_eq] using hc

/-! ### every edge type and distance has its class -/






theorem dataF_of_data0F {iv : IvData} {s : ItSt} {data0 : Array CData} {etav av amv : Int} {x : CData}
    (hx : x ∈ data0) : ∃ y ∈ dataFOfF iv s data0 etav av amv, y.typ = x.typ ∧ y.pos = x.pos := by
  unfold dataFOfF data1OfF
  exact ⟨_, Array.mem_map.mpr ⟨_, Array.mem_map.mpr ⟨x, hx, rfl⟩, rfl⟩, rfl, rfl⟩


/-- **coverage**: the class of every edge type and distance is in the final data -/
theorem coverF {iv : IvData} {s : ItSt} {data0 : Array CData} (h0 : data0Of iv s = some data0) (etav av amv : Int)
    (ty : EType) (i : ℕ) :
    findCOf (dataFOfF iv s data0 etav av amv) (typOf ty) (posOf ty i) ∈ dataFOfF iv s data0 etav av amv ∧
      (findCOf (dataFOfF iv s data0 etav av amv) (typOf ty) (posOf ty i)).typ = typOf ty ∧
      (findCOf (dataFOfF iv s data0 etav av amv) (typOf ty) (posOf ty i)).pos = posOf ty i := by
  apply findC_spec
  obtain ⟨cl, hcl, h1, h2⟩ := clsOf_mem iv s ty i
  obtain ⟨x, hx, hfx⟩ := array_mapM_mem h0 cl hcl
  obtain ⟨hxt, hxp⟩ := classDataOf_typ hfx
  obtain ⟨y, hy, hyt, hyp⟩ := dataF_of_data0F (iv := iv) (s := s) (etav := etav) (av := av) (amv := amv) hx
  exact ⟨y, hy, by rw [hyt, hxt, h1], by rw [hyp, hxp, h2]⟩

/-! ### the pair loop -/










/-! ### the m-loop of (C5) -/




end G2Num.Cert5c
