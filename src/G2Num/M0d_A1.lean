/-
G2Num.M0d_A1 (kernel-only; M0 for core 5d, part A1: stages 2-3). The mirror definitions enter through function-level equations
X_fun : X = fun args => body (G2Num.M0d_Fun, proved by rfl; the body under the binders is not reduced). An applied equation X iv k = body would
make the kernel unfold X and then evaluate the projection heading the body (deep recursion, probe); rewriting with X_fun needs no
such check.
-/
import G2Num.M0d_A0
import G2Num.M0d_Fun

set_option autoImplicit false

namespace G2Num.M0d

open G2Num.PilotF5c G2Num.Cert5c G2Num.PilotF5d

theorem sepf5_eq : sepf5 = sepfC := rfl

/-! ### stage 2 -/

theorem r2_lam5 (e : R1) : (r2Of e).lam5 = (lam5Frob e.p.cf e.p.c e.p.PT e.p.BL e.p.V ((Array.range 4).map (fun k =>
    let ck := TM.mul e.p.c (frRhoF e k) (TM.inv e.p.c (frDenF e k))
    #[fdiv (TM.mid ck.a0) SQP, fdiv (TM.mid ck.a1) SQP, fdiv (TM.mid ck.a2) SQP]))).1 := rfl

theorem lam5_eq (iv : IvData) : (E2 iv).lam5 = lam5Of iv := by
  rw [r2_lam5]
  simp only [frRhoF_eq, frDenF_eq, r1_p, e0_c, e0_cf, e0_PT, e0_BL, e0_V, lam5Of_fun, CfOf_fun]

theorem denloF_g (e : R1) (k : Nat) : denloF (r2Of e) k = TM.lower e.p.c (frDenF e k) := by
  by_cases h : k < 4
  · simp only [denloF, if_pos h, r2Of, grm _ h]
  · simp only [denloF, if_neg h, r2_p]

theorem sqdF_g (e : R1) (k : Nat) : sqdF (r2Of e) k = SI.sqrt (SI.pt (denloF (r2Of e) k)) := by
  by_cases h : k < 4
  · simp only [sqdF, denloF, if_pos h, r2Of, grm _ h]
  · simp only [sqdF, if_neg h]

theorem rrF_g (e : R1) (k : Nat) : rrF (r2Of e) k = (SI.pt (frRkF e k) / sqdF (r2Of e) k).hi := by
  by_cases h : k < 4
  · simp only [rrF, sqdF, denloF, if_pos h, r2Of, grm _ h]
  · simp only [rrF, if_neg h, r2_p]

theorem r2_gapA (e : R1) : (r2Of e).gapA = (Array.range 4).map (fun k => gapBody e
    (fun k => if k < 4 then (r2Of e).rrA[k]! else (SI.pt (frRkF e k) / SI.sqrt (SI.pt (TM.lower e.p.c (frDenF e k)))).hi)
    (r2Of e).lam5 k) := rfl

theorem rrL_eq (e : R1) :
    (fun k => if k < 4 then (r2Of e).rrA[k]! else (SI.pt (frRkF e k) / SI.sqrt (SI.pt (TM.lower e.p.c (frDenF e k)))).hi) =
      rrF (r2Of e) := by
  funext k
  by_cases h : k < 4
  · simp only [rrF, if_pos h]
  · simp only [rrF, sqdF, denloF, if_neg h, r2_p]

theorem gapF_g (e : R1) (k : Nat) : gapF (r2Of e) k = gapBody e (rrF (r2Of e)) (r2Of e).lam5 k := by
  by_cases h : k < 4
  · simp only [gapF, if_pos h]
    rw [r2_gapA, grm _ h, rrL_eq]
  · simp only [gapF, if_neg h, r2_p]

theorem denloF_eq (iv : IvData) (k : Nat) : denloF (E2 iv) k = denloOf iv k := by
  rw [denloF_g, frDenF_eq, r1_p, e0_c, denloOf_fun]
theorem sqdF_eq (iv : IvData) (k : Nat) : sqdF (E2 iv) k = sqdOf iv k := by
  rw [sqdF_g, denloF_eq, sqdOf_fun]
theorem rrF_eq (iv : IvData) (k : Nat) : rrF (E2 iv) k = rrOf iv k := by
  rw [rrF_g, frRkF_eq, sqdF_eq, rrOf_fun]
theorem rrF_eqf (iv : IvData) : rrF (E2 iv) = rrOf iv := funext (rrF_eq iv)
theorem gapF_eq (iv : IvData) (k : Nat) : gapF (E2 iv) k = gapOf iv k := by
  rw [gapF_g, lam5_eq, rrF_eqf, gapOf_fun]
  unfold gapBody
  simp only [frRhoF_eq, frRkF_eq, sepf5_eq, r1_p, e0_c]

theorem gapsOk5_eq (iv : IvData) : gapsOk5 (E2 iv) = gapsOk iv := by
  unfold gapsOk5 disjoint5
  simp only [denloF_eq, gapF_eq, frRhoF_eq, rrF_eq, sepf5_eq, r2_p, r1_p, e0_c, gapsOk_fun, disjointOf_fun]

end G2Num.M0d
