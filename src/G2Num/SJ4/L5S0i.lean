/- patched from L5S0i.lean 71d0e2cc with (0 replacements) -/
/- generated (mode m2s4c) from L5S0i.lean 42386a4f -/
/-
G2Num.SJ4.L5S0i (kernel-only; L5S0f 5ef28f33 on L5S0h, otherwise unchanged; S0 vtmv assembly, part 2, core 5c, model 4): linearity of csrRow and leibnizR in the vector, the equality of
the Leibniz sums of the point and the interval family for n ≤ 2 (same tuples), the q-th output of vtmv in explicit form (vtmv_out),
and the pointwise IVec enclosure (mem_of_pointwise: one Lagrange point per entry).
-/
import G2Num.SJ4.L5S0h

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ4.M

open G2S4a G2Kernel G2Num.PilotS4c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.CertSJ4.L5 G2Num.CertS4c

/-! ### linearity -/

theorem csrRow_add (ip ix : Array ℕ) (a u v : ℕ → ℝ) (r : ℕ) :
    csrRow ip ix a (fun j => u j + v j) r = csrRow ip ix a u r + csrRow ip ix a v r := by
  unfold csrRow
  rw [← List.sum_map_add]
  congr 1
  apply List.map_congr_left
  intro e _
  ring

theorem csrRow_smul (ip ix : Array ℕ) (a u : ℕ → ℝ) (c : ℝ) (r : ℕ) :
    csrRow ip ix a (fun j => c * u j) r = c * csrRow ip ix a u r := by
  unfold csrRow
  rw [← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro e _
  ring

theorem csrRow_add_fun (ip ix : Array ℕ) (a u v : ℕ → ℝ) :
    csrRow ip ix a (fun j => u j + v j) = fun r => csrRow ip ix a u r + csrRow ip ix a v r :=
  funext (fun r => csrRow_add ip ix a u v r)

theorem csrRow_smul_fun (ip ix : Array ℕ) (a u : ℕ → ℝ) (c : ℝ) :
    csrRow ip ix a (fun j => c * u j) = fun r => c * csrRow ip ix a u r :=
  funext (fun r => csrRow_smul ip ix a u c r)

theorem leibnizR_add (F : OpFam) (f1 f2 n : ℕ) (dl dr : ℕ → ℕ → ℝ) (a1 a2 : ℕ → ℕ → ℕ → ℝ) (u v : ℕ → ℝ) (r : ℕ) :
    leibnizR F f1 f2 n dl dr a1 a2 (fun j => u j + v j) r =
      leibnizR F f1 f2 n dl dr a1 a2 u r + leibnizR F f1 f2 n dl dr a1 a2 v r := by
  unfold leibnizR
  simp only [mul_add, csrRow_add_fun, csrRow_add, Finset.sum_add_distrib]

theorem leibnizR_smul (F : OpFam) (f1 f2 n : ℕ) (dl dr : ℕ → ℕ → ℝ) (a1 a2 : ℕ → ℕ → ℕ → ℝ) (u : ℕ → ℝ) (c : ℝ) (r : ℕ) :
    leibnizR F f1 f2 n dl dr a1 a2 (fun j => c * u j) r = c * leibnizR F f1 f2 n dl dr a1 a2 u r := by
  unfold leibnizR
  have e : ∀ m : ℕ, (fun s => dr m s * (c * u s)) = fun s => c * (dr m s * u s) := fun m => by funext s; ring
  simp only [e, csrRow_smul_fun, csrRow_smul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  ring

theorem leibnizR_poly (F : OpFam) (f1 f2 n : ℕ) (dl dr : ℕ → ℕ → ℝ) (a1 a2 : ℕ → ℕ → ℕ → ℝ) (α0 α1 α2 : ℕ → ℝ) (s : ℝ)
    (r : ℕ) :
    leibnizR F f1 f2 n dl dr a1 a2 (fun j => α0 j + α1 j * s + α2 j * s ^ 2) r =
      leibnizR F f1 f2 n dl dr a1 a2 α0 r + s * leibnizR F f1 f2 n dl dr a1 a2 α1 r +
        s ^ 2 * leibnizR F f1 f2 n dl dr a1 a2 α2 r := by
  have e : (fun j => α0 j + α1 j * s + α2 j * s ^ 2) = fun j => (α0 j + s * α1 j) + s ^ 2 * α2 j := by funext j; ring
  rw [e, leibnizR_add, leibnizR_add, leibnizR_smul, leibnizR_smul]

/-! ### the point and the interval family have the same Leibniz sums up to n = 2 -/

theorem opfam_swap (S : Struct) (swap : Bool) (fams : Array (Array SI × Array SI)) (ord : ℕ) (Dr Dl : Array IVec) :
    (buildOp S swap fams ord Dr Dl).swap = swap := rfl

theorem swap_PT_BL (iv : IvData) : (PTOf iv).swap = (BLOf iv).swap := by
  rw [PTOf_eq, buildPT_eq, opfam_swap, BLOf_eq, buildBL_eq, opfam_swap]

theorem leibnizR_PT_BL (iv : IvData) (f1 f2 n : ℕ) (hf1 : f1 < 2) (hf2 : f2 < 2) (hn : n ≤ 2) (dl dr : ℕ → ℕ → ℝ)
    (a1 a2 : ℕ → ℕ → ℕ → ℝ) (ξ : ℕ → ℝ) (r : ℕ) :
    leibnizR (PTOf iv) f1 f2 n dl dr a1 a2 ξ r = leibnizR (BLOf iv) f1 f2 n dl dr a1 a2 ξ r := by
  unfold leibnizR
  apply Finset.sum_congr rfl; intro i hi
  apply Finset.sum_congr rfl; intro j hj
  apply Finset.sum_congr rfl; intro k hk
  rw [Finset.mem_range] at hi hj hk
  obtain ⟨_, hp2, hi2⟩ := ptA2_shape iv f2 hf2 j (by omega)
  obtain ⟨_, hp1, hi1⟩ := ptA1_shape iv f1 hf1 k (by omega)
  obtain ⟨_, hq1, hj1, _, hq2, hj2⟩ := blA_shape iv f1 hf1 k (by omega)
  obtain ⟨_, _, _, _, hq2', hj2'⟩ := blA_shape iv f2 hf2 j (by omega)
  rw [hp2, hi2, hp1, hi1, hq1, hj1, hq2', hj2']

theorem kf_lt (F : OpFam) (kd : Kind) : kf1 F kd < 2 ∧ kf2 F kd < 2 := by
  unfold kf1 kf2
  cases kd <;> cases F.swap <;> simp [Kind.f1, Kind.f2]

/-! ### vtmv's q-th output -/

theorem vtmv_out (c : Ctx) (PT BL : OpFam) (kinds : Array Kind) (v : VT) (q : ℕ) (hq : q < kinds.size) :
    (vtmv c PT BL kinds v).1[q]! =
      ⟨((applyK PT v.c0 kinds #[0, 1, 2]).1[q]!)[0]!,
        (((applyK PT v.c1 kinds #[0, 1, 2]).1[q]!)[0]!).add (((applyK PT v.c0 kinds #[0, 1, 2]).1[q]!)[1]!),
        ((((applyK PT v.c2 kinds #[0, 1, 2]).1[q]!)[0]!).add (((applyK PT v.c1 kinds #[0, 1, 2]).1[q]!)[1]!)).add
          (IVec.divN 2 (((applyK PT v.c0 kinds #[0, 1, 2]).1[q]!)[2]!)),
        if !v.R.isZero then
          (((((applyK PT v.c2 kinds #[0, 1, 2]).1[q]!)[1]!).add (IVec.divN 2 (((applyK PT v.c1 kinds #[0, 1, 2]).1[q]!)[2]!))).add
            (tballP c.h (IVec.divN 2 (((applyK PT v.c2 kinds #[0, 1, 2]).1[q]!)[2]!)))).add
            (IVec.divN 6 (((applyK BL (vprange c v) kinds #[3]).1[q]!)[0]!)) |>.add
            (((applyK BL v.R kinds #[0]).1[q]!)[0]!)
        else
          ((((applyK PT v.c2 kinds #[0, 1, 2]).1[q]!)[1]!).add (IVec.divN 2 (((applyK PT v.c1 kinds #[0, 1, 2]).1[q]!)[2]!))).add
            (tballP c.h (IVec.divN 2 (((applyK PT v.c2 kinds #[0, 1, 2]).1[q]!)[2]!))) |>.add
            (IVec.divN 6 (((applyK BL (vprange c v) kinds #[3]).1[q]!)[0]!))⟩ := by
  unfold vtmv
  rw [get_range_map _ hq]
  by_cases hR : v.R.isZero = true
  · simp only [hR, Bool.not_true, Bool.false_eq_true, if_false]
  · simp only [hR, Bool.not_false, if_true]

/-! ### pointwise enclosures -/

/-- an IVec that encloses, for each i, some vector agreeing with x at i, with a common size, encloses x -/
theorem mem_of_pointwise {a : IVec} {n : ℕ} {x : ℕ → ℝ} (y0 : ℕ → ℝ) (h0 : a.Mem n y0)
    (h : ∀ i < n, ∃ y : ℕ → ℝ, a.Mem n y ∧ y i = x i) : a.Mem n x := by
  refine ⟨h0.1, h0.2.1, fun i hi => ?_⟩
  obtain ⟨y, hy, hyi⟩ := h i hi
  rw [← hyi]
  exact hy.2.2 i hi

end G2Num.CertSJ4.M
