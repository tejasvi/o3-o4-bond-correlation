/- generated from G2SJ.S2c3 ac75e031 (re-pointed: Stage3b -> Stage3by, Spec3c -> Spec3y; namespace G2Num.CertSJ3Y) -/
/-
G2SJ.S2c3 (kernel-only; stage S2 of the small-J skeleton, N = 3, part c): the Frobenius expansion of the Eckart-Young error.
‖T0 - Vᵀ Λ V‖_F² = ‖T0‖_F² - 2 Σ_k Λ_k v_kᵀ T0 v_k + Σ_{k,l} Λ_k Λ_l (V Vᵀ)_{kl}² (a finite-sum identity), the Gram sum
ggUp ≥ Σ Λ_k Λ_l G_{kl}² and the trace sum trLo ≤ Σ_k Λ_k v_kᵀ T0 v_k (scale 2^Q), from the exact Gram matrix and an enclosure
of T0 v_k (applyK at order 0).
-/
import G2SJ.S2b3y

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y

open G2Num.PilotS3c

/-- the Frobenius expansion of T0 - Vᵀ diag(Λ) V -/
theorem frob_expand {m n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (V : Matrix (Fin m) (Fin n) ℝ) (Λ : Fin m → ℝ) :
    ∑ i, ∑ j, (T i j - (V.transpose * Matrix.diagonal Λ * V) i j) ^ 2 =
      ∑ i, ∑ j, T i j ^ 2 - 2 * ∑ k, Λ k * ∑ i, ∑ j, V k i * T i j * V k j +
        ∑ k, ∑ l, Λ k * Λ l * (V * V.transpose) k l ^ 2 := by
  have hF : ∀ i j, (V.transpose * Matrix.diagonal Λ * V) i j = ∑ k, V k i * Λ k * V k j := by
    intro i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal, Matrix.of_apply]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  have hG : ∀ k l, (V * V.transpose) k l = ∑ i, V k i * V l i := by
    intro k l; simp [Matrix.mul_apply, Matrix.transpose_apply]
  simp only [hF, hG]
  have e1 : ∀ i j, (T i j - ∑ k, V k i * Λ k * V k j) ^ 2 =
      T i j ^ 2 - 2 * (∑ k, Λ k * (V k i * T i j * V k j)) +
        ∑ k, ∑ l, Λ k * Λ l * (V k i * V l i) * (V k j * V l j) := by
    intro i j
    have hs : (∑ k, V k i * Λ k * V k j) ^ 2 = ∑ k, ∑ l, Λ k * Λ l * (V k i * V l i) * (V k j * V l j) := by
      rw [sq, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl; intro k _; apply Finset.sum_congr rfl; intro l _; ring
    have hc : T i j * ∑ k, V k i * Λ k * V k j = ∑ k, Λ k * (V k i * T i j * V k j) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro k _; ring
    rw [sub_sq, hs, ← hc]; ring
  simp only [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have r1 : ∑ i, ∑ j, ∑ k, Λ k * (V k i * T i j * V k j) = ∑ k, Λ k * ∑ i, ∑ j, V k i * T i j * V k j := by
    have hk : ∀ k, Λ k * ∑ i, ∑ j, V k i * T i j * V k j = ∑ i, ∑ j, Λ k * (V k i * T i j * V k j) := by
      intro k; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; rw [Finset.mul_sum]
    simp only [hk]
    calc ∑ i, ∑ j, ∑ k, Λ k * (V k i * T i j * V k j) = ∑ i, ∑ k, ∑ j, Λ k * (V k i * T i j * V k j) :=
          Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = ∑ k, ∑ i, ∑ j, Λ k * (V k i * T i j * V k j) := Finset.sum_comm
  have r2 : ∑ i, ∑ j, ∑ k, ∑ l, Λ k * Λ l * (V k i * V l i) * (V k j * V l j) =
      ∑ k, ∑ l, Λ k * Λ l * (∑ i, V k i * V l i) ^ 2 := by
    have : ∀ k l, Λ k * Λ l * (∑ i, V k i * V l i) ^ 2 =
        ∑ i, ∑ j, Λ k * Λ l * (V k i * V l i) * (V k j * V l j) := by
      intro k l
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    simp only [this]
    calc ∑ i, ∑ j, ∑ k, ∑ l, Λ k * Λ l * (V k i * V l i) * (V k j * V l j)
        = ∑ i, ∑ k, ∑ j, ∑ l, Λ k * Λ l * (V k i * V l i) * (V k j * V l j) :=
          Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = ∑ i, ∑ k, ∑ l, ∑ j, Λ k * Λ l * (V k i * V l i) * (V k j * V l j) :=
          Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => Finset.sum_comm))
      _ = ∑ k, ∑ i, ∑ l, ∑ j, Λ k * Λ l * (V k i * V l i) * (V k j * V l j) := Finset.sum_comm
      _ = ∑ k, ∑ l, ∑ i, ∑ j, Λ k * Λ l * (V k i * V l i) * (V k j * V l j) :=
          Finset.sum_congr rfl (fun k _ => Finset.sum_comm)
  rw [r1, r2]

/-- **ggUp ≥ Σ_{k,l} Λ_k Λ_l (V Vᵀ)_{kl}²** (scale 2^Q) -/
theorem ggUp_bound (r : R0) (hV : VShape r) :
    ∑ k, ∑ l, Lr r k * Lr r l * (Vr r * (Vr r).transpose) k l ^ 2 ≤ (pmGgUp r : ℝ) / 2 ^ Q := by
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  have hfold : pmGgUp r = ((List.range' 0 (pmM r)).map (fun k => ((List.range' 0 (pmM r)).map (fun l =>
      (SI.pt r.Lam[k]! * SI.pt r.Lam[l]! * SI.pt ((pmG r)[k]!)[l]! * SI.pt ((pmG r)[k]!)[l]!).hi)).sum)).sum := by
    simp only [pmGgUp, foldl_add_int, zero_add]
  rw [le_div_iff₀ hQ, hfold, Int.cast_list_sum, List.map_map, list_sum_range', Finset.sum_mul]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum
  intro k _
  simp only [Function.comp_apply, Int.cast_list_sum, List.map_map]
  rw [list_sum_range', Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum
  intro l _
  simp only [Function.comp_apply]
  have hg := gram_eq r hV k l
  have m1 := SI.mem_mul (SI.mem_pt r.Lam[k.val]!) (SI.mem_pt r.Lam[l.val]!)
  have m2 := SI.mem_mul m1 (SI.mem_pt ((pmG r)[k.val]!)[l.val]!)
  have m3 := SI.mem_mul m2 (SI.mem_pt ((pmG r)[k.val]!)[l.val]!)
  have h3 := m3.2
  have hgq : (((pmG r)[k.val]!)[l.val]! : ℝ) / 2 ^ Q = (Vr r * (Vr r).transpose) k l := by
    rw [hg]; field_simp
  rw [hgq] at h3
  have e : Lr r k * Lr r l * (Vr r * (Vr r).transpose) k l ^ 2 * 2 ^ Q =
      (r.Lam[k.val]! : ℝ) / 2 ^ Q * ((r.Lam[l.val]! : ℝ) / 2 ^ Q) * (Vr r * (Vr r).transpose) k l *
        (Vr r * (Vr r).transpose) k l * 2 ^ Q := by
    simp only [Lr]; ring
  rw [e]
  exact h3

/-- **trLo ≤ Σ_k Λ_k v_kᵀ T0 v_k** (scale 2^Q), from an enclosure of T0 v_k by applyK at order 0 -/
theorem trLo_bound (r : R0) (hV : VShape r) (T0 : Matrix (Fin (pmN r)) (Fin (pmN r)) ℝ)
    (hT0 : ∀ k < pmM r, (((applyK r.PT (pmVv r)[k]! #[.S] #[0]).1[0]!)[0]!).Mem (pmN r)
      (fun i => if h : i < pmN r then ∑ j : Fin (pmN r), T0 ⟨i, h⟩ j * (((r.Vm[k]!)[j.val]! : ℝ) / 2 ^ P) else 0)) :
    (pmTrLo r : ℝ) / 2 ^ Q ≤ ∑ k, Lr r k * ∑ i, ∑ j, Vr r k i * T0 i j * Vr r k j := by
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  have hfold : pmTrLo r = ((List.range' 0 (pmM r)).map (fun k =>
      (SI.pt r.Lam[k]! * mdot (pmVv r)[k]! ((applyK r.PT (pmVv r)[k]! #[.S] #[0]).1[0]!)[0]!).lo)).sum := by
    simp only [pmTrLo, foldl_add_int, zero_add]
  rw [div_le_iff₀ hQ, hfold, Int.cast_list_sum, List.map_map, list_sum_range', Finset.sum_mul]
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_le_sum
  intro k _
  simp only [Function.comp_apply]
  have hk := k.isLt
  have hvk : (pmVv r)[k.val]! = IVec.ofPoint r.Vm[k.val]! := by
    simp [pmVv, Array.getElem!_eq_getD, Array.getD, pmM] at hk ⊢; simp [hk]
  have hmv : ((pmVv r)[k.val]!).Mem (pmN r) (fun i => ((r.Vm[k.val]!)[i]! : ℝ) / 2 ^ P) := by
    rw [hvk, ← hV k.val hk]; exact IVec.mem_ofPoint _
  have hmd := mem_mdot hmv (hT0 k.val hk)
  have hm := SI.mem_mul (SI.mem_pt r.Lam[k.val]!) hmd
  have h1 := hm.1
  have e : Lr r k * ∑ i, ∑ j, Vr r k i * T0 i j * Vr r k j =
      (r.Lam[k.val]! : ℝ) / 2 ^ Q * ∑ i ∈ Finset.range (pmN r), ((r.Vm[k.val]!)[i]! : ℝ) / 2 ^ P *
        (if h : i < pmN r then ∑ j : Fin (pmN r), T0 ⟨i, h⟩ j * (((r.Vm[k.val]!)[j.val]! : ℝ) / 2 ^ P) else 0) := by
    simp only [Lr]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range (fun i => ((r.Vm[k.val]!)[i]! : ℝ) / 2 ^ P *
      (if h : i < pmN r then ∑ j : Fin (pmN r), T0 ⟨i, h⟩ j * (((r.Vm[k.val]!)[j.val]! : ℝ) / 2 ^ P) else 0))]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Fin.is_lt, dif_pos, Fin.eta, Finset.mul_sum, Vr]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [e]
  exact h1

end G2Num.CertSJ3Y
