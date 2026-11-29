/- generated (mode n2s4c) from L5AK5.lean 5a067ce3 -/
/-
G2Num.SJ4.L5AK5 (kernel-only; L5.2 applyK for core 5c, part 5): `applyK_holds : stmt_L52_applyK`, by the invariants of L5AK4 over
applyK's loops (forIn_inv_arr_Q, forIn_inv_range_Q); the innermost step splits on the three cache tests.
-/
import G2Num.SJ4.L5AK4

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ4.L5

open G2Num.PilotS4c

/-- the k-step's post-state, given the caches after the step, the accumulator before it and the term's enclosure -/
theorem invK_next {F : OpFam} {x : IVec} {n m1 f1 f2 nn : ℕ} {dl dr : ℕ → ℕ → ℝ} {a1 a2 : ℕ → ℕ → ℕ → ℝ} {ξ : ℕ → ℝ}
    {i j k : ℕ} {dx ys zs : Array (Option IVec)} {np : ℕ} {acc : Option IVec} {term : IVec}
    (hdx : CDX F x m1 dx) (hys : CYS F x m1 ys) (hzs : CZS F x m1 f1 f2 zs)
    (hA : AccInv n acc (fun r => sumI F f1 f2 nn dl dr a1 a2 ξ i r + sumJ F f1 f2 nn dl dr a1 a2 ξ i j r +
      sumK F f1 f2 nn dl dr a1 a2 ξ i j k r))
    (hT : term.Mem n (termR F f1 f2 nn i j k dl dr a1 a2 ξ)) (newacc : Option IVec)
    (hnew : (acc = none → newacc = some term) ∧ (∀ a, acc = some a → newacc = some (a.add term))) :
    InvK F x n m1 f1 f2 nn dl dr a1 a2 ξ i j (k + 1) (dx, ys, np, zs, newacc) := by
  refine ⟨hdx, hys, hzs, ?_, ?_⟩
  · have hS : ∀ r, (sumI F f1 f2 nn dl dr a1 a2 ξ i r + sumJ F f1 f2 nn dl dr a1 a2 ξ i j r +
        sumK F f1 f2 nn dl dr a1 a2 ξ i j k r) + termR F f1 f2 nn i j k dl dr a1 a2 ξ r =
        sumI F f1 f2 nn dl dr a1 a2 ξ i r + sumJ F f1 f2 nn dl dr a1 a2 ξ i j r +
          sumK F f1 f2 nn dl dr a1 a2 ξ i j (k + 1) r := fun r => by
      unfold sumK; rw [Finset.sum_range_succ]; ring
    refine accInv_congr hS ?_
    right
    rcases hA with ⟨h0, hS0⟩ | ⟨a, ha, haS⟩
    · refine ⟨term, hnew.1 h0, ?_⟩
      have e : (fun r => (sumI F f1 f2 nn dl dr a1 a2 ξ i r + sumJ F f1 f2 nn dl dr a1 a2 ξ i j r +
          sumK F f1 f2 nn dl dr a1 a2 ξ i j k r) + termR F f1 f2 nn i j k dl dr a1 a2 ξ r) =
          termR F f1 f2 nn i j k dl dr a1 a2 ξ := by
        funext r
        have h : sumI F f1 f2 nn dl dr a1 a2 ξ i r + sumJ F f1 f2 nn dl dr a1 a2 ξ i j r +
            sumK F f1 f2 nn dl dr a1 a2 ξ i j k r = 0 := hS0 r
        rw [h, zero_add]
      rw [e]; exact hT
    · exact ⟨a.add term, hnew.2 a ha, IVec.mem_add haS hT⟩
  · intro _
    rcases hA with ⟨h0, _⟩ | ⟨a, ha, _⟩
    · rw [hnew.1 h0]; exact Option.some_ne_none _
    · rw [hnew.2 a ha]; exact Option.some_ne_none _

theorem applyK_holds : stmt_L52_applyK := by
  intro F x kinds orders n nh ξ dl dr a1 a2 hx hE
  have hmax : ∀ o < orders.size, orders[o]! ≤ orders.foldl max 0 := fun o ho => le_foldl_max orders ho
  show (fun s : AKk => ∀ q < kinds.size, ∀ o < orders.size, ((s.2.2.2[q]!)[o]!).Mem n
      (leibnizR F (kf1 F kinds[q]!) (kf2 F kinds[q]!) orders[o]! dl dr a1 a2 ξ)) (Id.run (forIn kinds _ _))
  refine forIn_inv_arr_Q kinds (InvKd F x kinds orders n (orders.foldl max 0 + 1) dl dr a1 a2 ξ) _ _ _
    ⟨CDX_empty F x _, CYS_empty F x _, rfl, fun q' hq' => absurd hq' (Nat.not_lt_zero _)⟩ ?_
    (fun s hs => hs.2.2.2)
  -- the kinds step
  intro q hq b hb
  obtain ⟨hdx, hys, hsz, hout⟩ := hb
  refine ⟨_, rfl, ?_⟩
  show (fun so : AKo => InvKd F x kinds orders n (orders.foldl max 0 + 1) dl dr a1 a2 ξ (q + 1)
      (so.1, so.2.1, so.2.2.1, b.2.2.2.push so.2.2.2.2)) (Id.run (forIn orders _ _))
  have hf1 := kf1_lt F kinds[q]!
  have hf2 := kf2_lt F kinds[q]!
  refine forIn_inv_arr_Q orders
    (InvO F x orders n (orders.foldl max 0 + 1) (kf1 F kinds[q]!) (kf2 F kinds[q]!) dl dr a1 a2 ξ) _ _ _ ?_ ?_ ?_
  · exact ⟨hdx, hys, CZS_empty F x _ _ _, rfl, fun o' ho' => absurd ho' (Nat.not_lt_zero _)⟩
  rotate_left
  · -- after the orders loop: the kinds invariant at q + 1
    intro so ⟨hdx', hys', _, hosz, hok⟩
    refine ⟨hdx', hys', by simp [hsz], fun q' hq' o ho => ?_⟩
    by_cases hlt : q' < q
    · rw [getElem!_push_lt _ _ (by omega)]
      exact hout q' hlt o ho
    · have he : q' = q := by omega
      subst he
      rw [← hsz, getElem!_push_eq, hsz]
      exact hok o ho
  -- the orders step
  intro o ho c hc
  obtain ⟨hdx, hys, hzs, hcsz, hcok⟩ := hc
  refine ⟨_, rfl, ?_⟩
  have hnn := hmax o ho
  show (fun si : AKi => InvO F x orders n (orders.foldl max 0 + 1) (kf1 F kinds[q]!) (kf2 F kinds[q]!) dl dr a1 a2 ξ
      (o + 1) (si.1, si.2.1, si.2.2.1, si.2.2.2.1, c.2.2.2.2.push si.2.2.2.2.get!)) (Id.run (forIn [:orders[o]! + 1] _ _))
  refine forIn_inv_range_Q (orders[o]! + 1)
    (InvI F x n (orders.foldl max 0 + 1) (kf1 F kinds[q]!) (kf2 F kinds[q]!) orders[o]! dl dr a1 a2 ξ)
    (fun si : AKi => InvO F x orders n (orders.foldl max 0 + 1) (kf1 F kinds[q]!) (kf2 F kinds[q]!) dl dr a1 a2 ξ
      (o + 1) (si.1, si.2.1, si.2.2.1, si.2.2.2.1, c.2.2.2.2.push si.2.2.2.2.get!)) _ _ ?_ ?_ ?_
  · exact ⟨hdx, hys, hzs, Or.inl ⟨rfl, fun r => by unfold sumI; rw [Finset.sum_range_zero]⟩, fun h => absurd h (lt_irrefl 0)⟩
  rotate_left
  · -- after the i-loop: the orders invariant at o + 1
    intro si ⟨hdx', hys', hzs', hacc, hne⟩
    obtain ⟨a, ha, haS⟩ := accInv_some hacc (hne (Nat.succ_pos _))
    refine ⟨hdx', hys', hzs', by simp [hcsz], fun o' ho' => ?_⟩
    by_cases hlt : o' < o
    · rw [getElem!_push_lt _ _ (by omega)]
      exact hcok o' hlt
    · have he : o' = o := by omega
      subst he
      rw [← hcsz, getElem!_push_eq, hcsz, ha]
      simp only [Option.get!_some]
      rw [leibnizR_eq]
      exact haS
  -- the i step
  intro i hi d hd
  obtain ⟨hdx, hys, hzs, hacc, hne⟩ := hd
  refine ⟨_, rfl, ?_⟩
  show (fun sj : AKi => InvI F x n (orders.foldl max 0 + 1) (kf1 F kinds[q]!) (kf2 F kinds[q]!) orders[o]! dl dr a1 a2 ξ
      (i + 1) (sj.1, sj.2.1, sj.2.2.1, sj.2.2.2.1, sj.2.2.2.2)) (Id.run (forIn [:orders[o]! + 1 - i] _ _))
  refine forIn_inv_range_Q (orders[o]! + 1 - i)
    (InvJ F x n (orders.foldl max 0 + 1) (kf1 F kinds[q]!) (kf2 F kinds[q]!) orders[o]! dl dr a1 a2 ξ i)
    (fun sj : AKi => InvI F x n (orders.foldl max 0 + 1) (kf1 F kinds[q]!) (kf2 F kinds[q]!) orders[o]! dl dr a1 a2 ξ
      (i + 1) (sj.1, sj.2.1, sj.2.2.1, sj.2.2.2.1, sj.2.2.2.2)) _ _ ?_ ?_ ?_
  · exact ⟨hdx, hys, hzs, accInv_congr (fun r => by unfold sumJ; rw [Finset.sum_range_zero, add_zero]) hacc,
      fun h => hne (by omega)⟩
  rotate_left
  · -- after the j-loop: the i invariant at i + 1
    intro sj ⟨hdx', hys', hzs', hacc', hne'⟩
    refine ⟨hdx', hys', hzs', accInv_congr (fun r => ?_) hacc', fun _ => hne' (Or.inr (by omega))⟩
    unfold sumI sumJ; rw [Finset.sum_range_succ]
  -- the j step
  intro j hj e he
  obtain ⟨hdx, hys, hzs, hacc, hne⟩ := he
  refine ⟨_, rfl, ?_⟩
  show (fun sk : AKi => InvJ F x n (orders.foldl max 0 + 1) (kf1 F kinds[q]!) (kf2 F kinds[q]!) orders[o]! dl dr a1 a2 ξ
      i (j + 1) (sk.1, sk.2.1, sk.2.2.1, sk.2.2.2.1, sk.2.2.2.2)) (Id.run (forIn [:orders[o]! + 1 - i - j] _ _))
  refine forIn_inv_range_Q (orders[o]! + 1 - i - j)
    (InvK F x n (orders.foldl max 0 + 1) (kf1 F kinds[q]!) (kf2 F kinds[q]!) orders[o]! dl dr a1 a2 ξ i j)
    (fun sk : AKi => InvJ F x n (orders.foldl max 0 + 1) (kf1 F kinds[q]!) (kf2 F kinds[q]!) orders[o]! dl dr a1 a2 ξ
      i (j + 1) (sk.1, sk.2.1, sk.2.2.1, sk.2.2.2.1, sk.2.2.2.2)) _ _ ?_ ?_ ?_
  · exact ⟨hdx, hys, hzs, accInv_congr (fun r => by unfold sumK; rw [Finset.sum_range_zero, add_zero]) hacc,
      fun h => by rcases h with h | h | h; exact hne (Or.inl h); exact hne (Or.inr h); omega⟩
  rotate_left
  · -- after the k-loop: the j invariant at j + 1
    intro sk ⟨hdx', hys', hzs', hacc', hne'⟩
    refine ⟨hdx', hys', hzs', accInv_congr (fun r => ?_) hacc', fun _ => hne' (Or.inr (Or.inr (by omega)))⟩
    unfold sumJ sumK; rw [Finset.sum_range_succ]; ring
  -- the k step
  intro k hk s hs
  obtain ⟨dx, ys, np, zs, acc⟩ := s
  obtain ⟨hdx, hys, hzs, hacc, _⟩ := hs
  dsimp only at hdx hys hzs hacc
  have hi' : i ≤ orders.foldl max 0 := by omega
  have hj' : j ≤ orders.foldl max 0 := by omega
  have hk' : k ≤ orders.foldl max 0 := by omega
  have hl' : orders[o]! - i - j - k ≤ orders.foldl max 0 := by omega
  have hjM : j < orders.foldl max 0 + 1 := by omega
  have hkM : k < orders.foldl max 0 + 1 := by omega
  have hlM : orders[o]! - i - j - k < orders.foldl max 0 + 1 := by omega
  have hT := termV_mem (nn := orders[o]!) hx hE hf1 hf2 hi' hj' hk' hl'
  dsimp only
  simp only [show (if F.swap = true then kinds[q]!.f2 else kinds[q]!.f1) = kf1 F kinds[q]! from rfl,
    show (if F.swap = true then kinds[q]!.f1 else kinds[q]!.f2) = kf2 F kinds[q]! from rfl]
  by_cases h1 : zs[(j * (orders.foldl max 0 + 1) + k) * (orders.foldl max 0 + 1) + (orders[o]! - i - j - k)]!.isNone = true
  · simp only [h1, if_true]
    by_cases h2 : ys[(kf1 F kinds[q]! * (orders.foldl max 0 + 1) + k) * (orders.foldl max 0 + 1) +
        (orders[o]! - i - j - k)]!.isNone = true
    · simp only [h2, if_true]
      by_cases h3 : dx[orders[o]! - i - j - k]!.isNone = true
      · -- zs, ys and dx empty
        simp only [h3, if_true]
        refine ⟨_, rfl, ?_⟩
        have e1 := CDX_set hdx hlM
        rw [e1.2, Option.get!_some]
        have e2 := CYS_set hys hf1 hkM hlM
        rw [e2.2, Option.get!_some]
        have e3 := CZS_set hzs hjM hkM hlM
        rw [e3.2, Option.get!_some]
        exact invK_next e1.1 e2.1 e3.1 hacc hT _ ⟨fun h => by subst h; rfl, fun a h => by subst h; rfl⟩
      · -- zs and ys empty, dx holds
        simp only [h3, if_false]
        refine ⟨_, rfl, ?_⟩
        have e1 := CDX_keep hdx hlM h3
        rw [e1, Option.get!_some]
        have e2 := CYS_set hys hf1 hkM hlM
        rw [e2.2, Option.get!_some]
        have e3 := CZS_set hzs hjM hkM hlM
        rw [e3.2, Option.get!_some]
        exact invK_next hdx e2.1 e3.1 hacc hT _ ⟨fun h => by subst h; rfl, fun a h => by subst h; rfl⟩
    · -- zs empty, ys holds
      simp only [h2, if_false]
      refine ⟨_, rfl, ?_⟩
      have e2 := CYS_keep hys hf1 hkM hlM h2
      rw [e2, Option.get!_some]
      have e3 := CZS_set hzs hjM hkM hlM
      rw [e3.2, Option.get!_some]
      exact invK_next hdx hys e3.1 hacc hT _ ⟨fun h => by subst h; rfl, fun a h => by subst h; rfl⟩
  · -- zs holds
    simp only [h1, if_false]
    refine ⟨_, rfl, ?_⟩
    have e3 := CZS_keep hzs hjM hkM hlM h1
    rw [e3, Option.get!_some]
    exact invK_next hdx hys hzs hacc hT _ ⟨fun h => by subst h; rfl, fun a h => by subst h; rfl⟩

end G2Num.CertSJ4.L5
