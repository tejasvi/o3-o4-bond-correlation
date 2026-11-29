/-
G2S4a.FlipGen (post-freeze; (c)). The generic FlipFacts lemma. flipArr is the flip array of the cores'
statesOf (the same code in core 5c and in the small-J cores), written over the state loop's arrays ts, hs, bs at level L. If the
states are distinct, have labels ≤ L and are closed under t ↔ b (StatesOK), flipArr is the t ↔ b involution of the states
(flipArr_spec); since flipL e_(t,h,b) = e_(b,h,t) (flipL_eS), flipL acts on the embedded states by the flip array
(flipFacts_gen). No core module is imported: a core supplies (statesOf SL).flip = flipArr SL.L SL.ts SL.hs SL.bs and StatesOK.
-/
import G2S4a.Flip3
import G2S4a.LinkDefs

set_option autoImplicit false

noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace G2S4a

open G2Kernel

/-! ### the statements (c)) -/

/-- the index table of the cores' statesOf at level L: idx[(t n + h) n + b] = s for the state s = (t, h, b), n = L + 1 -/
def flipIdx (L : ℕ) (ts hs bs : Array ℕ) : Array ℕ :=
  (List.range' 0 ts.size).foldl (fun idx s => idx.set! ((ts[s]! * (L + 1) + hs[s]!) * (L + 1) + bs[s]!) s)
    (Array.replicate ((L + 1) * (L + 1) * (L + 1)) 0)

/-- the flip array of the cores' statesOf (the same code in core 5c and in the small-J cores) -/
def flipArr (L : ℕ) (ts hs bs : Array ℕ) : Array ℕ :=
  (Array.range ts.size).map (fun s => (flipIdx L ts hs bs)[(bs[s]! * (L + 1) + hs[s]!) * (L + 1) + ts[s]!]!)

/-- the facts of the state loop that the flip needs: equal sizes, labels ≤ L, distinct states, closed under t ↔ b -/
def StatesOK (L : ℕ) (ts hs bs : Array ℕ) : Prop :=
  hs.size = ts.size ∧ bs.size = ts.size ∧ (∀ s < ts.size, ts[s]! ≤ L ∧ hs[s]! ≤ L ∧ bs[s]! ≤ L) ∧
    (∀ s < ts.size, ∀ s' < ts.size, ts[s]! = ts[s']! → hs[s]! = hs[s']! → bs[s]! = bs[s']! → s = s') ∧
    (∀ s < ts.size, ∃ s' < ts.size, ts[s']! = bs[s]! ∧ hs[s']! = hs[s]! ∧ bs[s']! = ts[s]!)

/-! ### arrays -/

theorem setN_get (A : Array ℕ) (k v j : ℕ) (hj : j < A.size) : (A.set! k v)[j]! = if k = j then v else A[j]! := by
  rw [Array.set!_eq_setIfInBounds, getElem!_pos (A.setIfInBounds k v) j (by rw [Array.size_setIfInBounds]; exact hj),
    getElem!_pos A j hj, Array.getElem_setIfInBounds hj]

theorem setN_size (A : Array ℕ) (k v : ℕ) : (A.set! k v).size = A.size := by
  rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]

theorem rmapN_get (f : ℕ → ℕ) (n i : ℕ) (hi : i < n) : ((Array.range n).map f)[i]! = f i := by
  have h1 : i < (Array.range n).size := by rw [Array.size_range]; exact hi
  rw [getElem!_pos _ i (by rw [Array.size_map]; exact h1), Array.getElem_map, Array.getElem_range]

/-! ### the keys -/

theorem key_lt {n t h b : ℕ} (ht : t < n) (hh : h < n) (hb : b < n) : (t * n + h) * n + b < n * n * n := by
  have h1 : t * n + h + 1 ≤ n * n := by nlinarith
  have h2 : (t * n + h + 1) * n ≤ n * n * n := Nat.mul_le_mul_right n h1
  nlinarith

theorem key_inj {n t h b t' h' b' : ℕ} (hh : h < n) (hb : b < n) (hh' : h' < n) (hb' : b' < n)
    (he : (t * n + h) * n + b = (t' * n + h') * n + b') : t = t' ∧ h = h' ∧ b = b' := by
  have hn : 0 < n := by omega
  have dmod : ∀ x y : ℕ, y < n → (x * n + y) % n = y := fun x y hy => by
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]
  have ddiv : ∀ x y : ℕ, y < n → (x * n + y) / n = x := fun x y hy => by
    rw [add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hy, zero_add]
  have e1 : ((t * n + h) * n + b) % n = ((t' * n + h') * n + b') % n := by rw [he]
  have e2 : ((t * n + h) * n + b) / n = ((t' * n + h') * n + b') / n := by rw [he]
  rw [dmod _ _ hb, dmod _ _ hb'] at e1
  rw [ddiv _ _ hb, ddiv _ _ hb'] at e2
  have e3 : (t * n + h) % n = (t' * n + h') % n := by rw [e2]
  have e4 : (t * n + h) / n = (t' * n + h') / n := by rw [e2]
  rw [dmod _ _ hh, dmod _ _ hh'] at e3
  rw [ddiv _ _ hh, ddiv _ _ hh'] at e4
  exact ⟨e4, e3, e1⟩

/-! ### the index table and the flip array -/

theorem flipIdx_spec {L : ℕ} {ts hs bs : Array ℕ} (h : StatesOK L ts hs bs) :
    ∀ j < ts.size, (flipIdx L ts hs bs)[(ts[j]! * (L + 1) + hs[j]!) * (L + 1) + bs[j]!]! = j := by
  obtain ⟨_, _, hlab, hinj, _⟩ := h
  have hk : ∀ k, k ≤ ts.size →
      ((List.range' 0 k).foldl (fun idx s => idx.set! ((ts[s]! * (L + 1) + hs[s]!) * (L + 1) + bs[s]!) s)
        (Array.replicate ((L + 1) * (L + 1) * (L + 1)) 0)).size = (L + 1) * (L + 1) * (L + 1) ∧
      ∀ j < k, ((List.range' 0 k).foldl (fun idx s => idx.set! ((ts[s]! * (L + 1) + hs[s]!) * (L + 1) + bs[s]!) s)
        (Array.replicate ((L + 1) * (L + 1) * (L + 1)) 0))[(ts[j]! * (L + 1) + hs[j]!) * (L + 1) + bs[j]!]! = j := by
    intro k
    induction k with
    | zero => intro _; exact ⟨by simp, fun j hj => absurd hj (by omega)⟩
    | succ k ih =>
      intro hk1
      obtain ⟨i1, i2⟩ := ih (by omega)
      rw [List.range'_1_concat, List.foldl_append, List.foldl_cons, List.foldl_nil, Nat.zero_add]
      generalize ((List.range' 0 k).foldl (fun idx s => idx.set! ((ts[s]! * (L + 1) + hs[s]!) * (L + 1) + bs[s]!) s)
        (Array.replicate ((L + 1) * (L + 1) * (L + 1)) 0)) = A at i1 i2 ⊢
      obtain ⟨tk, hk', bk⟩ := hlab k (by omega)
      have hkey : (ts[k]! * (L + 1) + hs[k]!) * (L + 1) + bs[k]! < A.size := by
        rw [i1]; exact key_lt (by omega) (by omega) (by omega)
      refine ⟨by rw [setN_size, i1], fun j hj => ?_⟩
      obtain ⟨tj, hj', bj⟩ := hlab j (by omega)
      have hkeyj : (ts[j]! * (L + 1) + hs[j]!) * (L + 1) + bs[j]! < A.size := by
        rw [i1]; exact key_lt (by omega) (by omega) (by omega)
      rw [setN_get _ _ _ _ hkeyj]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj2 | rfl
      · have hne : (ts[k]! * (L + 1) + hs[k]!) * (L + 1) + bs[k]! ≠ (ts[j]! * (L + 1) + hs[j]!) * (L + 1) + bs[j]! := by
          intro he
          obtain ⟨e1, e2, e3⟩ := key_inj (by omega) (by omega) (by omega) (by omega) he
          have := hinj k (by omega) j (by omega) e1 e2 e3
          omega
        rw [if_neg hne]
        exact i2 j hj2
      · rw [if_pos rfl]
  exact (hk ts.size le_rfl).2

/-- ★ the flip array is the t ↔ b involution of the states -/
theorem flipArr_spec {L : ℕ} {ts hs bs : Array ℕ} (h : StatesOK L ts hs bs) :
    (flipArr L ts hs bs).size = ts.size ∧ ∀ s < ts.size, (flipArr L ts hs bs)[s]! < ts.size ∧
      ts[(flipArr L ts hs bs)[s]!]! = bs[s]! ∧ hs[(flipArr L ts hs bs)[s]!]! = hs[s]! ∧
      bs[(flipArr L ts hs bs)[s]!]! = ts[s]! := by
  have hidx := flipIdx_spec h
  obtain ⟨_, _, _, _, hsw⟩ := h
  refine ⟨by simp [flipArr], fun s hs' => ?_⟩
  obtain ⟨s', hs'lt, e1, e2, e3⟩ := hsw s hs'
  have hget : (flipArr L ts hs bs)[s]! = s' := by
    unfold flipArr
    rw [rmapN_get _ _ _ hs', ← e1, ← e2, ← e3]
    exact hidx s' hs'lt
  rw [hget]
  exact ⟨hs'lt, e1, e2, e3⟩

/-! ### the flip of the basis functions -/

theorem flipL_toL2 (N : ℕ) (v w : C(Col N, ℝ)) (h : ∀ x, v (flipC N x) = w x) :
    flipL N (toL2 (mu3 N) v) = toL2 (mu3 N) w := by
  refine Lp.ext_iff.mpr ?_
  have h1 : (fun x => (toL2 (mu3 N) v : Col N → ℝ) (flipC N x)) =ᵐ[mu3 N] fun x => v (flipC N x) :=
    mp_flipC.quasiMeasurePreserving.ae_eq_comp (toL2_ae (mu3 N) v)
  filter_upwards [compL_ae (mu3 N) (flipC N) mp_flipC (toL2 (mu3 N) v), h1, toL2_ae (mu3 N) w] with x a1 a2 a3
  show (flipL N (toL2 (mu3 N) v) : Col N → ℝ) x = (toL2 (mu3 N) w : Col N → ℝ) x
  rw [show flipL N (toL2 (mu3 N) v) = compL (mu3 N) (flipC N) mp_flipC (toL2 (mu3 N) v) from rfl, a1,
    Function.comp_apply, a2, a3, h]

theorem thetaC_flip (N : ℕ) (s : Fin 3 → ℕ) (x : Col N) : thetaC N s (flipC N x) = thetaC N ![s 2, s 1, s 0] x := by
  rw [thetaC_apply, thetaC_apply, flipC_zero, flipC_one, flipC_two]
  show ∫ w, zonal N (s 0) (x 2) w * zonal N (s 1) (x 1) w * zonal N (s 2) (x 0) w ∂(omega N) =
    ∫ w, zonal N (s 2) (x 0) w * zonal N (s 1) (x 1) w * zonal N (s 0) (x 2) w ∂(omega N)
  congr 1
  funext w
  ring

theorem flipL_thetaFn (N : ℕ) (s : Fin 3 → ℕ) : flipL N (thetaFn N s) = thetaFn N ![s 2, s 1, s 0] :=
  flipL_toL2 N _ _ (thetaC_flip N s)

theorem Theta_flip (N : ℕ) (s : Fin 3 → ℕ) : Theta N ![s 2, s 1, s 0] = Theta N s := by
  unfold Theta
  rw [← flipL_thetaFn, norm_flipL]

/-- the flip of a basis function: flipL e_(t,h,b) = e_(b,h,t) -/
theorem flipL_eS (N : ℕ) (s : Fin 3 → ℕ) : flipL N (eS N s) = eS N ![s 2, s 1, s 0] := by
  unfold eS
  rw [map_smul, flipL_thetaFn, Theta_flip]

/-! ### the generic FlipFacts -/

/-- ★ the generic FlipFacts: on the embedded states of the loop, flipL acts by the flip array -/
theorem flipFacts_gen {L : ℕ} {ts hs bs : Array ℕ} (h : StatesOK L ts hs bs) (N : ℕ) {m : ℕ} (hm : ts.size = m)
    (st : Fin m → Fin 3 → ℕ) (hst : ∀ i : Fin m, st i = ![ts[i.val]!, hs[i.val]!, bs[i.val]!]) :
    (flipArr L ts hs bs).size = m ∧ (∀ i < m, (flipArr L ts hs bs)[i]! < m) ∧
      ∀ y : EuclideanSpace ℝ (Fin m), flipL N (embS N st y) =
        embS N st (WithLp.toLp 2 (fun i => if h : (flipArr L ts hs bs)[i.val]! < m then y ⟨_, h⟩ else 0)) := by
  obtain ⟨hsize, hspec⟩ := flipArr_spec h
  have hinj := h.2.2.2.1
  subst hm
  refine ⟨hsize, fun i hi => (hspec i hi).1, fun y => ?_⟩
  let fl : Fin ts.size → Fin ts.size := fun i => ⟨(flipArr L ts hs bs)[i.val]!, (hspec i.val i.isLt).1⟩
  have hst_fl : ∀ i, st (fl i) = ![st i 2, st i 1, st i 0] := fun i => by
    obtain ⟨_, e1, e2, e3⟩ := hspec i.val i.isLt
    rw [hst (fl i), hst i]
    show ![ts[(flipArr L ts hs bs)[i.val]!]!, hs[(flipArr L ts hs bs)[i.val]!]!, bs[(flipArr L ts hs bs)[i.val]!]!] =
      ![bs[i.val]!, hs[i.val]!, ts[i.val]!]
    rw [e1, e2, e3]
  have hinvol : ∀ i, fl (fl i) = i := fun i => by
    apply Fin.ext
    obtain ⟨_, e1, e2, e3⟩ := hspec i.val i.isLt
    obtain ⟨hk, f1, f2, f3⟩ := hspec (fl i).val (fl i).isLt
    exact hinj _ hk _ i.isLt (f1.trans e3) (f2.trans e2) (f3.trans e1)
  have hL : ∀ i : Fin ts.size, flipL N (y i • eS N (st i)) = y i • eS N (st (fl i)) := fun i => by
    rw [map_smul, flipL_eS, hst_fl]
  unfold embS
  rw [map_sum]
  refine Fintype.sum_equiv (Function.Involutive.toPerm fl hinvol) _ _ fun i => ?_
  show flipL N (y i • eS N (st i)) =
    (if h : (flipArr L ts hs bs)[(fl i).val]! < ts.size then y ⟨_, h⟩ else 0) • eS N (st (fl i))
  rw [hL, dif_pos (hspec (fl i).val (fl i).isLt).1]
  have e : (⟨(flipArr L ts hs bs)[(fl i).val]!, (hspec (fl i).val (fl i).isLt).1⟩ : Fin ts.size) = i := hinvol i
  rw [e]

end G2S4a
