/- generated (mode n2s4c) from L5AK2.lean 64e7c15a -/
/-
G2Num.SJ4.L5AK2 (kernel-only; L5.2 applyK for core 5c, part 2): the cache facts of applyK. dxv, ysv, zsv are the values its three caches
hold (Dr_l x, A1_{f,k} Dr_l x, A2_{f2,j} A1_{f1,k} Dr_l x); CDX, CYS, CZS say each cache entry is empty or holds its value; a set! at
the slot of (f, k, l) keeps that (mixed-radix slots are distinct); termR is the real summand of leibnizR and the core's term
encloses it (termV_mem); AccInv is the accumulator invariant (empty with a zero sum, or an enclosure of the partial sum).
-/
import G2Num.SJ4.L5AK1
import G2Num.SJ4.L5StmtsF

set_option autoImplicit false

namespace G2Num.CertSJ4.L5

open G2Num.PilotS4c

theorem getElem!_set!_of_lt {α : Type} [Inhabited α] (a : Array α) {i j : ℕ} (v : α) (hi : i < a.size) (hj : j < a.size) :
    (a.set! i v)[j]! = if i = j then v else a[j]! := by
  rw [getElem!_pos (a.set! i v) j (by simpa using hj), getElem!_pos a j hj]
  simp [Array.set!, Array.setIfInBounds, hi, Array.getElem_set]

theorem idx3_lt {m1 a b c A : ℕ} (ha : a < A) (hb : b < m1) (hc : c < m1) : (a * m1 + b) * m1 + c < A * m1 * m1 := by
  have h0 : (a + 1) * m1 ≤ A * m1 := Nat.mul_le_mul_right m1 ha
  have h1 : a * m1 + b + 1 ≤ A * m1 := by nlinarith
  have h2 : (a * m1 + b + 1) * m1 ≤ A * m1 * m1 := Nat.mul_le_mul_right m1 h1
  nlinarith

theorem idx3_inj {m1 a b c a' b' c' : ℕ} (hb : b < m1) (hc : c < m1) (hb' : b' < m1) (hc' : c' < m1)
    (h : (a * m1 + b) * m1 + c = (a' * m1 + b') * m1 + c') : a = a' ∧ b = b' ∧ c = c' := by
  have hm : 0 < m1 := by omega
  have key : ∀ (X d : ℕ), d < m1 → (X * m1 + d) % m1 = d ∧ (X * m1 + d) / m1 = X := fun X d hd => by
    constructor
    · rw [Nat.mul_comm, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hd
    · rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hd, Nat.add_zero]
  obtain ⟨h1, h2⟩ := key (a * m1 + b) c hc
  obtain ⟨h1', h2'⟩ := key (a' * m1 + b') c' hc'
  have ec : c = c' := by rw [← h1, ← h1', h]
  have eX : a * m1 + b = a' * m1 + b' := by rw [← h2, ← h2', h]
  obtain ⟨g1, g2⟩ := key a b hb
  obtain ⟨g1', g2'⟩ := key a' b' hb'
  have eb : b = b' := by rw [← g1, ← g1', eX]
  have ea : a = a' := by rw [← g2, ← g2', eX]
  exact ⟨ea, eb, ec⟩

/-! ### the cache values and invariants -/

abbrev dxv (F : OpFam) (x : IVec) (l : ℕ) : IVec := dmul F.Dr[l]! x
abbrev ysv (F : OpFam) (x : IVec) (f k l : ℕ) : IVec := matvecM ((F.A1M[f]!)[k]!) (dxv F x l)
abbrev zsv (F : OpFam) (x : IVec) (f1 f2 j k l : ℕ) : IVec := matvecM ((F.A2M[f2]!)[j]!) (ysv F x f1 k l)

def CDX (F : OpFam) (x : IVec) (m1 : ℕ) (dx : Array (Option IVec)) : Prop :=
  dx.size = m1 ∧ ∀ l < m1, dx[l]! = none ∨ dx[l]! = some (dxv F x l)

def CYS (F : OpFam) (x : IVec) (m1 : ℕ) (ys : Array (Option IVec)) : Prop :=
  ys.size = 2 * m1 * m1 ∧ ∀ f < 2, ∀ k < m1, ∀ l < m1,
    ys[(f * m1 + k) * m1 + l]! = none ∨ ys[(f * m1 + k) * m1 + l]! = some (ysv F x f k l)

def CZS (F : OpFam) (x : IVec) (m1 f1 f2 : ℕ) (zs : Array (Option IVec)) : Prop :=
  zs.size = m1 * m1 * m1 ∧ ∀ j < m1, ∀ k < m1, ∀ l < m1,
    zs[(j * m1 + k) * m1 + l]! = none ∨ zs[(j * m1 + k) * m1 + l]! = some (zsv F x f1 f2 j k l)

theorem CDX_set {F : OpFam} {x : IVec} {m1 : ℕ} {dx : Array (Option IVec)} {l : ℕ} (h : CDX F x m1 dx) (hl : l < m1) :
    CDX F x m1 (dx.set! l (some (dxv F x l))) ∧ (dx.set! l (some (dxv F x l)))[l]! = some (dxv F x l) := by
  obtain ⟨hs, hv⟩ := h
  refine ⟨⟨by rw [Array.size_set!, hs], fun l' hl' => ?_⟩, ?_⟩
  · rw [getElem!_set!_of_lt _ _ (by omega) (by omega)]
    by_cases he : l = l'
    · rw [if_pos he]; subst he; right; rfl
    · rw [if_neg he]; exact hv l' hl'
  · rw [getElem!_set!_of_lt _ _ (by omega) (by omega), if_pos rfl]

theorem CDX_keep {F : OpFam} {x : IVec} {m1 : ℕ} {dx : Array (Option IVec)} {l : ℕ} (h : CDX F x m1 dx) (hl : l < m1)
    (hn : ¬ (dx[l]!.isNone = true)) : dx[l]! = some (dxv F x l) := by
  rcases h.2 l hl with h0 | h1
  · rw [h0] at hn; exact absurd rfl hn
  · exact h1

theorem CYS_set {F : OpFam} {x : IVec} {m1 : ℕ} {ys : Array (Option IVec)} {f k l : ℕ} (h : CYS F x m1 ys) (hf : f < 2)
    (hk : k < m1) (hl : l < m1) :
    CYS F x m1 (ys.set! ((f * m1 + k) * m1 + l) (some (ysv F x f k l))) ∧
      (ys.set! ((f * m1 + k) * m1 + l) (some (ysv F x f k l)))[(f * m1 + k) * m1 + l]! = some (ysv F x f k l) := by
  obtain ⟨hs, hv⟩ := h
  have hlt : (f * m1 + k) * m1 + l < ys.size := by rw [hs]; exact idx3_lt hf hk hl
  refine ⟨⟨by rw [Array.size_set!, hs], fun f' hf' k' hk' l' hl' => ?_⟩, ?_⟩
  · have hlt' : (f' * m1 + k') * m1 + l' < ys.size := by rw [hs]; exact idx3_lt hf' hk' hl'
    rw [getElem!_set!_of_lt _ _ hlt hlt']
    by_cases he : (f * m1 + k) * m1 + l = (f' * m1 + k') * m1 + l'
    · rw [if_pos he]
      obtain ⟨e1, e2, e3⟩ := idx3_inj hk hl hk' hl' he
      subst e1; subst e2; subst e3; right; rfl
    · rw [if_neg he]; exact hv f' hf' k' hk' l' hl'
  · rw [getElem!_set!_of_lt _ _ hlt hlt, if_pos rfl]

theorem CYS_keep {F : OpFam} {x : IVec} {m1 : ℕ} {ys : Array (Option IVec)} {f k l : ℕ} (h : CYS F x m1 ys) (hf : f < 2)
    (hk : k < m1) (hl : l < m1) (hn : ¬ (ys[(f * m1 + k) * m1 + l]!.isNone = true)) :
    ys[(f * m1 + k) * m1 + l]! = some (ysv F x f k l) := by
  rcases h.2 f hf k hk l hl with h0 | h1
  · rw [h0] at hn; exact absurd rfl hn
  · exact h1

theorem CZS_set {F : OpFam} {x : IVec} {m1 f1 f2 : ℕ} {zs : Array (Option IVec)} {j k l : ℕ} (h : CZS F x m1 f1 f2 zs)
    (hj : j < m1) (hk : k < m1) (hl : l < m1) :
    CZS F x m1 f1 f2 (zs.set! ((j * m1 + k) * m1 + l) (some (zsv F x f1 f2 j k l))) ∧
      (zs.set! ((j * m1 + k) * m1 + l) (some (zsv F x f1 f2 j k l)))[(j * m1 + k) * m1 + l]! = some (zsv F x f1 f2 j k l) := by
  obtain ⟨hs, hv⟩ := h
  have hlt : (j * m1 + k) * m1 + l < zs.size := by rw [hs]; exact idx3_lt hj hk hl
  refine ⟨⟨by rw [Array.size_set!, hs], fun j' hj' k' hk' l' hl' => ?_⟩, ?_⟩
  · have hlt' : (j' * m1 + k') * m1 + l' < zs.size := by rw [hs]; exact idx3_lt hj' hk' hl'
    rw [getElem!_set!_of_lt _ _ hlt hlt']
    by_cases he : (j * m1 + k) * m1 + l = (j' * m1 + k') * m1 + l'
    · rw [if_pos he]
      obtain ⟨e1, e2, e3⟩ := idx3_inj hk hl hk' hl' he
      subst e1; subst e2; subst e3; right; rfl
    · rw [if_neg he]; exact hv j' hj' k' hk' l' hl'
  · rw [getElem!_set!_of_lt _ _ hlt hlt, if_pos rfl]

theorem CZS_keep {F : OpFam} {x : IVec} {m1 f1 f2 : ℕ} {zs : Array (Option IVec)} {j k l : ℕ} (h : CZS F x m1 f1 f2 zs)
    (hj : j < m1) (hk : k < m1) (hl : l < m1) (hn : ¬ (zs[(j * m1 + k) * m1 + l]!.isNone = true)) :
    zs[(j * m1 + k) * m1 + l]! = some (zsv F x f1 f2 j k l) := by
  rcases h.2 j hj k hk l hl with h0 | h1
  · rw [h0] at hn; exact absurd rfl hn
  · exact h1

theorem CZS_empty (F : OpFam) (x : IVec) (m1 f1 f2 : ℕ) :
    CZS F x m1 f1 f2 (Array.replicate (m1 * m1 * m1) none) := by
  refine ⟨Array.size_replicate, fun j hj k hk l hl => Or.inl ?_⟩
  have hlt : (j * m1 + k) * m1 + l < m1 * m1 * m1 := idx3_lt hj hk hl
  rw [getElem!_pos _ _ (by simpa using hlt)]
  simp

/-! ### the summand and the accumulator -/

/-- the real summand of leibnizR -/
noncomputable def termR (F : OpFam) (f1 f2 nn i j k : ℕ) (dl dr : ℕ → ℕ → ℝ) (a1 a2 : ℕ → ℕ → ℕ → ℝ) (ξ : ℕ → ℝ) (r : ℕ) : ℝ :=
  ((fact nn / (fact i * fact j * fact k * fact (nn - i - j - k)) : ℕ) : ℝ) *
    (dl i r * csrRow ((F.A2M[f2]!)[j]!).indptr ((F.A2M[f2]!)[j]!).indices (a2 f2 j)
      (csrRow ((F.A1M[f1]!)[k]!).indptr ((F.A1M[f1]!)[k]!).indices (a1 f1 k) (fun s => dr (nn - i - j - k) s * ξ s)) r)

theorem leibnizR_eq (F : OpFam) (f1 f2 n : ℕ) (dl dr : ℕ → ℕ → ℝ) (a1 a2 : ℕ → ℕ → ℕ → ℝ) (ξ : ℕ → ℝ) :
    leibnizR F f1 f2 n dl dr a1 a2 ξ = fun r => ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 - i),
      ∑ k ∈ Finset.range (n + 1 - i - j), termR F f1 f2 n i j k dl dr a1 a2 ξ r := rfl

/-- the core's term of (i, j, k) encloses termR -/
theorem termV_mem {F : OpFam} {x : IVec} {n nh m : ℕ} {ξ : ℕ → ℝ} {dl dr : ℕ → ℕ → ℝ} {a1 a2 : ℕ → ℕ → ℕ → ℝ}
    (hx : x.Mem n ξ) (hE : OpEncl F m n nh dl dr a1 a2) {f1 f2 nn i j k : ℕ} (hf1 : f1 < 2) (hf2 : f2 < 2) (hi : i ≤ m)
    (hj : j ≤ m) (hk : k ≤ m) (hl : nn - i - j - k ≤ m) :
    (if (fact nn / (fact i * fact j * fact k * fact (nn - i - j - k)) == 1) = true then
        dmul F.Dl[i]! (zsv F x f1 f2 j k (nn - i - j - k))
      else IVec.smulN (fact nn / (fact i * fact j * fact k * fact (nn - i - j - k)))
        (dmul F.Dl[i]! (zsv F x f1 f2 j k (nn - i - j - k)))).Mem n (termR F f1 f2 nn i j k dl dr a1 a2 ξ) := by
  obtain ⟨hD, hA⟩ := hE
  have hdx := mem_dmul (hD (nn - i - j - k) hl).2 hx
  obtain ⟨h1M, _, h1nr, _, h1wf, _⟩ := hA f1 hf1 k hk
  obtain ⟨_, h2M, _, h2nr, _, h2wf⟩ := hA f2 hf2 j hj
  have hy := mem_matvecM h1M hdx (fun r hr => h1wf r (h1nr ▸ hr))
  rw [h1nr] at hy
  have hz := mem_matvecM h2M hy (fun r hr => h2wf r (h2nr ▸ hr))
  rw [h2nr] at hz
  have ht0 := mem_dmul (hD i hi).1 hz
  unfold termR
  split_ifs with hc
  · have hc' : fact nn / (fact i * fact j * fact k * fact (nn - i - j - k)) = 1 := beq_iff_eq.mp hc
    rw [hc', Nat.cast_one]
    have e : (fun r => (1 : ℝ) * (dl i r * csrRow ((F.A2M[f2]!)[j]!).indptr ((F.A2M[f2]!)[j]!).indices (a2 f2 j)
        (csrRow ((F.A1M[f1]!)[k]!).indptr ((F.A1M[f1]!)[k]!).indices (a1 f1 k) (fun s => dr (nn - i - j - k) s * ξ s)) r)) =
        fun r => dl i r * csrRow ((F.A2M[f2]!)[j]!).indptr ((F.A2M[f2]!)[j]!).indices (a2 f2 j)
          (csrRow ((F.A1M[f1]!)[k]!).indptr ((F.A1M[f1]!)[k]!).indices (a1 f1 k) (fun s => dr (nn - i - j - k) s * ξ s)) r := by
      funext r; rw [one_mul]
    rw [e]
    exact ht0
  · exact IVec.mem_smulN _ ht0

/-- the accumulator: empty with a zero sum, or an enclosure of the partial sum -/
def AccInv (n : ℕ) (acc : Option IVec) (S : ℕ → ℝ) : Prop :=
  (acc = none ∧ ∀ r, S r = 0) ∨ ∃ a, acc = some a ∧ a.Mem n S

theorem accInv_none (n : ℕ) : AccInv n none (fun _ => 0) := Or.inl ⟨rfl, fun _ => rfl⟩

theorem acc_step {n : ℕ} {acc : Option IVec} {S T : ℕ → ℝ} {term : IVec} (g : Option IVec → IVec)
    (hg0 : g none = term) (hg1 : ∀ a, g (some a) = a.add term) (hA : AccInv n acc S) (hT : term.Mem n T) :
    AccInv n (some (g acc)) (fun r => S r + T r) := by
  right
  refine ⟨g acc, rfl, ?_⟩
  rcases hA with ⟨h0, hS⟩ | ⟨a, ha, haS⟩
  · subst h0
    rw [hg0]
    have e : (fun r => S r + T r) = T := by funext r; rw [hS r, zero_add]
    rw [e]; exact hT
  · subst ha
    rw [hg1]
    exact IVec.mem_add haS hT

theorem accInv_some {n : ℕ} {acc : Option IVec} {S : ℕ → ℝ} (hA : AccInv n acc S) (hne : acc ≠ none) :
    ∃ a, acc = some a ∧ a.Mem n S := by
  rcases hA with ⟨h0, _⟩ | h
  · exact absurd h0 hne
  · exact h

/-! ### the largest order -/

theorem le_foldl_max_list (l : List ℕ) : ∀ (b : ℕ), b ≤ l.foldl max b ∧ ∀ a ∈ l, a ≤ l.foldl max b := by
  induction l with
  | nil => intro b; exact ⟨le_rfl, fun a ha => by simp at ha⟩
  | cons c l ih =>
    intro b
    obtain ⟨h1, h2⟩ := ih (max b c)
    simp only [List.foldl_cons]
    refine ⟨le_trans (le_max_left _ _) h1, fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact le_trans (le_max_right _ _) h1
    · exact h2 a ha'

theorem le_foldl_max (orders : Array ℕ) {o : ℕ} (ho : o < orders.size) : orders[o]! ≤ orders.foldl max 0 := by
  rw [← Array.foldl_toList]
  refine (le_foldl_max_list orders.toList 0).2 _ ?_
  rw [getElem!_pos orders o ho]
  exact Array.getElem_mem_toList ho

/-! ### invariant lemmas with a final property -/

theorem forIn_inv_arr_Q {α β : Type} [Inhabited α] (arr : Array α) (P : ℕ → β → Prop) (Q : β → Prop)
    (f : α → β → Id (ForInStep β)) (b : β) (h0 : P 0 b)
    (hs : ∀ q < arr.size, ∀ b, P q b → ∃ b', f arr[q]! b = pure (ForInStep.yield b') ∧ P (q + 1) b')
    (hQ : ∀ s, P arr.size s → Q s) : Q (Id.run (forIn arr b f)) :=
  hQ _ (forIn_inv_arr arr P f b h0 hs)

theorem forIn_inv_range_Q {β : Type} (n : ℕ) (P : ℕ → β → Prop) (Q : β → Prop) (f : ℕ → β → Id (ForInStep β)) (b : β)
    (h0 : P 0 b) (hs : ∀ q < n, ∀ b, P q b → ∃ b', f q b = pure (ForInStep.yield b') ∧ P (q + 1) b')
    (hQ : ∀ s, P n s → Q s) : Q (Id.run (forIn [:n] b f)) :=
  hQ _ (forIn_inv_range n P f b h0 hs)

end G2Num.CertSJ4.L5
