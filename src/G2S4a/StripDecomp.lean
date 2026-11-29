/-
G2S4a.StripDecomp: every pair of distinct edges of P_3 × P_n that the proof of Theorem 6.4 treats by Lemma 6.3
(`regularPair`: not the two vertical edges of one column, no vertical edge of an end column) is a valid pair d in one
of the two orders (tex l.1766-1772: "Let e lie to the left of f, with m ≥ 0 free transfer steps between them").
-/
import G2S4a.ModesC

noncomputable section

namespace G2S4a

open G2Kernel

/-- the horizontal type of a row -/
def rowType (τ : Fin 3) : EType := ![EType.t, EType.h, EType.bb] τ
/-- the vertical type of a column position (0: top–middle, 1: middle–bottom) -/
def verType (u : Fin 2) : EType := ![EType.a, EType.b] u

theorem edgeAt_rowType (n : ℕ) (τ : Fin 3) (c : ℕ) (hc : c < n) :
    edgeAt n (rowType τ) c hc = horE n τ ⟨c, hc⟩ := by
  fin_cases τ <;> rfl

theorem edgeAt_verType (n : ℕ) (u : Fin 2) (c : ℕ) (hc : c < n) :
    edgeAt n (verType u) c hc = verE n u ⟨c, hc⟩ := by
  fin_cases u <;> rfl

theorem rowType_isHor (τ : Fin 3) : (rowType τ).isHor = true := by fin_cases τ <;> rfl
theorem verType_isHor (u : Fin 2) : (verType u).isHor = false := by fin_cases u <;> rfl

theorem edgeAt_congr (n : ℕ) (ty : EType) {c c' : ℕ} (h : c = c') (hc : c < n) (hc' : c' < n) :
    edgeAt n ty c hc = edgeAt n ty c' hc' := by subst h; rfl

/-- a descriptor of an edge: its type and its cut (horizontal) or column (vertical) -/
theorem edge_desc {n : ℕ} {e : Sym2 (Fin 3 × Fin n)} (he : e ∈ (strip n).edgeSet) :
    ∃ (ty : EType) (c : ℕ) (hc : c < n), e = edgeAt n ty c hc ∧ (ty.isHor = true → c + 1 < n) := by
  rcases strip_edge_cases he with ⟨p, hp, rfl⟩ | ⟨q, rfl⟩
  · have hp' : p.2.val + 1 < n := by simpa [horSet] using hp
    refine ⟨rowType p.1, p.2.val, p.2.isLt, ?_, fun _ => hp'⟩
    rw [edgeAt_rowType]
  · refine ⟨verType q.1, q.2.val, q.2.isLt, ?_, fun h => absurd h (by simp [verType_isHor])⟩
    rw [edgeAt_verType]

theorem edgeAt_ver_endVertical {n : ℕ} (ty : EType) (hty : ty.isHor = false) (c : ℕ) (hc : c < n)
    (hend : ¬ endVertical n (edgeAt n ty c hc)) : c ≠ 0 ∧ c + 1 ≠ n := by
  constructor
  · intro h0
    apply hend
    refine ⟨⟨c, hc⟩, Or.inl h0, ?_⟩
    cases ty <;> simp_all [edgeAt, EType.isHor, verE_zero, verE_one]
  · intro h1
    apply hend
    refine ⟨⟨c, hc⟩, Or.inr h1, ?_⟩
    cases ty <;> simp_all [edgeAt, EType.isHor, verE_zero, verE_one]

/-- the decomposition from descriptors, when the first edge lies to the left -/
theorem decomp_of_desc (n : ℕ) (ty ty' : EType) (c c' : ℕ) (hc : c < n) (hc' : c' < n)
    (hv : ty.isHor = false → 1 ≤ c) (hc'2 : c' ≤ n - 2)
    (hord : c + pos ty' (n - 2 - c') + 2 ≤ n) :
    RegDecomp n (edgeAt n ty c hc) (edgeAt n ty' c' hc')
      ⟨ty, (if ty.isHor then c else c - 1), ty', n - 2 - c', n - 2 - c - pos ty' (n - 2 - c')⟩ := by
  have hpos : pos ty (if ty.isHor then c else c - 1) = c := by
    by_cases h : ty.isHor = true
    · simp [pos, h]
    · have h' : ty.isHor = false := by simpa using h
      have := hv h'
      simp only [pos, h', if_false, Bool.false_eq_true]
      omega
  have hncol : PairD.ncol ⟨ty, (if ty.isHor then c else c - 1), ty', n - 2 - c',
      n - 2 - c - pos ty' (n - 2 - c')⟩ = n := by
    unfold PairD.ncol
    simp only
    rw [hpos]
    omega
  refine ⟨hncol, ?_, ?_⟩
  · exact edgeAt_congr n ty hpos.symm hc _
  · show edgeAt n ty' c' hc' = edgeAt n ty' (n - 2 - (n - 2 - c')) _
    exact edgeAt_congr n ty' (by omega) hc' _

theorem pos_n2 (ty : EType) (n c : ℕ) : pos ty (n - 2 - c) = (n - 2 - c) + (if ty.isHor then 0 else 1) := by
  unfold pos; split_ifs <;> simp

/-- **every regular pair of distinct edges is a valid pair in one order** -/
theorem regular_decomp (n : ℕ) (hn : 3 ≤ n) (e f : Sym2 (Fin 3 × Fin n)) (he : e ∈ (strip n).edgeSet)
    (hf : f ∈ (strip n).edgeSet) (hef : e ≠ f) (hr : regularPair n e f) :
    ∃ d : PairD, d.valid ∧ (RegDecomp n e f d ∨ RegDecomp n f e d) := by
  obtain ⟨ty, c, hc, rfl, hch⟩ := edge_desc he
  obtain ⟨ty', c', hc', rfl, hch'⟩ := edge_desc hf
  obtain ⟨hsc, hend1, hend2⟩ := hr
  -- position facts
  have hv1 : ty.isHor = false → 1 ≤ c ∧ c + 2 ≤ n := by
    intro h; have := edgeAt_ver_endVertical ty h c hc hend1; omega
  have hv2 : ty'.isHor = false → 1 ≤ c' ∧ c' + 2 ≤ n := by
    intro h; have := edgeAt_ver_endVertical ty' h c' hc' hend2; omega
  have hb1 : c ≤ n - 2 := by
    by_cases h : ty.isHor = true
    · have := hch h; omega
    · have := hv1 (by simpa using h); omega
  have hb2 : c' ≤ n - 2 := by
    by_cases h : ty'.isHor = true
    · have := hch' h; omega
    · have := hv2 (by simpa using h); omega
  -- the order of the two edges
  by_cases hord : c + pos ty' (n - 2 - c') + 2 ≤ n
  · refine ⟨_, ?_, Or.inl (decomp_of_desc n ty ty' c c' hc hc' (fun h => (hv1 h).1) hb2 hord)⟩
    -- validity: m = 0 with equal horizontal types means equal edges
    rintro ⟨hm, hty, hh⟩
    simp only at hm hty hh
    subst hty
    rw [pos_n2, if_pos hh] at hm hord
    have hcc : c = c' := by omega
    subst hcc
    exact hef rfl
  · have hord' : c' + pos ty (n - 2 - c) + 2 ≤ n := by
      rw [pos_n2] at hord ⊢
      by_cases h1 : ty.isHor = true <;> by_cases h2 : ty'.isHor = true
      · simp only [h1, h2, if_true] at hord ⊢; omega
      · simp only [h1, h2, if_true, if_false, Bool.false_eq_true] at hord ⊢; omega
      · simp only [h1, h2, if_true, if_false, Bool.false_eq_true] at hord ⊢; omega
      · -- two vertical edges: different columns (otherwise the same column or the same edge)
        simp only [h1, h2, if_false, Bool.false_eq_true] at hord ⊢
        have hne : c ≠ c' := by
          intro hcc
          subst hcc
          have h1' : ty.isHor = false := by simpa using h1
          have h2' : ty'.isHor = false := by simpa using h2
          cases ty <;> cases ty' <;> simp_all [EType.isHor]
          all_goals
            apply hsc
            refine ⟨⟨c, hc⟩, ?_⟩
            simp [edgeAt, verE_zero, verE_one]
        omega
    refine ⟨_, ?_, Or.inr (decomp_of_desc n ty' ty c' c hc' hc (fun h => (hv2 h).1) hb1 hord')⟩
    rintro ⟨hm, hty, hh⟩
    simp only at hm hty hh
    subst hty
    rw [pos_n2, if_pos hh] at hm hord'
    have hcc : c = c' := by omega
    subst hcc
    exact hef rfl

end G2S4a
