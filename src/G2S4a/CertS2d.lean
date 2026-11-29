/-
G2S4a.CertS2d (post-freeze; cert stage S2, part d;. The three Taylor columns l5Ts of lam5Frob enclose the
order-n Leibniz column sums of the S kind at the unit vector e_s, divided by n! (n ≤ 2): the column intervals (z_mem), the
diagonal scalars of Dr at s, the row slices of Dl, and the interval rules of G2Num.IVecSound5c (mem_add, mem_divN, mem_svP,
mem_dmul); leibniz_es expands leibnizR at e_s into the pair sums.
-/
import G2S4a.CertS2c

set_option autoImplicit false

noncomputable section

namespace G2S4a.Cert

open G2Num.PilotF5c

/-! ### slices and halves -/

theorem sliceV_mem {v : IVec} {m : ℕ} {x : ℕ → ℝ} (hv : v.Mem m x) {s : ℕ} (hs : s ≤ m) :
    (sliceV v s m).Mem (m - s) (fun i0 => x (s + i0)) := by
  obtain ⟨h1, h2, h3⟩ := hv
  refine ⟨?_, ?_, fun i0 hi0 => ?_⟩
  · unfold sliceV; dsimp only; rw [Array.size_extract_of_le (by omega)]
  · unfold sliceV; dsimp only; rw [Array.size_extract_of_le (by omega)]
  · unfold sliceV
    dsimp only
    have e1 : (v.lo.extract s m)[i0]! = v.lo[s + i0]! := by
      rw [getElem!_pos _ i0 (by rw [Array.size_extract_of_le (by omega)]; exact hi0),
        getElem!_pos _ (s + i0) (by omega), Array.getElem_extract]
    have e2 : (v.hi.extract s m)[i0]! = v.hi[s + i0]! := by
      rw [getElem!_pos _ i0 (by rw [Array.size_extract_of_le (by omega)]; exact hi0),
        getElem!_pos _ (s + i0) (by omega), Array.getElem_extract]
    rw [e1, e2]
    exact h3 (s + i0) (by omega)

theorem half_mem {lo hi : ℤ} {x : ℝ} (h1 : (lo : ℝ) ≤ x * 2 ^ P) (h2 : x * 2 ^ P ≤ (hi : ℝ)) :
    ((fdiv lo 2 : ℤ) : ℝ) ≤ (x / 2) * 2 ^ P ∧ (x / 2) * 2 ^ P ≤ ((cdiv hi 2 : ℤ) : ℝ) := by
  have a := fdiv_le lo 2 (by norm_num)
  have b := le_cdiv hi 2 (by norm_num)
  push_cast at a b
  constructor <;> linarith

/-! ### the Leibniz column at a unit vector -/

/-- the unit vector e_s -/
def es (s : ℕ) : ℕ → ℝ := fun j => if j = s then 1 else 0

theorem inner_es (T1 : Tup) (a1 d : ℕ → ℝ) (s g : ℕ) :
    ((rowEnts T1.indptr g).map (fun e => a1 e * (d T1.indices[e]! * es s T1.indices[e]!))).sum =
      d s * ((rowEnts T1.indptr g).map (fun e => if T1.indices[e]! = s then a1 e else 0)).sum := by
  rw [← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro e _
  unfold es
  split_ifs with h
  · rw [h]; ring
  · ring

theorem csr_es (T1 T2 : Tup) (a1 a2 : ℕ → ℝ) (d : ℕ → ℝ) (s r : ℕ) :
    csrRow T2.indptr T2.indices a2 (csrRow T1.indptr T1.indices a1 (fun s' => d s' * es s s')) r =
      d s * pairL T1 T2 s r a1 a2 := by
  unfold csrRow pairL
  rw [← List.sum_map_mul_left]
  congr 1
  apply List.map_congr_left
  intro e' _
  show a2 e' * ((rowEnts T1.indptr T2.indices[e']!).map
      (fun e => a1 e * (d T1.indices[e]! * es s T1.indices[e]!))).sum =
    d s * (a2 e' * ((rowEnts T1.indptr T2.indices[e']!).map (fun e => if T1.indices[e]! = s then a1 e else 0)).sum)
  rw [inner_es]
  ring

/-- the real Taylor columns (Leibniz/n! at e_s, written out for n ≤ 2) -/
def TcR (T1 T2 : Tup) (dl dr : ℕ → ℕ → ℝ) (a1 a2 : ℕ → ℕ → ℝ) (n s r : ℕ) : ℝ :=
  let P (j k : ℕ) := pairL T1 T2 s r (a1 k) (a2 j)
  if n = 0 then dl 0 r * (P 0 0 * dr 0 s)
  else if n = 1 then dl 1 r * (P 0 0 * dr 0 s) + dl 0 r * ((P 1 0 + P 0 1) * dr 0 s + P 0 0 * dr 1 s)
  else dl 2 r / 2 * (P 0 0 * dr 0 s) + dl 1 r * ((P 1 0 + P 0 1) * dr 0 s + P 0 0 * dr 1 s) +
    dl 0 r * ((P 2 0 / 2 + P 1 1 + P 0 2 / 2) * dr 0 s + (P 1 0 + P 0 1) * dr 1 s + P 0 0 * (dr 2 s / 2))

/-- ★ Leibniz sum of the point family at e_s, for the orders n ≤ 2, is n! TcR -/
theorem leibniz_es (PT : OpFam) (T1 T2 : Tup) (nS nH : ℕ) (hsh : PTShape PT T1 T2 nS nH) (dl dr : ℕ → ℕ → ℝ)
    (a1 a2 : ℕ → ℕ → ℕ → ℝ) (n : ℕ) (hn : n ≤ 2) (s r : ℕ) :
    G2Num.L5.leibnizR PT 0 0 n dl dr a1 a2 (es s) r =
      (G2Num.PilotF5c.fact n : ℝ) * TcR T1 T2 dl dr (a1 0) (a2 0) n s r := by
  have hp1 : ∀ k ≤ 2, ((PT.A1M[0]!)[k]!).indptr = T1.indptr ∧ ((PT.A1M[0]!)[k]!).indices = T1.indices := by
    intro k hk
    rw [hsh.m1 k hk, (toFacM_pat _).1, (toFacM_pat _).2.1]
    exact ⟨(hsh.p1 k hk).2.1, (hsh.p1 k hk).2.2⟩
  have hp2 : ∀ k ≤ 2, ((PT.A2M[0]!)[k]!).indptr = T2.indptr ∧ ((PT.A2M[0]!)[k]!).indices = T2.indices := by
    intro k hk
    rw [hsh.m2 k hk, (toFacM_pat _).1, (toFacM_pat _).2.1]
    exact ⟨(hsh.p2 k hk).2.1, (hsh.p2 k hk).2.2⟩
  have key : ∀ j ≤ 2, ∀ k ≤ 2, ∀ l : ℕ,
      csrRow ((PT.A2M[0]!)[j]!).indptr ((PT.A2M[0]!)[j]!).indices (a2 0 j)
        (csrRow ((PT.A1M[0]!)[k]!).indptr ((PT.A1M[0]!)[k]!).indices (a1 0 k) (fun s' => dr l s' * es s s')) r =
      dr l s * pairL T1 T2 s r (a1 0 k) (a2 0 j) := by
    intro j hj k hk l
    rw [(hp2 j hj).1, (hp2 j hj).2, (hp1 k hk).1, (hp1 k hk).2]
    exact csr_es T1 T2 (a1 0 k) (a2 0 j) (dr l) s r
  interval_cases n
  · unfold G2Num.L5.leibnizR TcR
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    simp (disch := norm_num) only [key]
    norm_num [G2Num.PilotF5c.fact]
    left
    ring
  · unfold G2Num.L5.leibnizR TcR
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    simp (disch := norm_num) only [key]
    norm_num [G2Num.PilotF5c.fact]
    ring
  · unfold G2Num.L5.leibnizR TcR
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    simp (disch := norm_num) only [key]
    norm_num [G2Num.PilotF5c.fact]
    ring

/-! ### the Taylor columns -/

theorem lit3_0 (a b c : IVec) : (#[a, b, c] : Array IVec)[0]! = a := rfl
theorem lit3_1 (a b c : IVec) : (#[a, b, c] : Array IVec)[1]! = b := rfl
theorem lit3_2 (a b c : IVec) : (#[a, b, c] : Array IVec)[2]! = c := rfl

theorem mem_congr {v : IVec} {n : ℕ} {x y : ℕ → ℝ} (h : v.Mem n x) (he : ∀ i < n, x i = y i) : v.Mem n y :=
  ⟨h.1, h.2.1, fun i hi => by rw [← he i hi]; exact h.2.2 i hi⟩

/-- ★ the Taylor column n ≤ 2 of lam5Frob at column s encloses TcR n s (s + i0) -/
theorem Ts_mem (cf : Cfg) (PT : OpFam) (T1 T2 : Tup) (hsh : PTShape PT T1 T2 cf.nS cf.nH)
    (hwf1 : ((PT.A1[0]!)[0]!).WF cf.nS) (hwf2 : ((PT.A2[0]!)[0]!).WF cf.nH) (hn1 : T1.nr = cf.nH) (hn2 : T2.nr = cf.nS)
    (a1 a2 : ℕ → ℕ → ℝ) (hM : ∀ k ≤ 2, ((PT.A1M[0]!)[k]!).MemM (a1 k) ∧ ((PT.A2M[0]!)[k]!).MemM (a2 k))
    (dl dr : ℕ → ℕ → ℝ) (hD : ∀ l ≤ 2, (PT.Dl[l]!).Mem cf.nS (dl l) ∧ (PT.Dr[l]!).Mem cf.nS (dr l))
    (s : ℕ) (hs : s < cf.nS) (n : ℕ) (hn : n ≤ 2) :
    (l5Ts cf PT s)[n]!.Mem (cf.nS - s) (fun i0 => TcR T1 T2 dl dr a1 a2 n s (s + i0)) := by
  have hz : ∀ q < 6, (l5z (l5za cf PT s) (cf.nS - s) q).Mem (cf.nS - s)
      (fun i0 => pairL T1 T2 s (s + i0) (a1 (l5JK[q]!).2) (a2 (l5JK[q]!).1)) := fun q hq =>
    z_mem cf PT T1 T2 hsh (Or.inr trivial) hwf1 hwf2 hn1 hn2 a1 a2 hM s hs q hq
  have z0 := hz 0 (by norm_num)
  have z1 := hz 1 (by norm_num)
  have z2 := hz 2 (by norm_num)
  have z3 := hz 3 (by norm_num)
  have z4 := hz 4 (by norm_num)
  have z5 := hz 5 (by norm_num)
  simp only [show l5JK[0]! = (0, 0) from rfl, show l5JK[1]! = (1, 0) from rfl, show l5JK[2]! = (0, 1) from rfl,
    show l5JK[3]! = (2, 0) from rfl, show l5JK[4]! = (1, 1) from rfl, show l5JK[5]! = (0, 2) from rfl] at z0 z1 z2 z3 z4 z5
  -- the diagonal scalars of Dr at s and the row slices of Dl
  have hds : ∀ l ≤ 2, (((PT.Dr[l]!).lo[s]! : ℤ) : ℝ) ≤ dr l s * 2 ^ P ∧ dr l s * 2 ^ P ≤ (((PT.Dr[l]!).hi[s]! : ℤ) : ℝ) :=
    fun l hl => (hD l hl).2.2.2 s hs
  have hsl : ∀ l ≤ 2, (sliceV PT.Dl[l]! s cf.nS).Mem (cf.nS - s) (fun i0 => dl l (s + i0)) :=
    fun l hl => sliceV_mem (hD l hl).1 hs.le
  have Y0 := z0
  have Y1 := IVec.mem_add z1 z2
  have Y2 := IVec.mem_add (IVec.mem_add (IVec.mem_divN 2 (by norm_num) z3) z4) (IVec.mem_divN 2 (by norm_num) z5)
  have W0 := mem_svP (s := ((PT.Dr[0]!).lo[s]!, (PT.Dr[0]!).hi[s]!)) Y0 (hds 0 (by norm_num)).1 (hds 0 (by norm_num)).2
  have W1 := IVec.mem_add (mem_svP (s := ((PT.Dr[0]!).lo[s]!, (PT.Dr[0]!).hi[s]!)) Y1 (hds 0 (by norm_num)).1 (hds 0 (by norm_num)).2)
    (mem_svP (s := ((PT.Dr[1]!).lo[s]!, (PT.Dr[1]!).hi[s]!)) Y0 (hds 1 (by norm_num)).1 (hds 1 (by norm_num)).2)
  have hh := half_mem (hds 2 (by norm_num)).1 (hds 2 (by norm_num)).2
  have W2 := IVec.mem_add (IVec.mem_add (mem_svP (s := ((PT.Dr[0]!).lo[s]!, (PT.Dr[0]!).hi[s]!)) Y2 (hds 0 (by norm_num)).1 (hds 0 (by norm_num)).2)
    (mem_svP (s := ((PT.Dr[1]!).lo[s]!, (PT.Dr[1]!).hi[s]!)) Y1 (hds 1 (by norm_num)).1 (hds 1 (by norm_num)).2)) (mem_svP Y0 (s := (fdiv (PT.Dr[2]!).lo[s]! 2,
      cdiv (PT.Dr[2]!).hi[s]! 2)) hh.1 hh.2)
  have T0 := mem_dmul (hsl 0 (by norm_num)) W0
  have T1' := IVec.mem_add (mem_dmul (hsl 1 (by norm_num)) W0) (mem_dmul (hsl 0 (by norm_num)) W1)
  have T2' := IVec.mem_add (IVec.mem_add (mem_dmul (IVec.mem_divN 2 (by norm_num) (hsl 2 (by norm_num))) W0)
    (mem_dmul (hsl 1 (by norm_num)) W1)) (mem_dmul (hsl 0 (by norm_num)) W2)
  interval_cases n
  · unfold l5Ts
    simp only [lit3_0]
    exact mem_congr T0 (fun i0 _ => by unfold TcR; simp)
  · unfold l5Ts
    simp only [lit3_1]
    exact mem_congr T1' (fun i0 _ => by unfold TcR; simp <;> ring)
  · unfold l5Ts
    simp only [lit3_2]
    exact mem_congr T2' (fun i0 _ => by unfold TcR; simp <;> ring)

end G2S4a.Cert
