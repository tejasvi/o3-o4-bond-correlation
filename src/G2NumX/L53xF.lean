/-
G2NumX.L53xF (kernel-only; L5.3 at N = 3, part F): the dense identity (the composed A2 A1 rows are the N = 3
replay inner sums; skipped labels and hubs carry exact zeros by parity and triangle) and the final assembly over
buildStruct3V L Lv P for L ≤ 63, Lv ≤ 2L, P ≤ 156 in a type-free form (P53), from which the two targets follow by
definitional unfolding: stmt_L53_struct3 (Lv = 2L, core 5c, P = 40) and stmt_L53V3_struct (Lv = L, PilotS3c,
P = 128). κ is the exact coefficient of each tuple: A1 tuples from class 0, A2 tuples from class n1.
-/
import G2NumX.L53xE

set_option autoImplicit false

noncomputable section

namespace G2Num.L53x

open G2Num.StripS (TupS admB)
open G2Num.StripS3 (StructL3 imul coef3)

/-! ### Replay-form coefficients -/

def A1c (a b2 c2 b c q : ℕ) : ℝ :=
  (-1 : ℝ) ^ (a + c + c2) * G2Num.L5.g3R b2 q b * G2Num.L5.g3R c2 q c * G2Num.Link.sixjR b2 c2 a c b q

def A2c (a1 b1 c2 a b2 p : ℕ) : ℝ :=
  (-1 : ℝ) ^ (a + b1) * G2Num.L5.g3R a1 p a * G2Num.L5.g3R b1 p b2 * G2Num.Link.sixjR a1 b1 c2 b2 a p

def T1r (Lv a b2 c2 b c : ℕ) (w : ℕ → ℝ) : ℝ := ∑ q ∈ Finset.range (Lv + 1), A1c a b2 c2 b c q * w q

def T2r (Lv a1 b1 c2 a b2 : ℕ) (w : ℕ → ℝ) : ℝ := ∑ p ∈ Finset.range (Lv + 1), A2c a1 b1 c2 a b2 p * w p

theorem c1_eq {L Lv a b2 c2 b c q : ℕ} (hL : L ≤ 63) (hLv : Lv ≤ 2 * L) (ha : a ≤ L) (hb2 : b2 ≤ 2 * L) (hc2 : c2 ≤ L)
    (hb : b ≤ L) (hc : c ≤ L) (hq : q ≤ Lv) :
    (if cond1 b2 c2 (b, c) q = true then c1 a b2 c2 (b, c) q else 0) = A1c a b2 c2 b c q := by
  unfold cond1 c1 cG A1c
  dsimp only
  by_cases h : (admB b2 b q && admB c c2 q) = true
  · rw [if_pos h, Vk3_canonKey b2 c2 a c b q ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, sgn_eq,
      g3R_eq, g3R_eq]
    rfl
  · rw [if_neg h]
    rw [Bool.and_eq_true, not_and_or] at h
    rcases h with h | h
    · rw [g3R_zero_xzy b2 q b h]; ring
    · rw [g3R_zero_zxy c2 q c h]; ring

theorem c2_eq {L Lv a1 b1 c2 a b2 p : ℕ} (hL : L ≤ 63) (hLv : Lv ≤ 2 * L) (ha1 : a1 ≤ L) (hb1 : b1 ≤ L) (hc2 : c2 ≤ L)
    (ha : a ≤ L) (hb2 : b2 ≤ 2 * L) (hp : p ≤ Lv) :
    (if cond2 a1 b1 (a, b2) p = true then c2f a1 b1 c2 (a, b2) p else 0) = A2c a1 b1 c2 a b2 p := by
  unfold cond2 c2f cG A2c
  dsimp only
  by_cases h : (admB a1 a p && admB b2 b1 p) = true
  · rw [if_pos h, Vk3_canonKey a1 b1 c2 b2 a p ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩, sgn_eq,
      g3R_eq, g3R_eq]
    rfl
  · rw [if_neg h]
    rw [Bool.and_eq_true, not_and_or] at h
    rcases h with h | h
    · rw [g3R_zero_xzy a1 p a h]; ring
    · rw [g3R_zero_zxy b1 p b2 h]; ring

theorem tv1_eq {L Lv a b2 c2 b c : ℕ} (hL : L ≤ 63) (hLv : Lv ≤ 2 * L) (ha : a ≤ L) (hb2 : b2 ≤ 2 * L) (hc2 : c2 ≤ L)
    (hb : b ≤ L) (hc : c ≤ L) (w : ℕ → ℝ) :
    TvG (xsL Lv) (cond1 b2 c2 (b, c)) (c1 a b2 c2 (b, c)) w = T1r Lv a b2 c2 b c w := by
  unfold TvG xsL T1r
  rw [G2S4a.L53.list_sum_range']
  apply Finset.sum_congr rfl
  intro q hq
  rw [Finset.mem_range] at hq
  rw [← c1_eq hL hLv ha hb2 hc2 hb hc (by omega : q ≤ Lv)]
  split_ifs <;> ring

theorem tv2_eq {L Lv a1 b1 c2 a b2 : ℕ} (hL : L ≤ 63) (hLv : Lv ≤ 2 * L) (ha1 : a1 ≤ L) (hb1 : b1 ≤ L) (hc2 : c2 ≤ L)
    (ha : a ≤ L) (hb2 : b2 ≤ 2 * L) (w : ℕ → ℝ) :
    TvG (xsL Lv) (cond2 a1 b1 (a, b2)) (c2f a1 b1 c2 (a, b2)) w = T2r Lv a1 b1 c2 a b2 w := by
  unfold TvG xsL T2r
  rw [G2S4a.L53.list_sum_range']
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.mem_range] at hp
  rw [← c2_eq hL hLv ha1 hb1 hc2 ha hb2 (by omega : p ≤ Lv)]
  split_ifs <;> ring

theorem mem_pairsL {L : ℕ} {pr : ℕ × ℕ} (h : pr ∈ G2S4a.L53.pairsL L) : pr.1 ≤ L ∧ pr.2 ≤ L := by
  unfold G2S4a.L53.pairsL at h
  simp only [List.mem_flatMap, List.mem_map, List.mem_range'_1] at h
  obtain ⟨t, ⟨_, ht⟩, h', ⟨_, hh⟩, rfl⟩ := h
  exact ⟨by omega, by omega⟩

theorem mem_pairs2L {L : ℕ} {pr : ℕ × ℕ} (h : pr ∈ G2S4a.L53.pairs2L L) : pr.1 ≤ L ∧ pr.2 ≤ 2 * L := by
  unfold G2S4a.L53.pairs2L at h
  simp only [List.mem_flatMap, List.mem_map, List.mem_range'_1] at h
  obtain ⟨t, ⟨_, ht⟩, h', ⟨_, hh⟩, rfl⟩ := h
  exact ⟨by omega, by omega⟩

/-- the A1 row of the hub (a, b2, c2) in replay form -/
def R1r (L Lv : ℕ) (sidx : Array ℕ) (a b2 c2 : ℕ) (wQ y : ℕ → ℝ) : ℝ :=
  ((G2S4a.L53.pairsL L).map fun pr => if admB a pr.1 pr.2 = true then
    T1r Lv a b2 c2 pr.1 pr.2 wQ * y sidx[(a * (L + 1) + pr.1) * (L + 1) + pr.2]! else 0).sum

theorem R1g_eq {L Lv : ℕ} (hL : L ≤ 63) (hLv : Lv ≤ 2 * L) (sidx : Array ℕ) {a b2 c2 : ℕ} (ha : a ≤ L)
    (hb2 : b2 ≤ 2 * L) (hc2 : c2 ≤ L) (wQ y : ℕ → ℝ) :
    R1g L Lv sidx (a, b2, c2) wQ y = R1r L Lv sidx a b2 c2 wQ y := by
  unfold R1g R1r
  congr 1
  apply List.map_congr_left
  intro pr hpr
  obtain ⟨b, c⟩ := pr
  obtain ⟨h1, h2⟩ := mem_pairsL hpr
  dsimp only
  rw [tv1_eq hL hLv ha hb2 hc2 h1 h2]
  rfl

theorem T2r_zero (Lv a1 b1 c2 a b2 : ℕ) (w : ℕ → ℝ) (hs : admB a1 b1 c2 = true) (hh : ¬admB a b2 c2 = true) :
    T2r Lv a1 b1 c2 a b2 w = 0 := by
  unfold T2r
  apply Finset.sum_eq_zero
  intro p _
  have h0 := coefA2_zero a1 b1 c2 a b2 p hs hh
  calc A2c a1 b1 c2 a b2 p * w p = (-1 : ℝ) ^ (a + b1) *
        (G2Num.L5.g3R a1 p a * G2Num.L5.g3R b1 p b2 * G2Num.Link.sixjR a1 b1 c2 b2 a p) * w p := by
        unfold A2c; ring
    _ = 0 := by rw [h0]; ring

/-- the replay kernel at the input state x for the output state (a1, b1, c2) -/
def Gr (L Lv a1 b1 c2 : ℕ) (wP wQ : ℕ → ℝ) (x : ℕ × ℕ × ℕ) : ℝ :=
  ∑ b2 ∈ Finset.range (2 * L + 1), T2r Lv a1 b1 c2 x.1 b2 wP * T1r Lv x.1 b2 c2 x.2.1 x.2.2 wQ

theorem replay_Gr (SL : StructL3) (Lv : ℕ) (wP wQ : ℕ → ℝ) (i j : ℕ) :
    G2Num.L5.replayInner3 SL Lv wP wQ i j =
      Gr SL.L Lv SL.ts[i]! SL.hs[i]! SL.bs[i]! wP wQ (SL.ts[j]!, SL.hs[j]!, SL.bs[j]!) := by
  unfold G2Num.L5.replayInner3 Gr T2r T1r A2c A1c
  apply Finset.sum_congr rfl
  intro b2 _
  rw [Finset.sum_mul_sum]

theorem sum_swap3 (n m : ℕ) (X : ℕ → ℕ → ℕ → ℝ) :
    ∑ b2 ∈ Finset.range m, ∑ b ∈ Finset.range n, ∑ c ∈ Finset.range n, X b2 b c =
      ∑ b ∈ Finset.range n, ∑ c ∈ Finset.range n, ∑ b2 ∈ Finset.range m, X b2 b c := by
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]

/-- ★ the dense identity: the composed dense rows are the replay kernels over the admissible triples -/
theorem dense3 (L Lv a1 b1 c2 : ℕ) (hs : admB a1 b1 c2 = true) (sidx : Array ℕ)
    (hsidx : ∀ t h b, t ≤ L → h ≤ L → b ≤ L → admB t h b = true →
      sidx[(t * (L + 1) + h) * (L + 1) + b]! = (G2S4a.L53.admTriples L).idxOf (t, h, b))
    (wP wQ y : ℕ → ℝ) :
    ((G2S4a.L53.pairs2L L).map fun pr => if admB pr.1 pr.2 c2 = true then
      T2r Lv a1 b1 c2 pr.1 pr.2 wP * R1r L Lv sidx pr.1 pr.2 c2 wQ y else 0).sum =
      ((G2S4a.L53.admTriples L).map fun x => Gr L Lv a1 b1 c2 wP wQ x * y ((G2S4a.L53.admTriples L).idxOf x)).sum := by
  have hL : ((G2S4a.L53.pairs2L L).map fun pr => if admB pr.1 pr.2 c2 = true then
      T2r Lv a1 b1 c2 pr.1 pr.2 wP * R1r L Lv sidx pr.1 pr.2 c2 wQ y else 0).sum =
      ∑ a ∈ Finset.range (L + 1), ∑ b2 ∈ Finset.range (2 * L + 1), ∑ b ∈ Finset.range (L + 1),
        ∑ c ∈ Finset.range (L + 1), (if admB a b c = true then
          T2r Lv a1 b1 c2 a b2 wP * (T1r Lv a b2 c2 b c wQ * y sidx[(a * (L + 1) + b) * (L + 1) + c]!) else 0) := by
    unfold G2S4a.L53.pairs2L
    simp only [G2S4a.L53.sum_flatMap, List.map_map, Function.comp_def, G2S4a.L53.list_sum_range']
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b2 _
    by_cases hh : admB a b2 c2 = true
    · rw [if_pos hh]
      unfold R1r G2S4a.L53.pairsL
      simp only [G2S4a.L53.sum_flatMap, List.map_map, Function.comp_def, G2S4a.L53.list_sum_range', Finset.mul_sum,
        mul_ite, mul_zero]
    · rw [if_neg hh, T2r_zero Lv a1 b1 c2 a b2 wP hs hh]
      simp
  have hR : ((G2S4a.L53.admTriples L).map fun x => Gr L Lv a1 b1 c2 wP wQ x * y ((G2S4a.L53.admTriples L).idxOf x)).sum =
      ∑ a ∈ Finset.range (L + 1), ∑ b ∈ Finset.range (L + 1), ∑ c ∈ Finset.range (L + 1),
        (if admB a b c = true then
          Gr L Lv a1 b1 c2 wP wQ (a, b, c) * y ((G2S4a.L53.admTriples L).idxOf (a, b, c)) else 0) := by
    unfold G2S4a.L53.admTriples
    simp only [G2S4a.L53.sum_flatMap, List.map_map, Function.comp_def, G2S4a.L53.sum_filter,
      G2S4a.L53.list_sum_range']
  rw [hL, hR]
  apply Finset.sum_congr rfl
  intro a ha
  rw [sum_swap3]
  apply Finset.sum_congr rfl
  intro b hb
  apply Finset.sum_congr rfl
  intro c hc
  rw [Finset.mem_range] at ha hb hc
  by_cases hadm : admB a b c = true
  · simp only [if_pos hadm]
    rw [hsidx a b c (by omega) (by omega) (by omega) hadm]
    unfold Gr
    dsimp only
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b2 _
    ring
  · simp only [if_neg hadm, Finset.sum_const_zero]

/-! ### Type-free forms of the targets' objects -/

/-- the exact action of a tuple factor (facAct of G2Num.L5 / G2Num.L5SV3 on tupOf T) -/
def rFac (T : TupS) (off : ℕ) (κ w y : ℕ → ℝ) (r : ℕ) : ℝ :=
  ((List.range' T.indptr[r]! (T.indptr[r + 1]! - T.indptr[r]!)).map fun e =>
    ((List.range' T.tptr[e]! (T.tptr[e + 1]! - T.tptr[e]!)).map fun q =>
      ((if T.gmul.size > 0 then T.gmul[q]! else 1 : ℕ) : ℝ) * κ (if T.cls.size > 0 then T.cls[q]! else off + q) *
        w T.lab[q]!).sum * y T.indices[e]!).sum

/-- TupWF of the targets on tupOf T -/
def rTupWF (T : TupS) (nr nc Lv : ℕ) : Prop :=
  T.nr = nr ∧ T.indptr.size = nr + 1 ∧ T.indptr[0]! = 0 ∧ (∀ r < nr, T.indptr[r]! ≤ T.indptr[r + 1]!) ∧
    T.indptr[nr]! = T.indices.size ∧ (∀ e < T.indices.size, T.indices[e]! < nc) ∧
    (∀ e < T.indices.size, T.tptr[e]! ≤ T.tptr[e + 1]!) ∧
    (∀ e < T.indices.size, ∀ q ∈ List.range' T.tptr[e]! (T.tptr[e + 1]! - T.tptr[e]!), T.lab[q]! ≤ Lv)

/-- ClassEncl of the targets on tupOf T and structOf3 SL, at scale 2^P -/
def rClassEncl (P : ℕ) (T : TupS) (SL : StructL3) (off : ℕ) (κ : ℕ → ℝ) : Prop :=
  ∀ e < T.indices.size, ∀ q ∈ List.range' T.tptr[e]! (T.tptr[e + 1]! - T.tptr[e]!),
    EnL P SL.k1 SL.k0 SL.kr SL.kn (if T.cls.size > 0 then T.cls[q]! else off + q)
      (κ (if T.cls.size > 0 then T.cls[q]! else off + q))

/-- the conclusion of L5.3 at N = 3 for the structure SL, labels ≤ Lv, scale 2^P -/
def P53 (L Lv P : ℕ) (SL : StructL3) : Prop :=
  SL.L = L ∧ rTupWF SL.t1 SL.nH SL.nS Lv ∧ rTupWF SL.t2 SL.nS SL.nH Lv ∧
    ∃ κ : ℕ → ℝ, rClassEncl P SL.t1 SL 0 κ ∧ rClassEncl P SL.t2 SL SL.n1 κ ∧
      ∀ (wP wQ y : ℕ → ℝ) (i : ℕ), i < SL.nS →
        rFac SL.t2 SL.n1 κ wP (rFac SL.t1 0 κ wQ y) i =
          ∑ j ∈ Finset.range SL.nS, G2Num.L5.replayInner3 SL Lv wP wQ i j * y j

theorem tupc_nil (off q : ℕ) : (if (#[] : Array ℕ).size > 0 then (#[] : Array ℕ)[q]! else off + q) = off + q :=
  if_neg (by simp)

theorem tupg_nil (q : ℕ) : (if (#[] : Array ℕ).size > 0 then (#[] : Array ℕ)[q]! else 1) = 1 :=
  if_neg (by simp)

theorem ent_lt {p i : Array ℕ} (hple : ∀ r < p.size, p[r]! ≤ i.size) {r : ℕ} (hr : r + 1 < p.size) {e : ℕ}
    (he : e ∈ List.range' p[r]! (p[r + 1]! - p[r]!)) : e < i.size := by
  rw [List.mem_range'_1] at he
  have := hple (r + 1) hr
  omega

theorem tup_lt {q i l : Array ℕ} (hszq : q.size = i.size + 1) (hqle : ∀ e < q.size, q[e]! ≤ l.size) {e : ℕ}
    (he : e < i.size) {j : ℕ} (hj : j ∈ List.range' q[e]! (q[e + 1]! - q[e]!)) : j < l.size := by
  rw [List.mem_range'_1] at hj
  have := hqle (e + 1) (by omega)
  omega

theorem rFac_view (T : TupS) (p i q l : Array ℕ) (hp : T.indptr = p) (hi : T.indices = i) (hq : T.tptr = q)
    (hl : T.lab = l) (hc : T.cls = #[]) (hg : T.gmul = #[]) (off : ℕ) (κ K w y : ℕ → ℝ) (r : ℕ)
    (hK : ∀ e ∈ List.range' p[r]! (p[r + 1]! - p[r]!), ∀ j ∈ List.range' q[e]! (q[e + 1]! - q[e]!), κ (off + j) = K j) :
    rFac T off κ w y r = rowV p i q l K w y r := by
  unfold rFac rowV entV
  rw [hp, hi, hq, hl, hc, hg]
  simp only [tupc_nil, tupg_nil, Nat.cast_one, one_mul]
  congr 1
  apply List.map_congr_left
  intro e he
  congr 2
  apply List.map_congr_left
  intro j hj
  rw [hK e he j hj]

/-- the class values: A1 tuples (classes < n1) and A2 tuples (classes n1 + j) -/
def kapJ (n1 : ℕ) (K1 K2 : ℕ → ℝ) (c : ℕ) : ℝ := if c < n1 then K1 c else K2 (c - n1)

theorem kapJ_lt {n1 : ℕ} (K1 K2 : ℕ → ℝ) {c : ℕ} (h : c < n1) : kapJ n1 K1 K2 c = K1 c := if_pos h

theorem kapJ_add (n1 : ℕ) (K1 K2 : ℕ → ℝ) (j : ℕ) : kapJ n1 K1 K2 (n1 + j) = K2 j := by
  unfold kapJ
  rw [if_neg (by omega), Nat.add_sub_cancel_left]

theorem range'_get {n i : ℕ} (hi : i < n) : (List.range' 0 n)[i]! = i := by
  rw [getElem!_pos (List.range' 0 n) i (by simp; omega), List.getElem_range']
  simp

theorem adm_get (L j : ℕ) (hj : j < (G2S4a.L53.admTriples L).length) :
    (G2S4a.L53.admTriples L)[j]! =
      ((G2S4a.L53.stLoop L).2.1[j]!, (G2S4a.L53.stLoop L).2.2.1[j]!, (G2S4a.L53.stLoop L).2.2.2[j]!) := by
  rw [← G2S4a.L53.buildStruct_ts L 0, ← G2S4a.L53.buildStruct_hs L 0, ← G2S4a.L53.buildStruct_bs L 0,
    G2S4a.L53.ts_get L 0 j hj, G2S4a.L53.hs_get L 0 j hj, G2S4a.L53.bs_get L 0 j hj, getElem!_pos _ j hj]

theorem st_adm (L i : ℕ) (hi : i < (G2S4a.L53.admTriples L).length) :
    admB (G2S4a.L53.stLoop L).2.1[i]! (G2S4a.L53.stLoop L).2.2.1[i]! (G2S4a.L53.stLoop L).2.2.2[i]! = true := by
  have hm : (G2S4a.L53.admTriples L)[i]! ∈ G2S4a.L53.admTriples L := by
    rw [getElem!_pos _ i hi]
    exact List.getElem_mem hi
  rw [adm_get L i hi] at hm
  exact (G2S4a.L53.admB_iff _ _ _).mpr ((G2S4a.L53.mem_admTriples L _ _ _).mp hm).2.2.2

/-! ### The final assembly -/

/-- ★ L5.3 at N = 3 for buildStruct3V L Lv P (L ≤ 63, Lv ≤ 2L, P ≤ 156) in type-free form -/
theorem main_raw (L Lv P : ℕ) (hL : L ≤ 63) (hLv : Lv ≤ 2 * L) (hP : P ≤ 156) :
    P53 L Lv P (G2Num.StripS3v.buildStruct3V L Lv P) := by
  have HA := a1_spec hL hLv hP
  rw [← A1of_eq] at HA
  unfold RI1s RIs at HA
  have HB := a2_spec hL hLv hP (A1of L Lv P).1 (A1of L Lv P).2.1 (A1of L Lv P).2.2.1 (A1of L Lv P).2.2.2.1
    (A1of L Lv P).2.2.2.2.1 (A1of L Lv P).2.2.2.2.2.2.2.2.size HA.ci (by rw [HA.sz1, Nat.zero_add])
    (by rw [HA.sz0, Nat.zero_add]) (by rw [HA.szr, Nat.zero_add]) (by rw [HA.szn, Nat.zero_add])
  rw [← A2of_eq] at HB
  unfold RI2s RIs at HB
  have et1 := bs3V_t1 L Lv P
  have et2p := bs3V_t2_indptr L Lv P
  have et2i := bs3V_t2_indices L Lv P
  have et2q := bs3V_t2_tptr L Lv P
  have et2l := bs3V_t2_lab L Lv P
  have ek1 := bs3V_k1 L Lv P
  have ek0 := bs3V_k0 L Lv P
  have ekr := bs3V_kr L Lv P
  have ekn := bs3V_kn L Lv P
  have en1 := bs3V_n1 L Lv P
  generalize A2of L Lv P = A2 at HB et2p et2i et2q et2l ek1 ek0 ekr ekn
  generalize A1of L Lv P = A1 at HA HB et1 en1
  obtain ⟨cm1, k11, k01, kr1, kn1, p1, i1, q1, l1⟩ := A1
  obtain ⟨cm2, k12, k02, kr2, kn2, p2, i2, q2, l2⟩ := A2
  dsimp only at HA HB et1 en1 et2p et2i et2q et2l ek1 ek0 ekr ekn
  obtain ⟨K1, hK1e, hK1r⟩ := HA.sem
  obtain ⟨K2, hK2e, hK2r⟩ := HB.sem
  have hnH : (G2S4a.L53.hubLoop L).2 = (G2S4a.L53.admHubs L).length := (G2S4a.L53.hubLoop_hi L).2.1
  have hnS : (G2S4a.L53.stLoop L).2.1.size = (G2S4a.L53.admTriples L).length := (G2S4a.L53.st_size L).1
  -- the A1 factor at every hub row
  have hz1 : ∀ (wQ y : ℕ → ℝ), ∀ r < (G2S4a.L53.admHubs L).length,
      rFac (G2Num.StripS3v.buildStruct3V L Lv P).t1 0 (kapJ l1.size K1 K2) wQ y r =
        R1g L Lv (G2S4a.L53.stLoop L).1 (G2S4a.L53.admHubs L)[r]! wQ y := by
    intro wQ y r hr
    have hr1 : r + 1 < p1.size := by rw [HA.szp]; omega
    rw [rFac_view _ p1 i1 q1 l1 (by rw [et1]) (by rw [et1]) (by rw [et1]) (by rw [et1]) (by rw [et1]) (by rw [et1]) 0
      (kapJ l1.size K1 K2) K1 wQ y r ?_]
    · exact hK1r r hr wQ y
    · intro e he j hj
      rw [Nat.zero_add]
      exact kapJ_lt K1 K2 (tup_lt HA.szq HA.qle (ent_lt HA.ple hr1 he) hj)
  -- the A2 factor at every state row
  have hz2 : ∀ (wP z : ℕ → ℝ), ∀ i < (G2S4a.L53.stLoop L).2.1.size,
      rFac (G2Num.StripS3v.buildStruct3V L Lv P).t2 l1.size (kapJ l1.size K1 K2) wP z i =
        R2g L Lv (G2S4a.L53.stLoop L).2.1 (G2S4a.L53.stLoop L).2.2.1 (G2S4a.L53.stLoop L).2.2.2
          (G2S4a.L53.hubLoop L).1 i wP z := by
    intro wP z i hi
    rw [rFac_view _ p2 i2 q2 l2 et2p et2i et2q et2l (bs3V_t2_cls L Lv P) (bs3V_t2_gmul L Lv P) l1.size
      (kapJ l1.size K1 K2) K2 wP z i (fun e _ j _ => kapJ_add l1.size K1 K2 j)]
    rw [hK2r i (by rw [List.length_range']; exact hi) wP z, range'_get hi]
  unfold P53
  refine ⟨bs3V_L L Lv P, ?_, ?_, kapJ l1.size K1 K2, ?_, ?_, ?_⟩
  · -- the A1 factor is well formed
    unfold rTupWF
    rw [et1, bs3V_nH, bs3V_nS]
    refine ⟨rfl, by rw [HA.szp, hnH], HA.p0, by rw [hnH]; exact HA.pmono, by rw [hnH]; exact HA.plast,
      fun e he => by rw [hnS]; exact HA.ind e he, HA.qmono, fun e he j hj => HA.lab j (tup_lt HA.szq HA.qle he hj)⟩
  · -- the A2 factor is well formed
    unfold rTupWF
    rw [bs3V_t2_nr, et2p, et2i, et2q, et2l, bs3V_nS, bs3V_nH]
    refine ⟨rfl, by rw [HB.szp, List.length_range'], HB.p0, fun r hr => HB.pmono r (by rw [List.length_range']; exact hr),
      by have h := HB.plast; rwa [List.length_range'] at h, fun e he => by rw [hnH]; exact HB.ind e he, HB.qmono,
      fun e he j hj => HB.lab j (tup_lt HB.szq HB.qle he hj)⟩
  · -- the limbs enclose κ at the A1 tuples
    unfold rClassEncl
    rw [et1, ek1, ek0, ekr, ekn]
    intro e he j hj
    rw [tupc_nil, Nat.zero_add]
    have hj' := tup_lt HA.szq HA.qle he hj
    rw [kapJ_lt K1 K2 hj']
    have h1 := hK1e j hj'
    rw [Nat.zero_add] at h1
    exact enL_pref HB.pk (by rw [HA.sz1]; omega) (by rw [HA.sz0]; omega) (by rw [HA.szr]; omega) (by rw [HA.szn]; omega) h1
  · -- the limbs enclose κ at the A2 tuples
    unfold rClassEncl
    rw [et2i, et2q, bs3V_t2_cls, ek1, ek0, ekr, ekn, en1]
    intro e he j hj
    rw [tupc_nil, kapJ_add]
    exact hK2e j (tup_lt HB.szq HB.qle he hj)
  · -- A2(wP) A1(wQ) is the replay inner sum
    intro wP wQ y i hi
    rw [bs3V_nS] at hi
    rw [en1, hz2 wP _ i hi, bs3V_nS]
    obtain ⟨hti, hhi, hbi⟩ := G2S4a.L53.st_bounds L i
    have hadm := st_adm L i (by rw [← hnS]; exact hi)
    have hR2 : R2g L Lv (G2S4a.L53.stLoop L).2.1 (G2S4a.L53.stLoop L).2.2.1 (G2S4a.L53.stLoop L).2.2.2
        (G2S4a.L53.hubLoop L).1 i wP (rFac (G2Num.StripS3v.buildStruct3V L Lv P).t1 0 (kapJ l1.size K1 K2) wQ y) =
        ((G2S4a.L53.pairs2L L).map fun pr => if admB pr.1 pr.2 (G2S4a.L53.stLoop L).2.2.2[i]! = true then
          T2r Lv (G2S4a.L53.stLoop L).2.1[i]! (G2S4a.L53.stLoop L).2.2.1[i]! (G2S4a.L53.stLoop L).2.2.2[i]! pr.1 pr.2 wP *
            R1r L Lv (G2S4a.L53.stLoop L).1 pr.1 pr.2 (G2S4a.L53.stLoop L).2.2.2[i]! wQ y else 0).sum := by
      unfold R2g
      congr 1
      apply List.map_congr_left
      intro pr hpr
      obtain ⟨a, b2⟩ := pr
      obtain ⟨ha, hb2⟩ := mem_pairs2L hpr
      dsimp only
      by_cases hh : admB a b2 (G2S4a.L53.stLoop L).2.2.2[i]! = true
      · rw [if_pos hh, if_pos hh, tv2_eq hL hLv hti hhi hbi ha hb2]
        congr 1
        obtain ⟨hr, hx⟩ := G2S4a.L53.hidx_spec L a b2 _ ((G2S4a.L53.mem_admHubs L _ _ _).mpr ⟨ha, hb2, hbi, hh⟩)
        unfold col2
        dsimp only
        rw [hz1 wQ y _ hr, hx, R1g_eq hL hLv _ ha hb2 hbi]
      · rw [if_neg hh, if_neg hh]
    rw [hR2, dense3 L Lv _ _ _ hadm (G2S4a.L53.stLoop L).1 (G2S4a.L53.sidx_idx L) wP wQ y, hnS,
      ← G2S4a.L53.sum_range_nodup (G2S4a.L53.admTriples L) (G2S4a.L53.nodup_admTriples L)
        (fun x j => Gr L Lv (G2S4a.L53.stLoop L).2.1[i]! (G2S4a.L53.stLoop L).2.2.1[i]!
          (G2S4a.L53.stLoop L).2.2.2[i]! wP wQ x * y j)]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [replay_Gr, bs3V_L, bs3V_ts, bs3V_hs, bs3V_bs, adm_get L j hj]

/-- ★ stmt_L53_struct3: L5.3 at N = 3 for buildStruct3 L P (core 5c types, P = 40, Lv = 2L) -/
theorem stmt_L53_struct3_holds : G2Num.L5.stmt_L53_struct3 := by
  intro L hL
  have h := main_raw L (2 * L) G2Num.PilotF5c.P hL le_rfl (by unfold G2Num.PilotF5c.P; omega)
  rw [← bs3_eq] at h
  exact h

/-- ★ stmt_L53V3_struct: L5.3 at N = 3 for buildStruct3V L L P (PilotS3c types, P = 128, Lv = L) -/
theorem stmt_L53V3_struct_holds : G2Num.L5SV3.stmt_L53V3_struct := by
  intro L hL
  exact main_raw L L G2Num.PilotS3c.P hL (by omega) (by unfold G2Num.PilotS3c.P; omega)

end G2Num.L53x
