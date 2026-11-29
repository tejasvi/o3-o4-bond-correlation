/- generated (mode n2s4c) from L5StmtsF.lean 676ff187 -/
/-
G2Num.SJ4.L5StmtsF (statements only; L5.2 and L5.3 for core 5c, model 4; rows in, written before any proof).
The core factors the shifted scaled family X~(t) = c⁵ e^{-κ t} MOp4 (J0 + t) as D(t) A2(t) A1(t) D(t) on the states of level L:
D(t)_s = √(c W_t c W_h c W_bb)(J0 + t) e^{-(3κ/10) t}; A1 (hubs × states) and A2 (states × hubs) are the tuple factors of the strip
structure with the 6j² classes and the label weights c W_l(J0 + t) e^{-(κ/5) t} (plain, cA = k) or c W_l r_l (J0 + t) e^{-(κ/5) t}
(inserted, cA = k'). L5.3: the two tuple factors of G2Num.StripS.buildStruct compose to replay sums (replayM4 without
its two √W factors). L5.2: the core's weight and diagonal families enclose the t-derivatives (orders ≤ 3) of these weights and of
D, at t = 0 (buildPT) and over the interval (buildBL); applyK encloses the multinomial (Leibniz) sum of the factor derivatives.
-/
import G2Num.L5StmtsS4c
import G2Num.SparseSoundS4cf
import G2Num.TransposeSoundS4c

noncomputable section

namespace G2Num.CertSJ4.L5

open G2S4a G2Kernel G2Num.PilotS4c

/-! ### L5.3: the strip structure -/

/-- the exact action of a tuple factor: row r ↦ Σ_e (Σ_q g_q κ_{c q} w_{lab q}) y_{col e} (the real entries of assembleF) -/
def facAct (T : Tup) (off : ℕ) (κ w y : ℕ → ℝ) (r : ℕ) : ℝ :=
  csrRow T.indptr T.indices (fun e => ((tupEnts T e).map (fun q => (tupG T q : ℝ) * κ (tupC T off q) * w T.lab[q]!)).sum) y r

/-- the class limbs of S enclose κ at every tuple of T (the class hypothesis of mem_assembleF) -/
def ClassEncl (T : Tup) (S : Struct) (off : ℕ) (κ : ℕ → ℝ) : Prop :=
  ∀ e < T.indices.size, ∀ q ∈ tupEnts T e,
    |κ (tupC T off q) * 2 ^ P - (clsCen S (tupC T off q) : ℝ)| ≤ (S.kr[tupC T off q]! : ℝ)

/-- a tuple factor is well formed: CSR shape (nr rows, columns < nc), tuple pointers, labels ≤ Lv -/
def TupWF (T : Tup) (nr nc Lv : ℕ) : Prop :=
  T.nr = nr ∧ T.indptr.size = nr + 1 ∧ T.indptr[0]! = 0 ∧ (∀ r < nr, T.indptr[r]! ≤ T.indptr[r + 1]!) ∧
    T.indptr[nr]! = T.indices.size ∧ (∀ e < T.indices.size, T.indices[e]! < nc) ∧
    (∀ e < T.indices.size, T.tptr[e]! ≤ T.tptr[e + 1]!) ∧ (∀ e < T.indices.size, ∀ q ∈ tupEnts T e, T.lab[q]! ≤ Lv)

/-- the replay inner sum (replayM4 without its two √W factors, Lv = 2L) between states i (output) and j (input) -/
def replayInner (SL : G2Num.StripS.StructL) (wA wB : ℕ → ℝ) (i j : ℕ) : ℝ :=
  ∑ g ∈ Finset.range (2 * SL.L + 1), ∑ a ∈ Finset.range (2 * SL.L + 1), ∑ b ∈ Finset.range (2 * SL.L + 1),
    (G2Num.Link.sixjSqR SL.ts[i]! SL.hs[i]! SL.bs[i]! b SL.bs[j]! g * wB b) *
      (G2Num.Link.sixjSqR SL.bs[j]! g SL.ts[i]! a SL.ts[j]! SL.hs[j]! * ((g : ℝ) + 1) * wA a)

/-- **L5.3**: for L ≤ 63 the two tuple factors of the strip structure are well formed, their classes enclose the exact 6j²
values, and A2(wB) A1(wA) is the replay inner sum for all label weights -/
def stmt_L53_struct : Prop :=
  ∀ L : ℕ, L ≤ 63 →
    let SL := G2Num.StripS.buildStruct L P
    SL.L = L ∧ TupWF (tupOf SL.t1) SL.nH SL.nS (2 * L) ∧ TupWF (tupOf SL.t2) SL.nS SL.nH (2 * L) ∧
    ∃ κ : ℕ → ℝ, ClassEncl (tupOf SL.t1) (structOf SL) 0 κ ∧ ClassEncl (tupOf SL.t2) (structOf SL) 0 κ ∧
      ∀ (wA wB y : ℕ → ℝ) (i : ℕ), i < SL.nS →
        facAct (tupOf SL.t2) 0 κ wB (facAct (tupOf SL.t1) 0 κ wA y) i =
          ∑ j ∈ Finset.range SL.nS, replayInner SL wA wB i j * y j

/-! ### L5.2: the weight and diagonal families -/

/-- the derivative polynomials of f = W e^{∫ρ}: f^{(k)} = f p_k(ρ, ρ', ρ''), k ≤ 3 (wfam's ps) -/
def pkR : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, _, _, _ => 1
  | 1, ρ, _, _ => ρ
  | 2, ρ, ρ1, _ => ρ * ρ + ρ1
  | _, ρ, ρ1, ρ2 => ρ * ρ * ρ + 3 * (ρ * ρ1) + ρ2

/-- r, r', r'', r''' by order (wfam's rd) -/
def rdR (r r1 r2 r3 : ℝ) : ℕ → ℝ
  | 0 => r
  | 1 => r1
  | 2 => r2
  | _ => r3

/-- the inserted derivative (f r)^{(k)} = f Σ_j C(k, j) p_j r^{(k-j)} (wfam's ins) -/
def insR (k : ℕ) (ρ ρ1 ρ2 r r1 r2 r3 : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * pkR j ρ ρ1 ρ2 * rdR r r1 r2 r3 (k - j)

/-- the plain and inserted weights c W_l(J0 + t) e^{-(κ/5) t}, c W_l r_l (J0 + t) e^{-(κ/5) t} -/
def wPl (J0 c kap : ℝ) (l : ℕ) (t : ℝ) : ℝ := c * W4 (J0 + t) l * Real.exp (-(kap / 5 * t))
def wIn (J0 c kap : ℝ) (l : ℕ) (t : ℝ) : ℝ := c * W4 (J0 + t) l * rate 4 l (J0 + t) * Real.exp (-(kap / 5 * t))

/-- the diagonal √(c W_t c W_h c W_bb)(J0 + t) e^{-(3κ/10) t} -/
def dDiag (J0 c kap : ℝ) (s : Fin 3 → ℕ) (t : ℝ) : ℝ :=
  Real.sqrt (c * W4 (J0 + t) (s 0) * (c * W4 (J0 + t) (s 1)) * (c * W4 (J0 + t) (s 2))) * Real.exp (-(3 * kap / 10 * t))

/-- **L5.2 (calculus)**: the t-derivatives of order ≤ 3 of the weights and of the diagonal, at every J0 + t > 0 -/
def stmt_L52_deriv : Prop :=
  ∀ (J0 c kap t : ℝ) (l k : ℕ), 0 < J0 + t → k ≤ 3 →
    iteratedDeriv k (wPl J0 c kap l) t =
      wPl J0 c kap l t * pkR k (rate 4 l (J0 + t) - kap / 5) (deriv (rate 4 l) (J0 + t)) (deriv (deriv (rate 4 l)) (J0 + t)) ∧
    iteratedDeriv k (wIn J0 c kap l) t =
      wPl J0 c kap l t * insR k (rate 4 l (J0 + t) - kap / 5) (deriv (rate 4 l) (J0 + t)) (deriv (deriv (rate 4 l)) (J0 + t))
        (rate 4 l (J0 + t)) (deriv (rate 4 l) (J0 + t)) (deriv (deriv (rate 4 l)) (J0 + t))
        (deriv (deriv (deriv (rate 4 l))) (J0 + t))

def stmt_L52_ddiag : Prop :=
  ∀ (J0 c kap t : ℝ) (s : Fin 3 → ℕ) (k : ℕ), 0 < J0 + t → 0 < c → k ≤ 3 →
    iteratedDeriv k (dDiag J0 c kap s) t =
      dDiag J0 c kap s t * pkR k ((rate 4 (s 0) (J0 + t) + rate 4 (s 1) (J0 + t) + rate 4 (s 2) (J0 + t)) / 2 - 3 * kap / 10)
        ((deriv (rate 4 (s 0)) (J0 + t) + deriv (rate 4 (s 1)) (J0 + t) + deriv (rate 4 (s 2)) (J0 + t)) / 2)
        ((deriv (deriv (rate 4 (s 0))) (J0 + t) + deriv (deriv (rate 4 (s 1))) (J0 + t) +
          deriv (deriv (rate 4 (s 2))) (J0 + t)) / 2)

/-- **L5.2 (intervals)**: wfam encloses W p_k(r - s, r', r'') and W insR, k ≤ 3 -/
def stmt_L52_wfam : Prop :=
  ∀ (W r r1 r2 r3 s : SI) (fW rR r1R r2R r3R sR : ℝ), W.Mem fW → r.Mem rR → r1.Mem r1R → r2.Mem r2R → r3.Mem r3R →
    s.Mem sR → ∀ k ≤ 3,
      ((wfam W r r1 r2 r3 s).1[k]!).Mem (fW * pkR k (rR - sR) r1R r2R) ∧
      ((wfam W r r1 r2 r3 s).2[k]!).Mem (fW * insR k (rR - sR) r1R r2R rR r1R r2R r3R)

/-! ### L5.2: applyK -/

/-- the insertion flags of a kind in the factor order of F (N = 4: no swap) -/
def kf1 (F : OpFam) (kd : Kind) : ℕ := if F.swap then kd.f2 else kd.f1
def kf2 (F : OpFam) (kd : Kind) : ℕ := if F.swap then kd.f1 else kd.f2

/-- the multinomial (Leibniz) sum of applyK for flags (f1, f2) and order n:
Σ_{i+j+k+l=n} n!/(i! j! k! l!) Dl_i · A2_{f2,j} (A1_{f1,k} (Dr_l ξ)), with the CSR shapes of F -/
def leibnizR (F : OpFam) (f1 f2 n : ℕ) (dl dr : ℕ → ℕ → ℝ) (a1 a2 : ℕ → ℕ → ℕ → ℝ) (ξ : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 - i), ∑ k ∈ Finset.range (n + 1 - i - j),
    ((fact n / (fact i * fact j * fact k * fact (n - i - j - k)) : ℕ) : ℝ) *
      (dl i r * csrRow ((F.A2M[f2]!)[j]!).indptr ((F.A2M[f2]!)[j]!).indices (a2 f2 j)
        (csrRow ((F.A1M[f1]!)[k]!).indptr ((F.A1M[f1]!)[k]!).indices (a1 f1 k) (fun s => dr (n - i - j - k) s * ξ s)) r)

/-- the factors of F enclose given real data up to order m (diagonals over n states, A1: nh × n, A2: n × nh) -/
def OpEncl (F : OpFam) (m n nh : ℕ) (dl dr : ℕ → ℕ → ℝ) (a1 a2 : ℕ → ℕ → ℕ → ℝ) : Prop :=
  (∀ i ≤ m, (F.Dl[i]!).Mem n (dl i) ∧ (F.Dr[i]!).Mem n (dr i)) ∧
  ∀ f < 2, ∀ k ≤ m, ((F.A1M[f]!)[k]!).MemM (a1 f k) ∧ ((F.A2M[f]!)[k]!).MemM (a2 f k) ∧
    ((F.A1M[f]!)[k]!).nr = nh ∧ ((F.A2M[f]!)[k]!).nr = n ∧
    (∀ r < nh, ∀ e ∈ rowEnts ((F.A1M[f]!)[k]!).indptr r,
      e < ((F.A1M[f]!)[k]!).indices.size ∧ ((F.A1M[f]!)[k]!).indices[e]! < n) ∧
    (∀ r < n, ∀ e ∈ rowEnts ((F.A2M[f]!)[k]!).indptr r,
      e < ((F.A2M[f]!)[k]!).indices.size ∧ ((F.A2M[f]!)[k]!).indices[e]! < nh)

/-- **L5.2 (applyK)**: with factor enclosures up to the largest order, applyK encloses the Leibniz sum of every kind and order -/
def stmt_L52_applyK : Prop :=
  ∀ (F : OpFam) (x : IVec) (kinds : Array Kind) (orders : Array Nat) (n nh : ℕ) (ξ : ℕ → ℝ) (dl dr : ℕ → ℕ → ℝ)
    (a1 a2 : ℕ → ℕ → ℕ → ℝ), x.Mem n ξ → OpEncl F (orders.foldl max 0) n nh dl dr a1 a2 →
    ∀ q < kinds.size, ∀ o < orders.size,
      (((applyK F x kinds orders).1[q]!)[o]!).Mem n
        (leibnizR F (kf1 F kinds[q]!) (kf2 F kinds[q]!) orders[o]! dl dr a1 a2 ξ)

end G2Num.CertSJ4.L5
