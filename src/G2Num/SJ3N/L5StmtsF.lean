/- G2Num.SJ3N.L5StmtsF (generated from G2Num.L5StmtsF; the small-J N = 3 copy, Lv = L, c+) -/
import G2Num.SJ3N.CertStmts5c

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3N.L5

open G2S4a G2Kernel G2Num.PilotS3c

def facAct (T : Tup) (off : ℕ) (κ w y : ℕ → ℝ) (r : ℕ) : ℝ :=
  csrRow T.indptr T.indices (fun e => ((tupEnts T e).map (fun q => (tupG T q : ℝ) * κ (tupC T off q) * w T.lab[q]!)).sum) y r

def ClassEncl (T : Tup) (S : Struct) (off : ℕ) (κ : ℕ → ℝ) : Prop :=
  ∀ e < T.indices.size, ∀ q ∈ tupEnts T e,
    |κ (tupC T off q) * 2 ^ P - (clsCen S (tupC T off q) : ℝ)| ≤ (S.kr[tupC T off q]! : ℝ)

def TupWF (T : Tup) (nr nc Lv : ℕ) : Prop :=
  T.nr = nr ∧ T.indptr.size = nr + 1 ∧ T.indptr[0]! = 0 ∧ (∀ r < nr, T.indptr[r]! ≤ T.indptr[r + 1]!) ∧
    T.indptr[nr]! = T.indices.size ∧ (∀ e < T.indices.size, T.indices[e]! < nc) ∧
    (∀ e < T.indices.size, T.tptr[e]! ≤ T.tptr[e + 1]!) ∧ (∀ e < T.indices.size, ∀ q ∈ tupEnts T e, T.lab[q]! ≤ Lv)

def pkR : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, _, _, _ => 1
  | 1, ρ, _, _ => ρ
  | 2, ρ, ρ1, _ => ρ * ρ + ρ1
  | _, ρ, ρ1, ρ2 => ρ * ρ * ρ + 3 * (ρ * ρ1) + ρ2

def rdR (r r1 r2 r3 : ℝ) : ℕ → ℝ
  | 0 => r
  | 1 => r1
  | 2 => r2
  | _ => r3

def insR (k : ℕ) (ρ ρ1 ρ2 r r1 r2 r3 : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * pkR j ρ ρ1 ρ2 * rdR r r1 r2 r3 (k - j)

def stmt_L52_wfam : Prop :=
  ∀ (W r r1 r2 r3 s : SI) (fW rR r1R r2R r3R sR : ℝ), W.Mem fW → r.Mem rR → r1.Mem r1R → r2.Mem r2R → r3.Mem r3R →
    s.Mem sR → ∀ k ≤ 3,
      ((wfam W r r1 r2 r3 s).1[k]!).Mem (fW * pkR k (rR - sR) r1R r2R) ∧
      ((wfam W r r1 r2 r3 s).2[k]!).Mem (fW * insR k (rR - sR) r1R r2R rR r1R r2R r3R)

def kf1 (F : OpFam) (kd : Kind) : ℕ := if F.swap then kd.f2 else kd.f1

def kf2 (F : OpFam) (kd : Kind) : ℕ := if F.swap then kd.f1 else kd.f2

def leibnizR (F : OpFam) (f1 f2 n : ℕ) (dl dr : ℕ → ℕ → ℝ) (a1 a2 : ℕ → ℕ → ℕ → ℝ) (ξ : ℕ → ℝ) (r : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1 - i), ∑ k ∈ Finset.range (n + 1 - i - j),
    ((fact n / (fact i * fact j * fact k * fact (n - i - j - k)) : ℕ) : ℝ) *
      (dl i r * csrRow ((F.A2M[f2]!)[j]!).indptr ((F.A2M[f2]!)[j]!).indices (a2 f2 j)
        (csrRow ((F.A1M[f1]!)[k]!).indptr ((F.A1M[f1]!)[k]!).indices (a1 f1 k) (fun s => dr (n - i - j - k) s * ξ s)) r)

def OpEncl (F : OpFam) (m n nh : ℕ) (dl dr : ℕ → ℕ → ℝ) (a1 a2 : ℕ → ℕ → ℕ → ℝ) : Prop :=
  (∀ i ≤ m, (F.Dl[i]!).Mem n (dl i) ∧ (F.Dr[i]!).Mem n (dr i)) ∧
  ∀ f < 2, ∀ k ≤ m, ((F.A1M[f]!)[k]!).MemM (a1 f k) ∧ ((F.A2M[f]!)[k]!).MemM (a2 f k) ∧
    ((F.A1M[f]!)[k]!).nr = nh ∧ ((F.A2M[f]!)[k]!).nr = n ∧
    (∀ r < nh, ∀ e ∈ rowEnts ((F.A1M[f]!)[k]!).indptr r,
      e < ((F.A1M[f]!)[k]!).indices.size ∧ ((F.A1M[f]!)[k]!).indices[e]! < n) ∧
    (∀ r < n, ∀ e ∈ rowEnts ((F.A2M[f]!)[k]!).indptr r,
      e < ((F.A2M[f]!)[k]!).indices.size ∧ ((F.A2M[f]!)[k]!).indices[e]! < nh)

def stmt_L52_applyK : Prop :=
  ∀ (F : OpFam) (x : IVec) (kinds : Array Kind) (orders : Array Nat) (n nh : ℕ) (ξ : ℕ → ℝ) (dl dr : ℕ → ℕ → ℝ)
    (a1 a2 : ℕ → ℕ → ℕ → ℝ), x.Mem n ξ → OpEncl F (orders.foldl max 0) n nh dl dr a1 a2 →
    ∀ q < kinds.size, ∀ o < orders.size,
      (((applyK F x kinds orders).1[q]!)[o]!).Mem n
        (leibnizR F (kf1 F kinds[q]!) (kf2 F kinds[q]!) orders[o]! dl dr a1 a2 ξ)

end G2Num.CertSJ3N.L5
