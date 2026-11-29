/-
G2NumX.PairsChk (core Lean only, no Mathlib;: the Bessel-pair checker pairsOkArr. At J = jn/2^je
(jn ≥ 0) and for every pair i of a (model 3, or i ≥ 1) it brackets the series of G2NumX.PairsSer at scale 2^640 by integer chains
built with the term ratio (lower ends rounded down, upper ends rounded up), stops at the first M whose ratio n²/rden M is < 1 and
whose geometric tail is ≤ 2^64 units, and compares the sums with the stored [a[2i], a[2i+1]] at scale 2^512. Nat/Int only; the
loop recurses structurally on its fuel. Soundness: G2NumX.PairsArr (pairsOkArr_spec).
-/

namespace G2Num.PairsB

/-- n! -/
def factN : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factN n

/-- the scale of the chains: 2^PP -/
def PP : Nat := 640

/-- ceiling division (for y > 0) -/
def cdivN (x y : Nat) : Nat := (x + y - 1) / y

/-- t_0 = t0num/t0den at J = n/2^je (model 3: (J/2)^i 2^(2i+1) (i+1)!/(2i+2)!; otherwise (J/2)^i/i!) -/
def t0num (model i n : Nat) : Nat := if model = 3 then n ^ i * 2 ^ (2 * i + 1) * factN (i + 1) else n ^ i

def t0den (model i je : Nat) : Nat :=
  if model = 3 then 2 ^ ((je + 1) * i) * factN (2 * i + 2) else 2 ^ ((je + 1) * i) * factN i

/-- t_(m+1)/t_m = n²/rden model i je m at J = n/2^je -/
def rden (model i je m : Nat) : Nat :=
  if model = 3 then 2 ^ (2 * je + 1) * ((m + 1) * (2 * i + 2 * m + 3)) else 2 ^ (2 * je + 2) * ((m + 1) * (i + m + 1))

/-- the chains from position m: lo = L_m, up = U_m, sl = Σ_(k<m) L_k, su = Σ_(k<m) U_k; at the first M with n² < rden M and
U_M rden M ≤ (rden M - n²) 2^64 it returns (Σ_(k<M) L_k, Σ_(k<M) U_k, ⌈U_M rden M/(rden M - n²)⌉) -/
def serLoop (model i n je : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → Option (Nat × Nat × Nat)
  | 0, _, _, _, _, _ => none
  | fuel + 1, m, lo, up, sl, su =>
    if n * n < rden model i je m ∧ up * rden model i je m ≤ (rden model i je m - n * n) * 2 ^ 64 then
      some (sl, su, cdivN (up * rden model i je m) (rden model i je m - n * n))
    else
      serLoop model i n je fuel (m + 1) (lo * (n * n) / rden model i je m) (cdivN (up * (n * n)) (rden model i je m))
        (sl + lo) (su + up)

/-- the fuel of the chains -/
def FUEL : Nat := 4000

/-- pair i of a contains the series enclosure of the Bessel datum i at J = n/2^je -/
def entryOk (model : Nat) (a : Array Int) (n je i : Nat) : Bool :=
  match serLoop model i n je FUEL 0 (t0num model i n * 2 ^ PP / t0den model i je)
      (cdivN (t0num model i n * 2 ^ PP) (t0den model i je)) 0 0 with
  | none => false
  | some (sl, su, T) =>
    decide (a[2 * i]! * 2 ^ (PP - 512) ≤ (sl : Int)) && decide (((su + T : Nat) : Int) ≤ a[2 * i + 1]! * 2 ^ (PP - 512))

/-- ★ the checker: J = jn/2^je ≥ 0 and every pair i < a.size/2 with (model = 3 or 1 ≤ i) passes entryOk -/
def pairsOkArr (model : Nat) (a : Array Int) (jn : Int) (je : Nat) : Bool :=
  decide (0 ≤ jn) && (List.range (a.size / 2)).all fun i => !(model == 3 || decide (1 ≤ i)) || entryOk model a jn.toNat je i

/-- the dyadic numerators of J0 - h and J0 + h over 2^(j0Exp + hExp) -/
def jLoD (j0n j0e hn he : Nat) : Int := ((j0n * 2 ^ he : Nat) : Int) - ((hn * 2 ^ j0e : Nat) : Int)

def jHiD (j0n j0e hn he : Nat) : Int := ((j0n * 2 ^ he + hn * 2 ^ j0e : Nat) : Int)

end G2Num.PairsB
