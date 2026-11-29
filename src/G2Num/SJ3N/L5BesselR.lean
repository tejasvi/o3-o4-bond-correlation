/- G2Num.SJ3N.L5BesselR (generated from G2Num.L5BesselR; the small-J N = 3 copy, Lv = L, c+) -/
import G2Num.SJ3N.L5Bessel2
import G2S4a.ZonalSum

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3N.L5

open G2S4a G2Kernel G2Num.PilotS3c

theorem foldl_btab (K W R R1 R2 R3 : ℕ → SI) (L : List ℕ) (t : BTab) :
    List.foldl (fun b a => (⟨b.k.push (K a), b.W.push (W a), b.r.push (R a), b.r1.push (R1 a), b.r2.push (R2 a),
      b.r3.push (R3 a)⟩ : BTab)) t L = ⟨List.foldl (fun b a => b.push (K a)) t.k L, List.foldl (fun b a => b.push (W a)) t.W L,
      List.foldl (fun b a => b.push (R a)) t.r L, List.foldl (fun b a => b.push (R1 a)) t.r1 L,
      List.foldl (fun b a => b.push (R2 a)) t.r2 L, List.foldl (fun b a => b.push (R3 a)) t.r3 L⟩ := by
  induction L generalizing t with
  | nil => rfl
  | cons a L ih => exact ih _

def btX (jlo jhi : ℤ) : SI := SI.inv ⟨jlo, jhi⟩

def btNu (model a : ℕ) : ℕ := if model == 3 then a else a + 1

def btU (model : ℕ) (Il Ih : Array SI) (a : ℕ) : SI :=
  SI.hull (Il[btNu model a + 1]! / Il[btNu model a]!) (Ih[btNu model a + 1]! / Ih[btNu model a]!)

def btW (model : ℕ) (jlo jhi : ℤ) (Il Ih : Array SI) (a : ℕ) : SI :=
  SI.hull (Il[btNu model a + 1]! / Il[btNu model a]! / SI.pt jlo) (Ih[btNu model a + 1]! / Ih[btNu model a]! / SI.pt jhi)

def btC1 (model a : ℕ) : SI := SI.ofInt (if model == 3 then 2 * a + 2 else 2 * btNu model a + 1)

def btC2 (model a : ℕ) : SI := SI.ofInt (if model == 3 then 2 * a + 3 else 2 * btNu model a + 2)

def btU1 (model : ℕ) (jlo jhi : ℤ) (Il Ih : Array SI) (a : ℕ) : SI :=
  1 - btC1 model a * btW model jlo jhi Il Ih a - btU model Il Ih a * btU model Il Ih a

def btW1 (model : ℕ) (jlo jhi : ℤ) (Il Ih : Array SI) (a : ℕ) : SI :=
  (1 - btC2 model a * btW model jlo jhi Il Ih a - btU model Il Ih a * btU model Il Ih a) * btX jlo jhi

def btU2 (model : ℕ) (jlo jhi : ℤ) (Il Ih : Array SI) (a : ℕ) : SI :=
  -(btC1 model a * btW1 model jlo jhi Il Ih a) - (2 : SI) * btU model Il Ih a * btU1 model jlo jhi Il Ih a

def btW2 (model : ℕ) (jlo jhi : ℤ) (Il Ih : Array SI) (a : ℕ) : SI :=
  (btU2 model jlo jhi Il Ih a - (2 : SI) * btW1 model jlo jhi Il Ih a) * btX jlo jhi

def btU3 (model : ℕ) (jlo jhi : ℤ) (Il Ih : Array SI) (a : ℕ) : SI :=
  -(btC1 model a * btW2 model jlo jhi Il Ih a) - (2 : SI) * btU1 model jlo jhi Il Ih a * btU1 model jlo jhi Il Ih a -
    (2 : SI) * btU model Il Ih a * btU2 model jlo jhi Il Ih a

def btWc (model : ℕ) (jlo jhi : ℤ) (Il Ih : Array SI) (a : ℕ) : SI :=
  if model == 3 then btK model jlo jhi Il Ih a else SI.ofInt (a + 1) * btK model jlo jhi Il Ih a

def btR (model : ℕ) (jlo jhi : ℤ) (Il Ih : Array SI) (a : ℕ) : SI := SI.ofInt a * btX jlo jhi + btU model Il Ih a

def btR1 (model : ℕ) (jlo jhi : ℤ) (Il Ih : Array SI) (a : ℕ) : SI :=
  -(SI.ofInt a * btX jlo jhi * btX jlo jhi) + btU1 model jlo jhi Il Ih a

def btR2 (model : ℕ) (jlo jhi : ℤ) (Il Ih : Array SI) (a : ℕ) : SI :=
  (2 : SI) * SI.ofInt a * btX jlo jhi * btX jlo jhi * btX jlo jhi + btU2 model jlo jhi Il Ih a

def btR3 (model : ℕ) (jlo jhi : ℤ) (Il Ih : Array SI) (a : ℕ) : SI :=
  -((6 : SI) * SI.ofInt a * btX jlo jhi * btX jlo jhi * btX jlo jhi * btX jlo jhi) + btU3 model jlo jhi Il Ih a

theorem besselTab_eq (model : ℕ) (jlo jhi : ℤ) (Il Ih : Array SI) (nmax : ℕ) :
    besselTab model jlo jhi Il Ih nmax = ⟨(List.map (btK model jlo jhi Il Ih) (List.range' 0 (nmax + 1))).toArray,
      (List.map (btWc model jlo jhi Il Ih) (List.range' 0 (nmax + 1))).toArray,
      (List.map (btR model jlo jhi Il Ih) (List.range' 0 (nmax + 1))).toArray,
      (List.map (btR1 model jlo jhi Il Ih) (List.range' 0 (nmax + 1))).toArray,
      (List.map (btR2 model jlo jhi Il Ih) (List.range' 0 (nmax + 1))).toArray,
      (List.map (btR3 model jlo jhi Il Ih) (List.range' 0 (nmax + 1))).toArray⟩ := by
  simp only [besselTab, Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, tsub_zero,
    add_tsub_cancel_right, Nat.div_one, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, pure_bind]
  rw [foldl_btab]
  simp only [List.foldl_push_eq_append, List.append_toArray, List.nil_append] <;> rfl

theorem mem_hull_between' {A B : SI} {a b x : ℝ} (hA : A.Mem a) (hB : B.Mem b) (h1 : b ≤ x) (h2 : x ≤ a) :
    (SI.hull A B).Mem x := by
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  obtain ⟨_, a2⟩ := hA
  obtain ⟨b1, _⟩ := hB
  constructor
  · show ((min A.lo B.lo : ℤ) : ℝ) ≤ x * 2 ^ Q
    have : (min A.lo B.lo : ℝ) ≤ B.lo := min_le_right _ _
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right h1 hQ.le]
  · show x * 2 ^ Q ≤ ((max A.hi B.hi : ℤ) : ℝ)
    have : (A.hi : ℝ) ≤ max (A.hi : ℝ) B.hi := le_max_left _ _
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right h2 hQ.le]

theorem mem_one_SI : (1 : SI).Mem 1 := by
  have := SI.mem_ofInt 1; norm_num at this; exact this

theorem mem_two_SI : (2 : SI).Mem 2 := by
  have := SI.mem_ofInt 2; norm_num at this; exact this

theorem mem_six_SI : (6 : SI).Mem 6 := by
  have := SI.mem_ofInt 6; norm_num at this; exact this

end G2Num.CertSJ3N.L5
