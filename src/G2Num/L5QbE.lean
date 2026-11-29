/-
G2Num.L5QbE (kernel-only; L5.4 for core 5c, model 4, Qb and RQb, part E): the finite admissible sums of the core as triple sums.
s01Of_eq: at model 4 the core's triple loop returns (Σ_{t,h,b ≤ ME} [admB ∧ max > L] b2, Σ [..] umul rw b2), with b2 and rw the
core's upper products (b2C, rwC on the arrays kuC, WuC, rbuC).
-/
import G2Num.L5QbD

namespace G2Num.L5

open G2Num.PilotF5c

def kuC (cf : Cfg) (ks : Array SI) : Array Int := (Array.range (cf.ME + 1)).map (fun l => ks[l]!.hi)
def WuC (cf : Cfg) (ks : Array SI) : Array Int :=
  (Array.range (cf.ME + 1)).map (fun (l : Nat) => (SI.smulN ((l + 1 : Nat) : Int) ks[l]!).hi)
def rbuC (cf : Cfg) (Jl : SI) : Array Int := (Array.range (cf.ME + 1)).map (fun (l : Nat) => (SI.ofInt (l : Int) / Jl + SI.one).hi)
def b2C (cf : Cfg) (ks : Array SI) (t h b : ℕ) : ℤ :=
  umul (umul (umul (umul (WuC cf ks)[t]! (WuC cf ks)[h]!) (WuC cf ks)[b]!) (umul (kuC cf ks)[t]! (kuC cf ks)[t]!))
    (umul (kuC cf ks)[b]! (kuC cf ks)[b]!)
def rwC (cf : Cfg) (Jl : SI) (t h b : ℕ) : ℤ :=
  umul (rbuC cf Jl)[t]! (rbuC cf Jl)[t]! + umul (rbuC cf Jl)[h]! (rbuC cf Jl)[h]! + umul (rbuC cf Jl)[b]! (rbuC cf Jl)[b]!
def condC (cf : Cfg) (t h b : ℕ) : Bool := admB t h b && decide (max (max t h) b > cf.LL)

theorem ite_yield2 (c : Prop) [Decidable c] (a b : ℤ × ℤ) :
    (if c then (pure (ForInStep.yield a) : Id (ForInStep (ℤ × ℤ))) else pure (ForInStep.yield b)) =
      pure (ForInStep.yield (if c then a else b)) := by
  split <;> rfl

theorem foldl_ite_pair (L : List ℕ) (c : ℕ → Bool) (x y : ℕ → ℤ) : ∀ r : ℤ × ℤ,
    L.foldl (fun r b => if c b = true then (r.1 + x b, r.2 + y b) else (r.1, r.2)) r =
      (r.1 + (L.map (fun b => if c b = true then x b else 0)).sum, r.2 + (L.map (fun b => if c b = true then y b else 0)).sum) := by
  induction L with
  | nil => intro r; simp
  | cons b L ih =>
    intro r
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih]
    by_cases hc : c b = true
    · simp only [hc, if_true]; ext <;> simp <;> ring
    · simp only [hc, Bool.false_eq_true, if_false]; ext <;> simp

theorem foldl_add_pair (L : List ℕ) (x y : ℕ → ℤ) : ∀ r : ℤ × ℤ,
    L.foldl (fun r h => (r.1 + x h, r.2 + y h)) r = (r.1 + (L.map x).sum, r.2 + (L.map y).sum) := by
  induction L with
  | nil => intro r; simp
  | cons h L ih =>
    intro r
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih]
    ext <;> simp <;> ring

theorem s01Of_eq (cf : Cfg) (ks : Array SI) (Jl : SI) : s01Of 4 cf ks Jl =
    (((List.range' 0 (cf.ME + 1)).map (fun t => ((List.range' 0 (cf.ME + 1)).map (fun h => ((List.range' 0 (cf.ME + 1)).map
        (fun b => if condC cf t h b = true then b2C cf ks t h b else 0)).sum)).sum)).sum,
      ((List.range' 0 (cf.ME + 1)).map (fun t => ((List.range' 0 (cf.ME + 1)).map (fun h => ((List.range' 0 (cf.ME + 1)).map
        (fun b => if condC cf t h b = true then umul (rwC cf Jl t h b) (b2C cf ks t h b) else 0)).sum)).sum)).sum) := by
  simp only [s01Of, Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, tsub_zero,
    add_tsub_cancel_right, Nat.div_one, show ((4 : ℕ) == 3) = false from rfl, Bool.false_eq_true, if_false, ite_yield2,
    List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, foldl_ite_pair, foldl_add_pair, zero_add]
  rfl

end G2Num.L5
