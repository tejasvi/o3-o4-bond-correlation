/-
G2Num.Ex: a small expression language with explicit sharing (`lett`), its real semantics, its interval semantics in the
dyadic intervals of G2Num.DI, and the soundness theorem that links them (proved once, by induction on the expression).

A certified enclosure "for all inputs in their intervals, the expression lies in [lo, hi]" is then one Boolean check,
evaluated by the kernel with `decide +kernel`, plus `Ex.checkIn_sound`. Variables are de Bruijn indices into the
environment; `lett v b` evaluates v once and binds it as variable 0 in b (so the cost is linear in the size of the DAG).
No mathematics of the paper is used here; this is library code for the certified-numerics backbone (S4-S7).
-/
import G2Num.DI

namespace G2Num

/-- expressions over ℝ with rational constants, the four operations, square root, powers and shared subterms -/
inductive Ex where
  | var (i : ℕ)
  | cst (n : ℤ) (d : ℕ)
  | add (a b : Ex)
  | sub (a b : Ex)
  | mul (a b : Ex)
  | neg (a : Ex)
  | inv (a : Ex)
  | sqrt (a : Ex)
  | sq (a : Ex)
  | pow (a : Ex) (n : ℕ)
  | lett (v b : Ex)
deriving Repr

/-- the i-th entry of a real environment (0 past the end) -/
def nthR : List ℝ → ℕ → ℝ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: l, n + 1 => nthR l n

/-- the i-th entry of an interval environment -/
def nthI : List DI → ℕ → Option DI
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: l, n + 1 => nthI l n

namespace Ex

/-- the real semantics (x⁻¹ and Real.sqrt are total: 0⁻¹ = 0, √x = 0 for x ≤ 0) -/
noncomputable def eval : List ℝ → Ex → ℝ
  | ρ, var i => nthR ρ i
  | _, cst n d => (n : ℝ) / (d : ℝ)
  | ρ, add a b => eval ρ a + eval ρ b
  | ρ, sub a b => eval ρ a - eval ρ b
  | ρ, mul a b => eval ρ a * eval ρ b
  | ρ, neg a => -eval ρ a
  | ρ, inv a => (eval ρ a)⁻¹
  | ρ, sqrt a => Real.sqrt (eval ρ a)
  | ρ, sq a => (eval ρ a) ^ 2
  | ρ, pow a n => (eval ρ a) ^ n
  | ρ, lett v b => eval (eval ρ v :: ρ) b

/-- the interval semantics at precision P (none: a reciprocal of an interval that contains 0, or a constant n/0) -/
def ieval (P : ℕ) : List DI → Ex → Option DI
  | σ, var i => nthI σ i
  | _, cst n d => if d = 0 then none else some (DI.ofFrac P n d)
  | σ, add a b => match ieval P σ a, ieval P σ b with
    | some x, some y => some (x.add y)
    | _, _ => none
  | σ, sub a b => match ieval P σ a, ieval P σ b with
    | some x, some y => some (x.sub y)
    | _, _ => none
  | σ, mul a b => match ieval P σ a, ieval P σ b with
    | some x, some y => some (x.mul P y)
    | _, _ => none
  | σ, neg a => match ieval P σ a with
    | some x => some x.neg
    | none => none
  | σ, inv a => match ieval P σ a with
    | some x => x.inv P
    | none => none
  | σ, sqrt a => match ieval P σ a with
    | some x => some (x.sqrt P)
    | none => none
  | σ, sq a => match ieval P σ a with
    | some x => some (x.sq P)
    | none => none
  | σ, pow a n => match ieval P σ a with
    | some x => some (x.pow P n)
    | none => none
  | σ, lett v b => match ieval P σ v with
    | some x => ieval P (x :: σ) b
    | none => none

end Ex

/-- environments in correspondence: every interval contains its real -/
def EnvOK (P : ℕ) (σ : List DI) (ρ : List ℝ) : Prop := List.Forall₂ (fun I x => DI.mem P I x) σ ρ

theorem nth_sound {P : ℕ} : ∀ (σ : List DI) (ρ : List ℝ) (i : ℕ) (I : DI),
    EnvOK P σ ρ → nthI σ i = some I → I.mem P (nthR ρ i)
  | [], _, _, _, _, h => by simp [nthI] at h
  | _ :: _, [], _, _, hF, _ => by cases hF
  | J :: σ, x :: ρ, 0, I, hF, h => by
    simp only [nthI, Option.some.injEq] at h
    subst h
    exact (List.forall₂_cons.mp hF).1
  | J :: σ, x :: ρ, i + 1, I, hF, h => by
    simp only [nthI] at h
    exact nth_sound σ ρ i I (List.forall₂_cons.mp hF).2 h

namespace Ex

theorem ieval_sound (P : ℕ) : ∀ (e : Ex) (σ : List DI) (ρ : List ℝ) (I : DI),
    EnvOK P σ ρ → e.ieval P σ = some I → I.mem P (e.eval ρ) := by
  intro e
  induction e with
  | var i =>
    intro σ ρ I hF h
    exact nth_sound σ ρ i I hF h
  | cst n d =>
    intro σ ρ I hF h
    simp only [ieval] at h
    split_ifs at h with hd
    simp only [Option.some.injEq] at h
    subst h
    exact DI.mem_ofFrac (Nat.pos_of_ne_zero hd)
  | add a b iha ihb =>
    intro σ ρ I hF h
    simp only [ieval] at h
    rcases ha : ieval P σ a with _ | x <;> rcases hb : ieval P σ b with _ | y <;>
      simp only [ha, hb, reduceCtorEq, Option.some.injEq] at h
    subst h
    exact DI.mem_add (iha σ ρ x hF ha) (ihb σ ρ y hF hb)
  | sub a b iha ihb =>
    intro σ ρ I hF h
    simp only [ieval] at h
    rcases ha : ieval P σ a with _ | x <;> rcases hb : ieval P σ b with _ | y <;>
      simp only [ha, hb, reduceCtorEq, Option.some.injEq] at h
    subst h
    exact DI.mem_sub (iha σ ρ x hF ha) (ihb σ ρ y hF hb)
  | mul a b iha ihb =>
    intro σ ρ I hF h
    simp only [ieval] at h
    rcases ha : ieval P σ a with _ | x <;> rcases hb : ieval P σ b with _ | y <;>
      simp only [ha, hb, reduceCtorEq, Option.some.injEq] at h
    subst h
    exact DI.mem_mul (iha σ ρ x hF ha) (ihb σ ρ y hF hb)
  | neg a iha =>
    intro σ ρ I hF h
    simp only [ieval] at h
    rcases ha : ieval P σ a with _ | x <;> simp only [ha, reduceCtorEq, Option.some.injEq] at h
    subst h
    exact DI.mem_neg (iha σ ρ x hF ha)
  | inv a iha =>
    intro σ ρ I hF h
    simp only [ieval] at h
    rcases ha : ieval P σ a with _ | x <;> simp only [ha, reduceCtorEq] at h
    exact DI.mem_inv (iha σ ρ x hF ha) h
  | sqrt a iha =>
    intro σ ρ I hF h
    simp only [ieval] at h
    rcases ha : ieval P σ a with _ | x <;> simp only [ha, reduceCtorEq, Option.some.injEq] at h
    subst h
    exact DI.mem_sqrt (iha σ ρ x hF ha)
  | sq a iha =>
    intro σ ρ I hF h
    simp only [ieval] at h
    rcases ha : ieval P σ a with _ | x <;> simp only [ha, reduceCtorEq, Option.some.injEq] at h
    subst h
    exact DI.mem_sq (iha σ ρ x hF ha)
  | pow a n iha =>
    intro σ ρ I hF h
    simp only [ieval] at h
    rcases ha : ieval P σ a with _ | x <;> simp only [ha, reduceCtorEq, Option.some.injEq] at h
    subst h
    exact DI.mem_pow (iha σ ρ x hF ha) n
  | lett v b ihv ihb =>
    intro σ ρ I hF h
    simp only [ieval] at h
    rcases hv : ieval P σ v with _ | x <;> simp only [hv, reduceCtorEq] at h
    exact ihb (x :: σ) (eval ρ v :: ρ) I (List.Forall₂.cons (ihv σ ρ x hF hv) hF) h

/-! ### Checks -/

/-- the Boolean check "the interval value of e lies in [ln/ld, hn/hd]" -/
def checkIn (P : ℕ) (σ : List DI) (e : Ex) (ln : ℤ) (ld : ℕ) (hn : ℤ) (hd : ℕ) : Bool :=
  match e.ieval P σ with
  | some I => I.geQ P ln ld && I.leQ P hn hd
  | none => false

/-- the Boolean check "the interval value of e is ≥ ln/ld" -/
def checkGe (P : ℕ) (σ : List DI) (e : Ex) (ln : ℤ) (ld : ℕ) : Bool :=
  match e.ieval P σ with
  | some I => I.geQ P ln ld
  | none => false

theorem checkIn_sound {P : ℕ} {σ : List DI} {ρ : List ℝ} {e : Ex} {ln hn : ℤ} {ld hd : ℕ}
    (hld : 0 < ld) (hhd : 0 < hd) (hF : EnvOK P σ ρ) (hc : checkIn P σ e ln ld hn hd = true) :
    (ln : ℝ) / ld ≤ e.eval ρ ∧ e.eval ρ ≤ (hn : ℝ) / hd := by
  unfold checkIn at hc
  rcases he : e.ieval P σ with _ | I <;> simp only [he, Bool.false_eq_true, Bool.and_eq_true] at hc
  have hm := ieval_sound P e σ ρ I hF he
  exact ⟨DI.geQ_sound hld hc.1 hm, DI.leQ_sound hhd hc.2 hm⟩

theorem checkGe_sound {P : ℕ} {σ : List DI} {ρ : List ℝ} {e : Ex} {ln : ℤ} {ld : ℕ}
    (hld : 0 < ld) (hF : EnvOK P σ ρ) (hc : checkGe P σ e ln ld = true) :
    (ln : ℝ) / ld ≤ e.eval ρ := by
  unfold checkGe at hc
  rcases he : e.ieval P σ with _ | I <;> simp only [he, Bool.false_eq_true] at hc
  exact DI.geQ_sound hld hc (ieval_sound P e σ ρ I hF he)

end Ex

/-! ### Input intervals from rational bounds -/

/-- the interval [floor(ln 2^P / ld), ceil(hn 2^P / hd)] -/
def DI.ofBounds (P : ℕ) (ln : ℤ) (ld : ℕ) (hn : ℤ) (hd : ℕ) : DI :=
  ⟨(DI.ofFrac P ln ld).lo, (DI.ofFrac P hn hd).hi⟩

theorem DI.mem_ofBounds {P : ℕ} {ln hn : ℤ} {ld hd : ℕ} {x : ℝ} (hld : 0 < ld) (hhd : 0 < hd)
    (h1 : (ln : ℝ) / ld ≤ x) (h2 : x ≤ (hn : ℝ) / hd) : (DI.ofBounds P ln ld hn hd).mem P x := by
  have hS := two_pow_pos P
  have a := DI.mem_ofFrac (P := P) (n := ln) hld
  have b := DI.mem_ofFrac (P := P) (n := hn) hhd
  unfold DI.mem at a b ⊢
  unfold DI.ofBounds
  exact ⟨le_trans a.1 (mul_le_mul_of_nonneg_right h1 (le_of_lt hS)),
    le_trans (mul_le_mul_of_nonneg_right h2 (le_of_lt hS)) b.2⟩

end G2Num
