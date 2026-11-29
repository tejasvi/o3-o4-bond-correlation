/-
G2Num.L5QbF (kernel-only; L5.4 for core 5c, model 4, Qb and RQb, part F): the finite part. umul bounds a product of nonnegative
upper bounds (umul_le'); the arrays kuC, WuC, rbuC read the upper ends of ks, (l+1) ks, l/J_lo + 1; admB is adm; the
admissible term outside the box at J is at most b2C/2^Q (cube_term_le) and at most rwC/2^Q times it with the rate weights; the cube
part of the boundary sum is at most s0/2^Q (and s1/2^Q).
-/
import G2Num.L5QbE
import G2S4a.TriMode

namespace G2Num.L5

open G2S4a G2Kernel G2Num.PilotF5c Finset

theorem umul_le' {a b : ℤ} {x y : ℝ} (hx : x ≤ (a : ℝ) / 2 ^ Q) (hy : y ≤ (b : ℝ) / 2 ^ Q) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) :
    x * y ≤ ((umul a b : ℤ) : ℝ) / 2 ^ Q := by
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  have h1 : x * y ≤ ((a : ℝ) / 2 ^ Q) * ((b : ℝ) / 2 ^ Q) := mul_le_mul hx hy hy0 (le_trans hx0 hx)
  have h2 : ((a : ℝ) / 2 ^ Q) * ((b : ℝ) / 2 ^ Q) ≤ ((umul a b : ℤ) : ℝ) / 2 ^ Q := by
    have := le_cdQ (a * b)
    unfold umul
    push_cast at this
    rw [div_mul_div_comm]
    calc (a : ℝ) * b / (2 ^ Q * 2 ^ Q) = ((a : ℝ) * b / 2 ^ Q) / 2 ^ Q := by rw [div_div]
      _ ≤ ((cdQ (a * b) : ℤ) : ℝ) / 2 ^ Q := div_le_div_of_nonneg_right this hQ.le
  exact le_trans h1 h2

theorem hi_ge_of_mem {A : SI} {x : ℝ} (h : A.Mem x) : x ≤ (A.hi : ℝ) / 2 ^ Q := le_hi_of_mem h

theorem kuC_get (cf : Cfg) (ks : Array SI) {l : ℕ} (hl : l ≤ cf.ME) : (kuC cf ks)[l]! = ks[l]!.hi := by
  unfold kuC
  rw [getElem!_amap _ _ (by simp; omega), getElem!_pos (Array.range (cf.ME + 1)) l (by simp; omega)]
  simp

theorem WuC_get (cf : Cfg) (ks : Array SI) {l : ℕ} (hl : l ≤ cf.ME) :
    (WuC cf ks)[l]! = (SI.smulN ((l + 1 : Nat) : Int) ks[l]!).hi := by
  unfold WuC
  rw [getElem!_amap _ _ (by simp; omega), getElem!_pos (Array.range (cf.ME + 1)) l (by simp; omega)]
  simp

theorem rbuC_get (cf : Cfg) (Jl : SI) {l : ℕ} (hl : l ≤ cf.ME) : (rbuC cf Jl)[l]! = (SI.ofInt (l : Int) / Jl + SI.one).hi := by
  unfold rbuC
  rw [getElem!_amap _ _ (by simp; omega), getElem!_pos (Array.range (cf.ME + 1)) l (by simp; omega)]
  simp

/-- the core's admissibility test is adm -/
theorem admB_iff (t h b : ℕ) : admB t h b = true ↔ adm t h b := by
  unfold admB adm
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Nat.even_iff]
  split_ifs with hge <;> omega

theorem mem_box_iff (L : ℕ) (s : Fin 3 → ℕ) : s ∈ G2S4a.box L ↔ s 0 ≤ L ∧ s 1 ≤ L ∧ s 2 ≤ L := by
  unfold G2S4a.box
  simp only [Fintype.mem_piFinset, Finset.mem_range]
  constructor
  · intro h; exact ⟨by have := h 0; omega, by have := h 1; omega, by have := h 2; omega⟩
  · intro h i; fin_cases i <;> simp <;> omega

/-- the boundary term W(J, s) = kS (k_t k_bb)² (t+1)(h+1)(bb+1) -/
noncomputable def Wterm (J : ℝ) (s : Fin 3 → ℕ) : ℝ :=
  kS 4 J s * (kConc 4 (s 0) J * kConc 4 (s 2) J) ^ 2 * (((s 0 : ℝ) + 1) * ((s 1 : ℝ) + 1) * ((s 2 : ℝ) + 1))

theorem Wterm_eq (J : ℝ) (s : Fin 3 → ℕ) : Wterm J s = K3R J (s 0) * K1R J (s 1) * K3R J (s 2) := by
  unfold Wterm K3R K1R kS
  rw [Fin.prod_univ_three]
  ring

theorem Wterm_nonneg {J : ℝ} (hJ : 0 ≤ J) (s : Fin 3 → ℕ) : 0 ≤ Wterm J s := by
  rw [Wterm_eq]
  exact mul_nonneg (mul_nonneg (K3R_nonneg hJ _) (K1R_nonneg hJ _)) (K3R_nonneg hJ _)

theorem Wterm_mono {J Jh : ℝ} (hJ : 0 ≤ J) (hJJ : J ≤ Jh) (s : Fin 3 → ℕ) : Wterm J s ≤ Wterm Jh s := by
  rw [Wterm_eq, Wterm_eq]
  have m : ∀ l, kConc 4 l J ≤ kConc 4 l Jh := fun l => kConc_mono (N := 4) (by norm_num) l hJ hJJ
  have n : ∀ l, 0 ≤ kConc 4 l J := fun l => kConc4_nonneg hJ l
  have m3 : ∀ l, K3R J l ≤ K3R Jh l := fun l => by
    unfold K3R
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (n l) (m l) 3) (by positivity)
  have m1 : ∀ l, K1R J l ≤ K1R Jh l := fun l => by
    unfold K1R
    exact mul_le_mul_of_nonneg_left (m l) (by positivity)
  have p3 : ∀ l, 0 ≤ K3R J l := fun l => K3R_nonneg hJ l
  have p1 : ∀ l, 0 ≤ K1R J l := fun l => K1R_nonneg hJ l
  exact mul_le_mul (mul_le_mul (m3 _) (m1 _) (p1 _) (le_trans (p3 _) (m3 _))) (m3 _) (p3 _)
    (mul_nonneg (le_trans (p3 _) (m3 _)) (le_trans (p1 _) (m1 _)))

/-- the core's b2 bounds the boundary term at J (t, h, b ≤ ME, ks ∋ k(Jh)) -/
theorem cube_term_le {cf : Cfg} {ks : Array SI} {J Jh : ℝ} (hJ : 0 ≤ J) (hJJ : J ≤ Jh)
    (hks : ∀ l ≤ cf.ME, (ks[l]!).Mem (kConc 4 l Jh)) {t h b : ℕ} (ht : t ≤ cf.ME) (hh : h ≤ cf.ME) (hb : b ≤ cf.ME) :
    Wterm J ![t, h, b] ≤ ((b2C cf ks t h b : ℤ) : ℝ) / 2 ^ Q := by
  have hJh : 0 ≤ Jh := le_trans hJ hJJ
  have hk : ∀ l ≤ cf.ME, kConc 4 l Jh ≤ ((kuC cf ks)[l]! : ℝ) / 2 ^ Q := fun l hl => by
    rw [kuC_get cf ks hl]; exact hi_ge_of_mem (hks l hl)
  have hW : ∀ l ≤ cf.ME, ((l : ℝ) + 1) * kConc 4 l Jh ≤ ((WuC cf ks)[l]! : ℝ) / 2 ^ Q := fun l hl => by
    rw [WuC_get cf ks hl]
    have := hi_ge_of_mem (SI.mem_smulN ((l + 1 : Nat) : Int) (hks l hl))
    push_cast at this
    exact this
  have n : ∀ l, 0 ≤ kConc 4 l Jh := fun l => kConc4_nonneg hJh l
  have nW : ∀ l : ℕ, 0 ≤ ((l : ℝ) + 1) * kConc 4 l Jh := fun l => mul_nonneg (by positivity) (n l)
  have p1 := umul_le' (hW t ht) (hW h hh) (nW t) (nW h)
  have p2 := umul_le' p1 (hW b hb) (mul_nonneg (nW t) (nW h)) (nW b)
  have p3 := umul_le' (hk t ht) (hk t ht) (n t) (n t)
  have p4 := umul_le' p2 p3 (mul_nonneg (mul_nonneg (nW t) (nW h)) (nW b)) (mul_nonneg (n t) (n t))
  have p5 := umul_le' (hk b hb) (hk b hb) (n b) (n b)
  have p6 := umul_le' p4 p5 (mul_nonneg (mul_nonneg (mul_nonneg (nW t) (nW h)) (nW b)) (mul_nonneg (n t) (n t)))
    (mul_nonneg (n b) (n b))
  have e : Wterm Jh ![t, h, b] = ((((t : ℝ) + 1) * kConc 4 t Jh) * (((h : ℝ) + 1) * kConc 4 h Jh) *
      (((b : ℝ) + 1) * kConc 4 b Jh)) * (kConc 4 t Jh * kConc 4 t Jh) * (kConc 4 b Jh * kConc 4 b Jh) := by
    rw [Wterm_eq]; unfold K3R K1R; simp; ring
  calc Wterm J ![t, h, b] ≤ Wterm Jh ![t, h, b] := Wterm_mono hJ hJJ _
    _ = _ := e
    _ ≤ _ := p6

end G2Num.L5
