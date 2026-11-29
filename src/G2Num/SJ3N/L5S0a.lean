/- G2Num.SJ3N.L5S0a (generated from G2Num.L5S0a; the small-J N = 3 copy, Lv = L, c+) -/
import G2Num.SJ3N.L5Fam1
import G2S4a.ZonalSum
import Mathlib

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3N.M

open G2S4a G2Kernel G2Num.PilotS3c G2Num.Link G2Num.L7 G2Num.CertSJ3N.L5

open G2Num.CertS3c

theorem get_range_map {α : Type} [Inhabited α] (F : ℕ → α) {n i : ℕ} (hi : i < n) :
    ((Array.range n).map F)[i]! = F i := by
  rw [getElem!_amap _ _ (by simp; omega), getElem!_pos (Array.range n) i (by simp; omega)]
  simp only [Array.getElem_range]

theorem get3_0 {α : Type} [Inhabited α] (a b c : α) : (#[a, b, c] : Array α)[0]! = a := rfl

theorem get3_1 {α : Type} [Inhabited α] (a b c : α) : (#[a, b, c] : Array α)[1]! = b := rfl

theorem get3_2 {α : Type} [Inhabited α] (a b c : α) : (#[a, b, c] : Array α)[2]! = c := rfl

theorem vec3_0 (a b c : ℕ) : (![a, b, c] : Fin 3 → ℕ) 0 = a := rfl

theorem vec3_1 (a b c : ℕ) : (![a, b, c] : Fin 3 → ℕ) 1 = b := rfl

theorem vec3_2 (a b c : ℕ) : (![a, b, c] : Fin 3 → ℕ) 2 = c := rfl

theorem bs_nS_ts (L P' : ℕ) : (G2Num.StripS.buildStruct L P').nS = (G2Num.StripS.buildStruct L P').ts.size := by
  simp only [G2Num.StripS.buildStruct, Id.run_bind, Id.run_pure, Id.run_map]

theorem B0of_size (iv : IvData) (cf : Cfg) :
    (G2Num.L5S3.B0ofS3 iv cf).W.size = cf.LV + 1 ∧ (G2Num.L5S3.B0ofS3 iv cf).r.size = cf.LV + 1 ∧ (G2Num.L5S3.B0ofS3 iv cf).r1.size = cf.LV + 1 ∧
      (G2Num.L5S3.B0ofS3 iv cf).r2.size = cf.LV + 1 ∧ (G2Num.L5S3.B0ofS3 iv cf).r3.size = cf.LV + 1 := by
  unfold G2Num.L5S3.B0ofS3; rw [besselTab_eq]; simp

def StLabels (L : ℕ) : Prop :=
  ∀ i < nAdm L, (G2Num.StripS.buildStruct L 0).ts[i]! ≤ L ∧ (G2Num.StripS.buildStruct L 0).hs[i]! ≤ L ∧
    (G2Num.StripS.buildStruct L 0).bs[i]! ≤ L

theorem labels_of_enum (hE : stmt_stRep_isEnum) (L : ℕ) : StLabels L := by
  intro i hi
  have h := ((hE L).2 (stRep L ⟨i, hi⟩)).mpr ⟨⟨i, hi⟩, rfl⟩
  rw [admBox, Finset.mem_filter] at h
  have hb := h.1
  unfold box at hb
  rw [Fintype.mem_piFinset] at hb
  have h0 := Finset.mem_range.mp (hb 0)
  have h1 := Finset.mem_range.mp (hb 1)
  have h2 := Finset.mem_range.mp (hb 2)
  simp only [stRep, vec3_0, vec3_1, vec3_2] at h0 h1 h2
  exact ⟨by omega, by omega, by omega⟩

theorem mem_sqrt' {a : SI} {x : ℝ} (ha : a.Mem x) : (SI.sqrt a).Mem (Real.sqrt x) := by
  rcases le_or_gt 0 x with hx | hx
  · exact SI.mem_sqrt ha hx
  · rw [Real.sqrt_eq_zero'.mpr hx.le]
    obtain ⟨h1, _⟩ := ha
    have hQ : (0 : ℝ) < 2 ^ Q := by positivity
    have hlo : a.lo ≤ 0 := by
      have : (a.lo : ℝ) < 0 := lt_of_le_of_lt h1 (mul_neg_of_neg_of_pos hx hQ)
      exact_mod_cast this.le
    unfold SI.sqrt
    constructor
    · show (((isqrtN ((max a.lo 0).toNat * SQ.toNat) : ℕ) : ℤ) : ℝ) ≤ 0 * 2 ^ Q
      rw [max_eq_right hlo]
      simp [isqrtN]
    · show 0 * 2 ^ Q ≤ (((ceilSqrt ((max a.hi 0).toNat * SQ.toNat) : ℕ) : ℤ) : ℝ)
      rw [zero_mul]
      generalize ceilSqrt ((max a.hi 0).toNat * SQ.toNat) = m
      positivity

def dsPT (st : States) (B0 : BTab) (kap : SI) (s : ℕ) : Array SI :=
  let s3 := (SI.smulN 3 kap).divN 10
  let t := st.t[s]!
  let h := st.h[s]!
  let b := st.b[s]!
  let D0 := SI.sqrt (B0.W[t]! * B0.W[h]! * B0.W[b]!)
  let a := (B0.r[t]! + B0.r[h]! + B0.r[b]!).divN 2 - s3
  let a1 := (B0.r1[t]! + B0.r1[h]! + B0.r1[b]!).divN 2
  #[D0, D0 * a, D0 * (a * a + a1)]

theorem buildPT_Dr (cf : Cfg) (S : Struct) (st : States) (B0 : BTab) (kap linv : SI) (swap : Bool) :
    (buildPT cf S st B0 kap linv swap).Dr =
      (Array.range 3).map (fun i => ivecOfSI (((Array.range st.t.size).map (dsPT st B0 kap)).map (fun d => d[i]!))) := rfl

theorem buildPT_Dl (cf : Cfg) (S : Struct) (st : States) (B0 : BTab) (kap linv : SI) (swap : Bool) :
    (buildPT cf S st B0 kap linv swap).Dl =
      (Array.range 3).map (fun i => ivecOfSI (((Array.range st.t.size).map (dsPT st B0 kap)).map (fun d => d[i]! * linv))) :=
  rfl

theorem mem_divN2 {a : SI} {x : ℝ} (ha : a.Mem x) : (a.divN 2).Mem (x / 2) := by
  have h := SI.mem_divN 2 (by norm_num) ha
  rwa [show ((2 : ℤ) : ℝ) = 2 by norm_num] at h

theorem B0sOf_W (iv : IvData) (l : ℕ) (hl : l ≤ (cfOf iv).LV) :
    ((B0sOf iv).W[l]!) = (B0Of iv).W[l]! * cwOf iv := by
  have hsz : l < (B0Of iv).W.size := by
    have := (B0of_size iv (cfOf iv)).1
    unfold B0Of; omega
  show ((B0Of iv).W.map (fun x => x * cwOf iv))[l]! = _
  rw [getElem!_amap _ _ hsz]

end G2Num.CertSJ3N.M
