/-
G2NumX.S3cTails (L5.4 op mode for the small-J N = 3 core, second part): the vertical tails at N = 3. With d_a = 2a + 1
(dConc_three) the comparison sequence (2a + 1) k_a(Ja) has the ratio m2 kr = (2A+3)/(2A+1) · Ja/(2A+2) beyond A (t_step3, from
N3RQb's k_ratio3), so ktail 3 J L and dktail 3 J L are at most the explicit sums over L < a ≤ A plus a geometric remainder
(ktail_le3, dktail_le3; G2NumX.S4cTails' geom_tail_le, tsum_tail_split, w_step). The core's tail and tail1 (truncConstsOp3's lets,
verbatim) and the S3c-typed fold and gtail enclosures follow, as in G2NumX.S4cTails.
-/
import G2NumX.S3cTrunc
import G2NumX.N3RQbF

set_option autoImplicit false
set_option exponentiation.threshold 1024

noncomputable section

namespace G2Num.L5S3

open G2S4a G2Kernel G2Num.PilotS3c

/-! ### the N = 3 vertical tails (real) -/

/-- t_{a+1} ≤ q t_a for a ≥ A, t_a = (2a + 1) k_a(Ja), q = (2A+3)/(2A+1) · Ja/(2A+2) -/
theorem t_step3 {A a : ℕ} {Ja : ℝ} (hJa : 0 < Ja) (hAa : A ≤ a) :
    (2 * ((a + 1 : ℕ) : ℝ) + 1) * kConc 3 (a + 1) Ja ≤ (L5.m2R3 A * L5.krR3 A Ja) * ((2 * (a : ℝ) + 1) * kConc 3 a Ja) := by
  have hk0 := kConc_pos (N := 3) (by norm_num) a hJa
  have hk1 := (kConc_pos (N := 3) (by norm_num) (a + 1) hJa).le
  have hA : (A : ℝ) ≤ a := by exact_mod_cast hAa
  have hm : 2 * ((a + 1 : ℕ) : ℝ) + 1 ≤ L5.m2R3 A * (2 * (a : ℝ) + 1) := by
    unfold L5.m2R3
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    push_cast; nlinarith
  have hm0 : 0 ≤ L5.m2R3 A := by unfold L5.m2R3; positivity
  calc (2 * ((a + 1 : ℕ) : ℝ) + 1) * kConc 3 (a + 1) Ja
      ≤ (L5.m2R3 A * (2 * (a : ℝ) + 1)) * (L5.krR3 A Ja * kConc 3 a Ja) :=
        mul_le_mul hm (L5.k_ratio3 hJa hAa) hk1 (mul_nonneg hm0 (by positivity))
    _ = _ := by ring

theorem ktail_le3 {J Ja : ℝ} (hJ : 0 < J) (hJJ : J ≤ Ja) (L A : ℕ) (hLA : L + 1 ≤ A) (hq1 : L5.m2R3 A * L5.krR3 A Ja < 1) :
    ktail 3 J L ≤ ∑ i ∈ Finset.range (A - L), (2 * ((L + 1 + i : ℕ) : ℝ) + 1) * kConc 3 (L + 1 + i) Ja +
      (2 * (A : ℝ) + 1) * kConc 3 A Ja * ((L5.m2R3 A * L5.krR3 A Ja) / (1 - L5.m2R3 A * L5.krR3 A Ja)) := by
  have hJa : 0 < Ja := lt_of_lt_of_le hJ hJJ
  have ht0 : ∀ a : ℕ, 0 ≤ (2 * (a : ℝ) + 1) * kConc 3 a Ja :=
    fun a => mul_nonneg (by positivity) (kConc_nonneg' (N := 3) (by norm_num) a hJa.le)
  have hts : Summable (fun a : ℕ => (2 * (a : ℝ) + 1) * kConc 3 a Ja) :=
    (summable_kConc_dConc (N := 3) (by norm_num) Ja).congr fun a => by
      rw [dConc_three, abs_of_nonneg (kConc_nonneg' (N := 3) (by norm_num) a hJa.le), mul_comm (kConc 3 a Ja)]
  have hle : ∀ a, (if a ∈ Finset.range (L + 1) then 0 else |kConc 3 a J| * dConc 3 a) ≤
      (if a ∈ Finset.range (L + 1) then 0 else (2 * (a : ℝ) + 1) * kConc 3 a Ja) := fun a => by
    split_ifs
    · exact le_rfl
    · rw [dConc_three, abs_of_nonneg (kConc_nonneg' (N := 3) (by norm_num) a hJ.le), mul_comm (kConc 3 a J)]
      exact mul_le_mul_of_nonneg_left (kConc_mono (N := 3) (by norm_num) a hJ.le hJJ) (by positivity)
  have hnn : ∀ a, 0 ≤ (if a ∈ Finset.range (L + 1) then 0 else |kConc 3 a J| * dConc 3 a) := fun a => by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (abs_nonneg _) (dConc_pos_S1 (N := 3) (by norm_num) a).le
  have hus : Summable (fun a => if a ∈ Finset.range (L + 1) then 0 else (2 * (a : ℝ) + 1) * kConc 3 a Ja) :=
    Summable.of_nonneg_of_le (fun a => by split_ifs; exacts [le_rfl, ht0 a])
      (fun a => by split_ifs; exacts [ht0 a, le_rfl]) hts
  have hgs := Summable.of_nonneg_of_le hnn hle hus
  have hq0 : 0 ≤ L5.m2R3 A * L5.krR3 A Ja := by
    unfold L5.m2R3 L5.krR3; exact mul_nonneg (by positivity) (div_nonneg hJa.le (by positivity))
  have hgeo := G2Num.L5S.geom_tail_le (f := fun a : ℕ => (2 * (a : ℝ) + 1) * kConc 3 a Ja) A ht0 hq0 hq1
    (fun a ha => t_step3 hJa ha)
  unfold ktail
  calc ∑' a, (if a ∈ Finset.range (L + 1) then 0 else |kConc 3 a J| * dConc 3 a)
      ≤ ∑' a, (if a ∈ Finset.range (L + 1) then 0 else (2 * (a : ℝ) + 1) * kConc 3 a Ja) :=
        Summable.tsum_le_tsum hle hgs hus
    _ = ∑ i ∈ Finset.range (A - L), (2 * ((L + 1 + i : ℕ) : ℝ) + 1) * kConc 3 (L + 1 + i) Ja +
          ∑' n, (2 * ((A + 1 + n : ℕ) : ℝ) + 1) * kConc 3 (A + 1 + n) Ja :=
        G2Num.L5S.tsum_tail_split (u := fun a : ℕ => (2 * (a : ℝ) + 1) * kConc 3 a Ja) hts ht0 L A hLA
    _ ≤ _ := add_le_add le_rfl hgeo

theorem dktail_le3 {J Ja Jl : ℝ} (hJl : 0 < Jl) (hJ1 : Jl ≤ J) (hJJ : J ≤ Ja) (L A : ℕ) (hLA : L + 1 ≤ A) {qr : ℝ}
    (hqr : qr = L5.m2R3 A * L5.krR3 A Ja * (((A : ℝ) + 1) / (A : ℝ))) (hq1 : qr < 1) :
    dktail 3 J L ≤ ∑ i ∈ Finset.range (A - L),
        (2 * ((L + 1 + i : ℕ) : ℝ) + 1) * kConc 3 (L + 1 + i) Ja * (((L + 1 + i : ℕ) : ℝ) / Jl + 1) +
      (2 * (A : ℝ) + 1) * kConc 3 A Ja * ((A : ℝ) / Jl + 1) * (qr / (1 - qr)) := by
  have hJ : 0 < J := lt_of_lt_of_le hJl hJ1
  have hJa : 0 < Ja := lt_of_lt_of_le hJ hJJ
  have hA1 : 1 ≤ A := by omega
  have hw0 : ∀ a : ℕ, 0 ≤ (a : ℝ) / Jl + 1 := fun a => by have := div_nonneg (Nat.cast_nonneg a) hJl.le; linarith
  have ht0 : ∀ a : ℕ, 0 ≤ (2 * (a : ℝ) + 1) * kConc 3 a Ja * ((a : ℝ) / Jl + 1) :=
    fun a => mul_nonneg (mul_nonneg (by positivity) (kConc_nonneg' (N := 3) (by norm_num) a hJa.le)) (hw0 a)
  have hts : Summable (fun a : ℕ => (2 * (a : ℝ) + 1) * kConc 3 a Ja * ((a : ℝ) / Jl + 1)) := by
    have h2 := summable_scale_kConc_dConc (N := 3) (by norm_num) 1 hJa.le
    refine Summable.of_nonneg_of_le ht0 (fun a => ?_) (h2.mul_left (1 / Jl + 1))
    rw [dConc_three]
    have hk := kConc_nonneg' (N := 3) (by norm_num) a hJa.le
    have h2a : (a : ℝ) + 1 ≤ (2 : ℝ) ^ (1 * a) := by
      rw [one_mul]; have h := (Nat.lt_two_pow_self : a < 2 ^ a); exact_mod_cast h
    have hw : (a : ℝ) / Jl + 1 ≤ (1 / Jl + 1) * ((a : ℝ) + 1) := by
      have : (a : ℝ) / Jl + 1 = (1 / Jl) * (a : ℝ) + 1 := by ring
      rw [this]; nlinarith [one_div_pos.mpr hJl, (Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
    calc (2 * (a : ℝ) + 1) * kConc 3 a Ja * ((a : ℝ) / Jl + 1)
        ≤ (2 * (a : ℝ) + 1) * kConc 3 a Ja * ((1 / Jl + 1) * ((a : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hw (mul_nonneg (by positivity) hk)
      _ = (1 / Jl + 1) * (((a : ℝ) + 1) * kConc 3 a Ja * (2 * (a : ℝ) + 1)) := by ring
      _ ≤ (1 / Jl + 1) * ((2 : ℝ) ^ (1 * a) * kConc 3 a Ja * (2 * (a : ℝ) + 1)) := by
          apply mul_le_mul_of_nonneg_left _ (add_pos (one_div_pos.mpr hJl) one_pos).le
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2a hk) (by positivity)
  have hle : ∀ a, (if a ∈ Finset.range (L + 1) then 0 else |deriv (kConc 3 a) J| * dConc 3 a) ≤
      (if a ∈ Finset.range (L + 1) then 0 else (2 * (a : ℝ) + 1) * kConc 3 a Ja * ((a : ℝ) / Jl + 1)) := fun a => by
    split_ifs
    · exact le_rfl
    · obtain ⟨d0, d1⟩ := deriv_kConc_bound (N := 3) (by norm_num) a hJ
      rw [dConc_three, abs_of_nonneg d0]
      have hk := kConc_nonneg' (N := 3) (by norm_num) a hJ.le
      have hkm := kConc_mono (N := 3) (by norm_num) a hJ.le hJJ
      have hw : (a : ℝ) / J + 1 ≤ (a : ℝ) / Jl + 1 := by
        have := div_le_div_of_nonneg_left (Nat.cast_nonneg a : (0 : ℝ) ≤ a) hJl hJ1
        linarith
      calc deriv (kConc 3 a) J * (2 * (a : ℝ) + 1) ≤ ((a : ℝ) / J + 1) * kConc 3 a J * (2 * (a : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right d1 (by positivity)
        _ ≤ ((a : ℝ) / Jl + 1) * kConc 3 a Ja * (2 * (a : ℝ) + 1) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul hw hkm hk (hw0 a)
        _ = (2 * (a : ℝ) + 1) * kConc 3 a Ja * ((a : ℝ) / Jl + 1) := by ring
  have hnn : ∀ a, 0 ≤ (if a ∈ Finset.range (L + 1) then 0 else |deriv (kConc 3 a) J| * dConc 3 a) := fun a => by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (abs_nonneg _) (dConc_pos_S1 (N := 3) (by norm_num) a).le
  have hus : Summable
      (fun a => if a ∈ Finset.range (L + 1) then 0 else (2 * (a : ℝ) + 1) * kConc 3 a Ja * ((a : ℝ) / Jl + 1)) :=
    Summable.of_nonneg_of_le (fun a => by split_ifs; exacts [le_rfl, ht0 a])
      (fun a => by split_ifs; exacts [ht0 a, le_rfl]) hts
  have hgs := Summable.of_nonneg_of_le hnn hle hus
  have hm0 : 0 ≤ L5.m2R3 A * L5.krR3 A Ja := by
    unfold L5.m2R3 L5.krR3; exact mul_nonneg (by positivity) (div_nonneg hJa.le (by positivity))
  have hq0 : 0 ≤ qr := by rw [hqr]; exact mul_nonneg hm0 (by positivity)
  have hgeo := G2Num.L5S.geom_tail_le (f := fun a : ℕ => (2 * (a : ℝ) + 1) * kConc 3 a Ja * ((a : ℝ) / Jl + 1)) A ht0 hq0 hq1
    (fun a ha => by
      have h1 := t_step3 (A := A) (a := a) hJa ha
      have h2 := G2Num.L5S.w_step (A := A) (a := a) hJl hA1 ha
      have p1 : 0 ≤ (((a + 1 : ℕ) : ℝ) / Jl + 1) := hw0 (a + 1)
      rw [hqr]
      calc (2 * ((a + 1 : ℕ) : ℝ) + 1) * kConc 3 (a + 1) Ja * (((a + 1 : ℕ) : ℝ) / Jl + 1)
          ≤ ((L5.m2R3 A * L5.krR3 A Ja) * ((2 * (a : ℝ) + 1) * kConc 3 a Ja)) *
              ((((A : ℝ) + 1) / (A : ℝ)) * ((a : ℝ) / Jl + 1)) :=
            mul_le_mul h1 h2 p1 (mul_nonneg hm0 (mul_nonneg (by positivity) (kConc_nonneg' (N := 3) (by norm_num) a hJa.le)))
        _ = _ := by ring)
  unfold dktail
  calc ∑' a, (if a ∈ Finset.range (L + 1) then 0 else |deriv (kConc 3 a) J| * dConc 3 a)
      ≤ ∑' a, (if a ∈ Finset.range (L + 1) then 0 else (2 * (a : ℝ) + 1) * kConc 3 a Ja * ((a : ℝ) / Jl + 1)) :=
        Summable.tsum_le_tsum hle hgs hus
    _ = _ := G2Num.L5S.tsum_tail_split (u := fun a : ℕ => (2 * (a : ℝ) + 1) * kConc 3 a Ja * ((a : ℝ) / Jl + 1)) hts ht0 L A
          hLA
    _ ≤ _ := add_le_add le_rfl hgeo

/-! ### the core's vertical tails (truncConstsOp3's lets, verbatim) -/

def tlS (cf : Cfg) (wf : ℕ → SI) : Array SI := (Array.range (cf.AE - cf.LL)).map (fun i => wf (cf.LL + 1 + i))
def mltS (a : ℕ) : SI := SI.ofInt ((2 * a + 1 : Nat) : Int)
def krS (cf : Cfg) (Ja : SI) : SI := Ja / SI.ofInt (2 * cf.AE + 2)
def m2S (cf : Cfg) : SI := SI.ofInt (2 * cf.AE + 3) / SI.ofInt (2 * cf.AE + 1)
def rq1S (cf : Cfg) : SI := SI.ofInt (cf.AE + 1) / SI.ofInt cf.AE
def tailS (cf : Cfg) (ks : Array SI) (Ja : SI) : SI × Bool :=
  gtail (tlS cf (fun a => mltS a * ks[a]!)) (m2S cf * krS cf Ja)
def tail1S (cf : Cfg) (ks : Array SI) (Ja Jl : SI) : SI × Bool :=
  gtail (tlS cf (fun a => mltS a * ks[a]! * (SI.ofInt a / Jl + SI.one))) (m2S cf * krS cf Ja * rq1S cf)

theorem tc_epsVS (cf : Cfg) (ks : Array SI) (BI : BTab) (Ja Jl : SI) :
    (truncConstsOp3 cf ks BI Ja Jl).epsV =
      (ks[0]! * ks[0]! * ks[0]! * (tailS cf ks Ja).1 * (SI.smulN 2 (expI Ja) + (tailS cf ks Ja).1)).hi := rfl

theorem tc_dTXS (cf : Cfg) (ks : Array SI) (BI : BTab) (Ja Jl : SI) :
    (truncConstsOp3 cf ks BI Ja Jl).dTX =
      (ks[0]! * ks[0]! * ks[0]! * ((tailS cf ks Ja).1 * (SI.smulN 2 (expI Ja) + (tailS cf ks Ja).1) +
        ((tail1S cf ks Ja Jl).1 * (expI Ja + (tailS cf ks Ja).1) + expI Ja * (tailS cf ks Ja).1))).hi := rfl

theorem tc_dTXYS (cf : Cfg) (ks : Array SI) (BI : BTab) (Ja Jl : SI) :
    (truncConstsOp3 cf ks BI Ja Jl).dTXY =
      (ks[0]! * ks[0]! * ks[0]! * ((tailS cf ks Ja).1 * (SI.smulN 2 (expI Ja) + (tailS cf ks Ja).1) +
        ((tail1S cf ks Ja Jl).1 * (expI Ja + (tail1S cf ks Ja Jl).1) + expI Ja * (tail1S cf ks Ja Jl).1))).hi := rfl

/-! ### enclosures of the core's folds and tails (the S3c types) -/

theorem mem_zeroS : SI.zero.Mem 0 := by
  unfold SI.Mem SI.zero; simp

theorem mem_oneS : SI.one.Mem 1 := by
  have := SI.mem_ofInt 1; simpa [SI.one] using this

theorem mem_foldl_addS (F : ℕ → SI) (f : ℕ → ℝ) (n : ℕ) (hF : ∀ i < n, (F i).Mem (f i)) :
    (((Array.range n).map F).foldl (· + ·) SI.zero).Mem (∑ i ∈ Finset.range n, f i) := by
  rw [Array.foldl_map, ← Array.foldl_toList, Array.toList_range]
  induction n with
  | zero => simpa using mem_zeroS
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, Finset.sum_range_succ]
    simp only [List.foldl_cons, List.foldl_nil]
    exact SI.mem_add (ih fun i hi => hF i (by omega)) (hF n (by omega))

theorem mem_gtailS {n : ℕ} (hn : 0 < n) (F : ℕ → SI) (f : ℕ → ℝ) (hF : ∀ i < n, (F i).Mem (f i)) {q : SI} {qr : ℝ}
    (hq : q.Mem qr) (hq1 : q.hi < SQ) :
    (gtail ((Array.range n).map F) q).1.Mem (∑ i ∈ Finset.range n, f i + f (n - 1) * (qr / (1 - qr))) := by
  have hlast : ((Array.range n).map F)[((Array.range n).map F).size - 1]! = F (n - 1) := by
    have hs : ((Array.range n).map F).size = n := by simp
    rw [hs, getElem!_amap _ _ (by simp; omega)]
    have h3 : n - 1 < n := by omega
    simp [h3]
  have hpos : 0 < (SI.one - q).lo := by
    show 0 < (1 : ℤ) * SQ - q.hi
    omega
  have hdiv := SI.mem_div (SI.mem_mul (hF (n - 1) (by omega)) hq) (SI.mem_sub mem_oneS hq) (Or.inl hpos)
  have e : f (n - 1) * qr / (1 - qr) = f (n - 1) * (qr / (1 - qr)) := by ring
  rw [e] at hdiv
  show (((Array.range n).map F).foldl (· + ·) SI.zero +
      ((Array.range n).map F)[((Array.range n).map F).size - 1]! * q / (SI.one - q)).Mem _
  rw [hlast]
  exact SI.mem_add (mem_foldl_addS F f n hF) hdiv

end G2Num.L5S3
