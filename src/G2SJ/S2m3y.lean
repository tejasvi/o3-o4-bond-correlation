/- generated from G2SJ.S2m3 63b1f4ec (re-pointed: Stage3b -> Stage3by, Spec3c -> Spec3y; namespace G2Num.CertSJ3Y) -/
/-
G2SJ.S2m3 (kernel-only; stage S2 of the small-J skeleton, N = 3, part m): the λ5 bound of the staged pointMinMax for abstract
matrices. If the stage checks of stage 2 pass and A, T0, T1, X2, X3 are symmetric with the enclosures and the Taylor form the
operator-family statements provide, then λ_4(A) ≤ lam5 / 2^Q (LamMinMax.lam4_le with the numerics of S2a-S2l).
-/
import G2SJ.S2l3y
import G2SJ.LamMinMax

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y

open G2Num.PilotS3c
open scoped InnerProductSpace

/-- the quadratic form of a matrix -/
def qf {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ := ∑ a, ∑ b, M a b * x a * x b

theorem t2_nonneg (r : R0) : (0 : ℝ) ≤ (pmT2 r : ℝ) := by
  have base : ∀ (l : List ℕ) (b : ℤ),
      b ≤ l.foldl (fun a rr => max a ((pmRT2 r)[rr]! + cdQ ((pmRT3 r)[rr]! * r.c.h))) b := by
    intro l; induction l with
    | nil => intro b; simp
    | cons z l ih => intro b; simp only [List.foldl_cons]; exact le_trans (le_max_left _ _) (ih _)
  have h0 : (0 : ℤ) ≤ pmT2P r := base _ 0
  have hs : (0 : ℤ) < SQP := SQP_pos
  have : (0 : ℤ) ≤ pmT2 r := by simp only [pmT2]; positivity
  exact_mod_cast this

theorem q1_nonneg (r : R0) : (0 : ℝ) ≤ (pmQ1 r : ℝ) := by
  have : (0 : ℤ) ≤ pmQ1 r := by
    simp only [pmQ1]; have : (0 : ℤ) < SQ2P := by unfold SQ2P; positivity
    positivity
  exact_mod_cast this

theorem s2_nonneg (r : R0) (f : R1) : (0 : ℝ) ≤ (pmS2 r f : ℝ) := by
  have : (0 : ℤ) ≤ pmS2 r f := by
    simp only [pmS2, foldl_umul_sq]
    apply Finset.sum_nonneg; intro i _
    have h := umul_ge (pmTh0 r f)[i]! (pmTh0 r f)[i]!
    have : (0 : ℝ) ≤ ((pmTh0 r f)[i]! : ℝ) * ((pmTh0 r f)[i]! : ℝ) / 2 ^ Q := by
      have := mul_self_nonneg ((pmTh0 r f)[i]! : ℝ); positivity
    exact_mod_cast le_trans this h
  exact_mod_cast this

/-- **the λ5 bound of stage 2 for abstract matrices** -/
theorem S2_core (r : R0) (f : R1) (hok : (pointSt r f).ok = true)
    (A T0 T1 X2 : Matrix (Fin (pmN r)) (Fin (pmN r)) ℝ) (X3 : ℝ → Matrix (Fin (pmN r)) (Fin (pmN r)) ℝ)
    (hA : ∀ i j, A i j = A j i) (hT1 : ∀ i j, T1 i j = T1 j i) (hX2 : ∀ i j, X2 i j = X2 j i)
    (hX3 : ∀ τ i j, X3 τ i j = X3 τ j i) (hEY : EYHyp r T0)
    (hcol1 : ∀ s < pmN r, (denseCol r s).2.Mem (pmN r - s)
      (fun i0 => if h : s + i0 < pmN r ∧ s < pmN r then T1 ⟨s + i0, h.1⟩ ⟨s, h.2⟩ else 0))
    (hB : ∀ k < 4, ((pmB r)[k]!).Mem (pmN r) (BR r T1 k))
    (hPhs : ∀ k < 4, ((pmPhv r)[k]!).Mem (pmN r) (PhR r k))
    (hb2 : ∀ y : ℕ → ℝ, (∀ i < pmN r, |y i| ≤ 1) → ((applyK r.PT (pmBox r) #[.S] #[2]).1[0]!)[0]!.Mem (pmN r)
      (fun i => if h : i < pmN r then ∑ j : Fin (pmN r), X2 ⟨i, h⟩ j * y j.val else 0))
    (t : ℝ) (ht : |t| ≤ (r.c.h : ℝ) / 2 ^ Q)
    (htay : ∀ x : Fin (pmN r) → ℝ, ∃ τ : ℝ, qf A x = qf T0 x + t * qf T1 x + t ^ 2 / 2 * qf X2 x + t ^ 3 / 6 * qf (X3 τ) x ∧
      ∀ y : ℕ → ℝ, (∀ i < pmN r, |y i| ≤ 1) → ((applyK r.BL (pmBox r) #[.S] #[3]).1[0]!)[0]!.Mem (pmN r)
        (fun i => if h : i < pmN r then ∑ j : Fin (pmN r), X3 τ ⟨i, h⟩ j * y j.val else 0))
    (hr0 : ∀ k < 4, Real.sqrt (∑ i : Fin (pmN r), (∑ j : Fin (pmN r), T0 i j * PhR r k j.val -
      ((f.mus[k]! : ℤ) : ℝ) / 2 ^ Q * PhR r k i.val) ^ 2) ≤ ((f.r0s[k]! : ℤ) : ℝ) / 2 ^ Q)
    (hden : ∀ k < 4, ((f.den0s[k]! : ℤ) : ℝ) / 2 ^ Q ≤ ∑ i : Fin (pmN r), PhR r k i.val ^ 2)
    (hcH2 : r.c.H2 = cdQ (r.c.h * r.c.h)) :
    eigR A 4 ≤ ((pointSt r f).lam5 : ℝ) / 2 ^ Q := by
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  have hp := ptOk_of r f hok
  have hh0 : (0 : ℝ) ≤ (r.c.h : ℝ) / 2 ^ Q := le_trans (abs_nonneg t) ht
  have hhq : (0 : ℝ) ≤ (r.c.h : ℝ) := by
    have := mul_nonneg hh0 hQ.le; rwa [div_mul_cancel₀ _ hQ.ne'] at this
  -- the terms of lam5
  rw [pointSt_lam5]
  have hu1 := umul_ge (max (pmEnc1 r) 0) (pmS2 r f)
  have hu2 := umul_ge r.c.h (pmQ1 r)
  have hu3 := umul_ge r.c.H2 (pmT2 r)
  have hH2 : (r.c.h : ℝ) * r.c.h / 2 ^ Q ≤ (r.c.H2 : ℝ) := by
    have := le_cdQ (r.c.h * r.c.h); push_cast at this; rw [hcH2]; exact this
  have ht2 := t2_nonneg r
  have hq1 := q1_nonneg r
  have hs2 := s2_nonneg r f
  have he1 : (0 : ℝ) ≤ ((max (pmEnc1 r) 0 : ℤ) : ℝ) := by exact_mod_cast le_max_right _ _
  have he5 : (0 : ℝ) ≤ ((max (pmEnc5 r) 0 : ℤ) : ℝ) := by exact_mod_cast le_max_right _ _
  have hH2nn : (0 : ℝ) ≤ (r.c.H2 : ℝ) := le_trans (by positivity) hH2
  have hs2Z : (0 : ℤ) ≤ pmS2 r f := by exact_mod_cast hs2
  have hq1Z : (0 : ℤ) ≤ pmQ1 r := by exact_mod_cast hq1
  have ht2Z : (0 : ℤ) ≤ pmT2 r := by exact_mod_cast ht2
  have hhqZ : (0 : ℤ) ≤ r.c.h := by exact_mod_cast hhq
  have hH2Z : (0 : ℤ) ≤ r.c.H2 := by exact_mod_cast hH2nn
  have hsplit : (((max (pmEnc5 r) 0 + umul (max (pmEnc1 r) 0) (pmS2 r f) + umul r.c.h (pmQ1 r) +
      umul r.c.H2 (pmT2 r) : ℤ) : ℝ)) / 2 ^ Q = ((max (pmEnc5 r) 0 : ℤ) : ℝ) / 2 ^ Q +
      ((umul (max (pmEnc1 r) 0) (pmS2 r f) : ℤ) : ℝ) / 2 ^ Q + ((umul r.c.h (pmQ1 r) : ℤ) : ℝ) / 2 ^ Q +
      ((umul r.c.H2 (pmT2 r) : ℤ) : ℝ) / 2 ^ Q := by push_cast; ring
  by_cases h4 : 4 < pmN r
  · have hAs := toLin_isSymm A hA
    have hTs := toLin_isSymm T0 hEY.sym
    have heA : eigR A 4 = hAs.eigenvalues finrank_euclideanSpace_fin ⟨4, h4⟩ := by
      unfold eigR; rw [dif_pos ⟨hAs, h4⟩]
    rw [heA, hsplit]
    let p : Fin 4 → EuclideanSpace ℝ (Fin (pmN r)) := fun k => WithLp.toLp 2 (fun i => PhR r k.val i.val)
    have hpi : ∀ (k : Fin 4) (i : Fin (pmN r)), p k i = PhR r k.val i.val := fun k i => rfl
    let B : ℝ := (r.c.h : ℝ) / 2 ^ Q * ((pmQ1 r : ℝ) / 2 ^ Q) + ((r.c.h : ℝ) / 2 ^ Q) ^ 2 * ((pmT2 r : ℝ) / 2 ^ Q)
    have hBx : ∀ x ∈ (Submodule.span ℝ (Set.range p))ᗮ, ⟪Matrix.toEuclideanLin A x, x⟫_ℝ ≤
        ⟪Matrix.toEuclideanLin T0 x, x⟫_ℝ + B * ‖x‖ ^ 2 := by
      intro x hx
      have hxk : ∀ k < 4, ∑ i : Fin (pmN r), PhR r k i.val * x i = 0 := by
        intro k hk
        have h0 := Submodule.inner_right_of_mem_orthogonal
          (Submodule.subset_span (Set.mem_range_self (⟨k, hk⟩ : Fin 4))) hx
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hpi] at h0
        rw [← h0]
        apply Finset.sum_congr rfl; intro i _; ring
      rw [G2Num.Eigen.inner_toEuclideanLin, G2Num.Eigen.inner_toEuclideanLin, G2Num.Eigen.norm_sq_euclid]
      obtain ⟨τ, htq, hb3⟩ := htay (fun i => x i)
      have hq := quad_M_le r T1 hT1 hcol1 hB hPhs (fun i => x i)
      have ho := quad_M_orth r T1 (fun i => x i) hxk
      have htp := t2_part r X2 (X3 τ) hX2 (hX3 τ) hb2 hb3 t ht (fun i => x i)
      have h1 : |qf T1 (fun i => x i)| ≤ (pmQ1 r : ℝ) / 2 ^ Q * ∑ a, x a ^ 2 := by
        simp only [qf]; rw [← ho]; exact hq
      have hT1b : t * qf T1 (fun i => x i) ≤ (r.c.h : ℝ) / 2 ^ Q * ((pmQ1 r : ℝ) / 2 ^ Q * ∑ a, x a ^ 2) := by
        calc t * qf T1 (fun i => x i) ≤ |t| * |qf T1 (fun i => x i)| := by rw [← abs_mul]; exact le_abs_self _
          _ ≤ (r.c.h : ℝ) / 2 ^ Q * ((pmQ1 r : ℝ) / 2 ^ Q * ∑ a, x a ^ 2) := mul_le_mul ht h1 (abs_nonneg _) hh0
      have e1 : ∑ i, ∑ j, A i j * x i * x j = qf A (fun i => x i) := rfl
      have e2 : ∑ i, ∑ j, T0 i j * x i * x j = qf T0 (fun i => x i) := rfl
      rw [e1, e2, htq]
      simp only [qf] at htp hT1b ⊢
      show _ ≤ _ + ((r.c.h : ℝ) / 2 ^ Q * ((pmQ1 r : ℝ) / 2 ^ Q) + ((r.c.h : ℝ) / 2 ^ Q) ^ 2 * ((pmT2 r : ℝ) / 2 ^ Q)) *
        ∑ i, x i ^ 2
      nlinarith [htp, hT1b]
    have hV := hp.vsh
    have hm0 : 0 < pmM r := by have := hp.m4; omega
    have henc := eig_encl r hV T0 hEY hp.ord hp.gram hp.lsz hm0
    have hE1 : hTs.eigenvalues finrank_euclideanSpace_fin ⟨0, by omega⟩ ≤ (pmEnc1 r : ℝ) / 2 ^ Q :=
      ((henc 0 (by omega)).1 hm0).2
    have hE5 : hTs.eigenvalues finrank_euclideanSpace_fin ⟨4, h4⟩ ≤ (pmEnc5 r : ℝ) / 2 ^ Q := by
      by_cases hm5 : pmM r ≥ 5
      · have h5 := ((henc 4 h4).1 (by omega)).2
        have e : pmEnc5 r = (pmEncHi r)[4]! := by simp only [pmEnc5, if_pos hm5]
        rw [e]; exact h5
      · have h5 := (henc 4 h4).2 (by omega)
        have e : pmEnc5 r = pmEQ r := by simp only [pmEnc5, if_neg hm5]
        rw [e]; exact le_trans (le_abs_self _) h5
    let μ : Fin 4 → ℝ := fun k => ((f.mus[k.val]! : ℤ) : ℝ) / 2 ^ Q
    let r0 : Fin 4 → ℝ := fun k => ((f.r0s[k.val]! : ℤ) : ℝ) / 2 ^ Q
    let d : Fin 4 → ℝ := fun k => (((pmDks r f)[k.val]! : ℤ) : ℝ) / 2 ^ Q
    let den0 : Fin 4 → ℝ := fun k => ((f.den0s[k.val]! : ℤ) : ℝ) / 2 ^ Q
    have hr0' : ∀ k, ‖Matrix.toEuclideanLin T0 (p k) - μ k • p k‖ ≤ r0 k := by
      intro k
      have h := hr0 k.val k.isLt
      rw [EuclideanSpace.norm_eq]
      convert h using 2
      apply Finset.sum_congr rfl; intro i _
      simp only [Matrix.toLpLin_apply, PiLp.sub_apply, PiLp.smul_apply, Matrix.mulVec, dotProduct, smul_eq_mul,
        Real.norm_eq_abs, sq_abs, hpi]
      rfl
    have hden' : ∀ k, den0 k ≤ ‖p k‖ ^ 2 := by
      intro k; rw [G2Num.Eigen.norm_sq_euclid]; exact hden k.val k.isLt
    have hden0' : ∀ k, 0 < den0 k := by
      intro k; have := hp.den0pos k.val k.isLt
      have : (0 : ℝ) < ((f.den0s[k.val]! : ℤ) : ℝ) := by exact_mod_cast this
      exact div_pos this hQ
    have hd' : ∀ k, 0 < d k := by
      intro k; have := hp.dpos k.val k.isLt
      have : (0 : ℝ) < (((pmDks r f)[k.val]! : ℤ) : ℝ) := by exact_mod_cast this
      exact div_pos this hQ
    have hsep : ∀ (k : Fin 4) (j : Fin (pmN r)), j.val ≠ k.val →
        d k ≤ |hTs.eigenvalues finrank_euclideanSpace_fin j - μ k| := by
      intro k j hjk
      have hdk : (pmDks r f)[k.val]! = (List.range' 0 (pmM r)).foldl
          (fun dk j => if j != k.val then min dk (distI f.mus[k.val]! (pmEncLo r)[j]! (pmEncHi r)[j]!) else dk)
          (if pmM r < pmN r then distI f.mus[k.val]! (-(pmEQ r)) (pmEQ r) else SI.BIG) := by
        simp only [pmDks]; rw [range4_get _ k.val k.isLt]
      obtain ⟨hst, hl⟩ := dks_fold_le f.mus[k.val]! k.val
        (fun j => distI f.mus[k.val]! (pmEncLo r)[j]! (pmEncHi r)[j]!) (List.range' 0 (pmM r))
        (if pmM r < pmN r then distI f.mus[k.val]! (-(pmEQ r)) (pmEQ r) else SI.BIG)
      have hjv : (⟨j.val, j.isLt⟩ : Fin (pmN r)) = j := Fin.ext rfl
      have key : (((pmDks r f)[k.val]! : ℤ) : ℝ) ≤ |hTs.eigenvalues finrank_euclideanSpace_fin j * 2 ^ Q -
          ((f.mus[k.val]! : ℤ) : ℝ)| := by
        rw [hdk]
        by_cases hjm : j.val < pmM r
        · obtain ⟨hlo, hhi⟩ := (henc j.val j.isLt).1 hjm
          rw [hjv] at hlo hhi
          have h1 := hl j.val (by simp; omega) hjk
          have hlo' : (((pmEncLo r)[j.val]! : ℤ) : ℝ) ≤ hTs.eigenvalues finrank_euclideanSpace_fin j * 2 ^ Q := by
            rw [div_le_iff₀ hQ] at hlo; exact hlo
          have hhi' : hTs.eigenvalues finrank_euclideanSpace_fin j * 2 ^ Q ≤ (((pmEncHi r)[j.val]! : ℤ) : ℝ) := by
            rw [le_div_iff₀ hQ] at hhi; exact hhi
          have h2 := distI_le f.mus[k.val]! _ _ _ hlo' hhi'
          have h1' : (((List.range' 0 (pmM r)).foldl
              (fun dk j => if j != k.val then min dk (distI f.mus[k.val]! (pmEncLo r)[j]! (pmEncHi r)[j]!) else dk)
              (if pmM r < pmN r then distI f.mus[k.val]! (-(pmEQ r)) (pmEQ r) else SI.BIG) : ℤ) : ℝ) ≤
              ((distI f.mus[k.val]! (pmEncLo r)[j.val]! (pmEncHi r)[j.val]! : ℤ) : ℝ) := by exact_mod_cast h1
          linarith
        · have hmn : pmM r < pmN r := by omega
          have hab := (henc j.val j.isLt).2 (by omega)
          rw [hjv, abs_le] at hab
          obtain ⟨hl1, hl2⟩ := hab
          have hlo' : ((-(pmEQ r) : ℤ) : ℝ) ≤ hTs.eigenvalues finrank_euclideanSpace_fin j * 2 ^ Q := by
            push_cast
            have := mul_le_mul_of_nonneg_right hl1 hQ.le
            rw [neg_mul, div_mul_cancel₀ _ hQ.ne'] at this
            exact this
          have hhi' : hTs.eigenvalues finrank_euclideanSpace_fin j * 2 ^ Q ≤ ((pmEQ r : ℤ) : ℝ) := by
            have := mul_le_mul_of_nonneg_right hl2 hQ.le; rw [div_mul_cancel₀ _ hQ.ne'] at this; exact this
          have h2 := distI_le f.mus[k.val]! _ _ _ hlo' hhi'
          have hst' := hst
          rw [if_pos hmn] at hst'
          rw [if_pos hmn]
          have : (((List.range' 0 (pmM r)).foldl
              (fun dk j => if j != k.val then min dk (distI f.mus[k.val]! (pmEncLo r)[j]! (pmEncHi r)[j]!) else dk)
              (distI f.mus[k.val]! (-(pmEQ r)) (pmEQ r)) : ℤ) : ℝ) ≤
              ((distI f.mus[k.val]! (-(pmEQ r)) (pmEQ r) : ℤ) : ℝ) := by exact_mod_cast hst'
          linarith
      have e : |hTs.eigenvalues finrank_euclideanSpace_fin j * 2 ^ Q - ((f.mus[k.val]! : ℤ) : ℝ)| =
          |hTs.eigenvalues finrank_euclideanSpace_fin j - μ k| * 2 ^ Q := by
        have e0 : hTs.eigenvalues finrank_euclideanSpace_fin j * 2 ^ Q - ((f.mus[k.val]! : ℤ) : ℝ) =
            (hTs.eigenvalues finrank_euclideanSpace_fin j - μ k) * 2 ^ Q := by
          simp only [μ]; rw [sub_mul, div_mul_cancel₀ _ hQ.ne']
        rw [e0, abs_mul, abs_of_pos hQ]
      rw [e] at key
      simp only [d]
      rw [div_le_iff₀ hQ]; exact key
    have hlam := G2SJ.LA.lam4_le hAs hTs finrank_euclideanSpace_fin h4 p B hBx _ _ hE1 hE5 μ r0 d den0 hr0' hden'
      hden0' hd' hsep
    -- the angle sum
    have hth : ∀ k : Fin 4, r0 k ^ 2 / (d k ^ 2 * den0 k) ≤ (((umul (pmTh0 r f)[k.val]! (pmTh0 r f)[k.val]!) : ℤ) : ℝ) / 2 ^ Q := by
      intro k
      have hthk : (pmTh0 r f)[k.val]! = (SI.pt f.r0s[k.val]! / SI.pt (pmDks r f)[k.val]! / SI.sqrt (SI.pt f.den0s[k.val]!)).hi := by
        simp only [pmTh0]; rw [range4_get _ k.val k.isLt]
      have hlt : (SI.pt f.r0s[k.val]! / SI.pt (pmDks r f)[k.val]! / SI.sqrt (SI.pt f.den0s[k.val]!)).hi < SQ := by
        rw [← hthk]; exact hp.thlt k.val k.isLt
      have hb := th0_bound f.r0s[k.val]! (pmDks r f)[k.val]! f.den0s[k.val]! (hp.dpos k.val k.isLt)
        (hp.den0pos k.val k.isLt) hlt
      rw [← hthk] at hb
      have hr0nn : 0 ≤ r0 k := le_trans (norm_nonneg _) (hr0' k)
      have hdp := hd' k
      have hdp0 := hden0' k
      have hsq : Real.sqrt (den0 k) ^ 2 = den0 k := Real.sq_sqrt hdp0.le
      have hsp : 0 < Real.sqrt (den0 k) := Real.sqrt_pos.mpr hdp0
      have hb' : r0 k / d k / Real.sqrt (den0 k) ≤ (((pmTh0 r f)[k.val]! : ℤ) : ℝ) / 2 ^ Q := by
        rw [le_div_iff₀ hQ]; exact hb
      have hnn : 0 ≤ r0 k / d k / Real.sqrt (den0 k) := div_nonneg (div_nonneg hr0nn hdp.le) hsp.le
      have hsq2 := pow_le_pow_left₀ hnn hb' 2
      have hu := umul_ge (pmTh0 r f)[k.val]! (pmTh0 r f)[k.val]!
      have e1 : (r0 k / d k / Real.sqrt (den0 k)) ^ 2 = r0 k ^ 2 / (d k ^ 2 * den0 k) := by
        rw [div_pow, div_pow, hsq]; ring
      have e2 : ((((pmTh0 r f)[k.val]! : ℤ) : ℝ) / 2 ^ Q) ^ 2 =
          (((pmTh0 r f)[k.val]! : ℤ) : ℝ) * (((pmTh0 r f)[k.val]! : ℤ) : ℝ) / 2 ^ Q / 2 ^ Q := by ring
      rw [e1, e2] at hsq2
      have := div_le_div_of_nonneg_right hu hQ.le
      linarith
    have hS : ∑ k : Fin 4, r0 k ^ 2 / (d k ^ 2 * den0 k) ≤ (pmS2 r f : ℝ) / 2 ^ Q := by
      have hsz : (pmTh0 r f).size = 4 := by simp [pmTh0]
      have e : pmS2 r f = ∑ i ∈ Finset.range 4, umul (pmTh0 r f)[i]! (pmTh0 r f)[i]! := by
        simp only [pmS2]; rw [foldl_umul_sq, hsz]
      rw [e]; push_cast
      rw [Finset.sum_div, ← Fin.sum_univ_eq_sum_range (fun i => ((umul (pmTh0 r f)[i]! (pmTh0 r f)[i]! : ℤ) : ℝ) / 2 ^ Q)]
      exact Finset.sum_le_sum (fun k _ => hth k)
    -- the final comparison
    have hm5 : max ((pmEnc5 r : ℝ) / 2 ^ Q) 0 = ((max (pmEnc5 r) 0 : ℤ) : ℝ) / 2 ^ Q := by
      rw [Int.cast_max, Int.cast_zero, ← max_div_div_right hQ.le, zero_div]
    have hm1 : max ((pmEnc1 r : ℝ) / 2 ^ Q) 0 = ((max (pmEnc1 r) 0 : ℤ) : ℝ) / 2 ^ Q := by
      rw [Int.cast_max, Int.cast_zero, ← max_div_div_right hQ.le, zero_div]
    rw [hm5, hm1] at hlam
    have c1 : ((max (pmEnc1 r) 0 : ℤ) : ℝ) / 2 ^ Q * ∑ k : Fin 4, r0 k ^ 2 / (d k ^ 2 * den0 k) ≤
        ((umul (max (pmEnc1 r) 0) (pmS2 r f) : ℤ) : ℝ) / 2 ^ Q := by
      calc ((max (pmEnc1 r) 0 : ℤ) : ℝ) / 2 ^ Q * ∑ k : Fin 4, r0 k ^ 2 / (d k ^ 2 * den0 k)
          ≤ ((max (pmEnc1 r) 0 : ℤ) : ℝ) / 2 ^ Q * ((pmS2 r f : ℝ) / 2 ^ Q) :=
            mul_le_mul_of_nonneg_left hS (by positivity)
        _ = ((max (pmEnc1 r) 0 : ℤ) : ℝ) * (pmS2 r f : ℝ) / 2 ^ Q / 2 ^ Q := by ring
        _ ≤ ((umul (max (pmEnc1 r) 0) (pmS2 r f) : ℤ) : ℝ) / 2 ^ Q := div_le_div_of_nonneg_right hu1 hQ.le
    have c2 : (r.c.h : ℝ) / 2 ^ Q * ((pmQ1 r : ℝ) / 2 ^ Q) ≤ ((umul r.c.h (pmQ1 r) : ℤ) : ℝ) / 2 ^ Q := by
      have := div_le_div_of_nonneg_right hu2 hQ.le
      calc (r.c.h : ℝ) / 2 ^ Q * ((pmQ1 r : ℝ) / 2 ^ Q) = (r.c.h : ℝ) * (pmQ1 r : ℝ) / 2 ^ Q / 2 ^ Q := by ring
        _ ≤ _ := this
    have c3 : ((r.c.h : ℝ) / 2 ^ Q) ^ 2 * ((pmT2 r : ℝ) / 2 ^ Q) ≤ ((umul r.c.H2 (pmT2 r) : ℤ) : ℝ) / 2 ^ Q := by
      have h1 : ((r.c.h : ℝ) / 2 ^ Q) ^ 2 ≤ (r.c.H2 : ℝ) / 2 ^ Q := by
        rw [div_pow, sq ((2 : ℝ) ^ Q), ← div_div, sq (r.c.h : ℝ)]
        exact div_le_div_of_nonneg_right hH2 hQ.le
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (pmT2 r : ℝ) / 2 ^ Q)
      have := div_le_div_of_nonneg_right hu3 hQ.le
      calc ((r.c.h : ℝ) / 2 ^ Q) ^ 2 * ((pmT2 r : ℝ) / 2 ^ Q) ≤ (r.c.H2 : ℝ) / 2 ^ Q * ((pmT2 r : ℝ) / 2 ^ Q) := h2
        _ = (r.c.H2 : ℝ) * (pmT2 r : ℝ) / 2 ^ Q / 2 ^ Q := by ring
        _ ≤ _ := this
    simp only [B] at hlam
    linarith [hlam, c1, c2, c3]
  · -- no fifth eigenvalue: eigR = 0 and every term of lam5 is nonnegative
    have he : eigR A 4 = 0 := by
      unfold eigR; rw [dif_neg (fun h => h4 h.2)]
    rw [he]
    have hnn : (0 : ℤ) ≤ max (pmEnc5 r) 0 + umul (max (pmEnc1 r) 0) (pmS2 r f) + umul r.c.h (pmQ1 r) +
        umul r.c.H2 (pmT2 r) := by
      have a0 := le_max_right (pmEnc5 r) 0
      have a1 := umul_nonneg _ _ (le_max_right (pmEnc1 r) 0) hs2Z
      have a2 := umul_nonneg _ _ hhqZ hq1Z
      have a3 := umul_nonneg _ _ hH2Z ht2Z
      omega
    have : (0 : ℝ) ≤ ((max (pmEnc5 r) 0 + umul (max (pmEnc1 r) 0) (pmS2 r f) + umul r.c.h (pmQ1 r) +
        umul r.c.H2 (pmT2 r) : ℤ) : ℝ) := by exact_mod_cast hnn
    exact div_nonneg this hQ.le

end G2Num.CertSJ3Y
