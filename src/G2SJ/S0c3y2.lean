/- generated from G2SJ.S0c4H f7b5a8db -/
/- generated (mode x2h) from S0c4.lean 9c40a4b1 -/
/-
G2SJ.S0c4 (kernel-only, the small-J core c, N = 3): S0c, stmt_S0_dense of G2SJ.Spec4d, the dense columns of stage
2. Column s of denseCol encloses the entries (s + i0, s) of X~(0) and X~'(0). zaCol's blocks enclose the column sums of the
transposed factor pairs (LimbCol.zaCol_encl with the limb forms of the transposes: mem_transposeF, mem_toFacM, lfam_mem), which
are the entries of A2_j A1_k (colSum_eq); svP, dmul, add and the slices multiply in the diagonal data of S0.1 (denseCol_struct);
the Leibniz identity at orders 0 and 1 with the unit vector e_s (S0.3, leibniz3_pt) identifies the result with the derivatives of
X~ (leib0, leib1, csr2_es).
-/
import G2SJ.BridgeS03y2
import G2SJ.S0cM3y
import G2SJ.S0cA3y

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.S0c

open G2Num.CertSJ3N G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 MeasureTheory

/-! ### the shape of denseCol -/

def A1of (r : R0) : Array FacM := (Array.range 2).map (fun k => toFacM (transposeF (r.PT.A1[0]!)[k]! r.cf.nS))
def A2of (r : R0) : Array FacM := (Array.range 2).map (fun j => toFacM (transposeF (r.PT.A2[0]!)[j]! r.cf.nH))
def zaOf (r : R0) (s : ℕ) : Array ℕ :=
  G2S4a.LimbCol.zaCol (lfamOf (A1of r)) (lfamOf (A2of r)) (A1of r)[0]!.indptr (A1of r)[0]!.indices (A2of r)[0]!.indptr
    (A2of r)[0]!.indices JK3 3 r.cf.nS s

/-- denseCol multiplies the enclosed column blocks x q (q = 0: A2_0 A1_0, q = 1: A2_1 A1_0, q = 2: A2_0 A1_1) by the diagonals -/
theorem denseCol_struct (r : R0) (s : ℕ) (hs : s < r.cf.nS) (dl dr : ℕ → ℕ → ℝ) (x : ℕ → ℕ → ℝ)
    (hDl : ∀ i ≤ 1, (r.PT.Dl[i]!).Mem r.cf.nS (dl i)) (hDr : ∀ i ≤ 1, (r.PT.Dr[i]!).Mem r.cf.nS (dr i))
    (hz : ∀ q < 3, ∀ i0 < r.cf.nS - s,
      ((G2S4a.LimbCol.fdivP P (G2S4a.LimbCol.Cv (zaOf r s) ((q * (r.cf.nS - s) + i0) * 7) -
          G2S4a.LimbCol.Rv (zaOf r s) ((q * (r.cf.nS - s) + i0) * 7)) : ℤ) : ℝ) ≤ x q i0 * 2 ^ P ∧
        x q i0 * 2 ^ P ≤ ((G2S4a.LimbCol.cdivP P (G2S4a.LimbCol.Cv (zaOf r s) ((q * (r.cf.nS - s) + i0) * 7) +
          G2S4a.LimbCol.Rv (zaOf r s) ((q * (r.cf.nS - s) + i0) * 7)) : ℤ) : ℝ)) :
    (denseCol r s).1.Mem (r.cf.nS - s) (fun i0 => dl 0 (s + i0) * (x 0 i0 * dr 0 s)) ∧
      (denseCol r s).2.Mem (r.cf.nS - s) (fun i0 => dl 1 (s + i0) * (x 0 i0 * dr 0 s) +
        dl 0 (s + i0) * ((x 1 i0 + x 2 i0) * dr 0 s + x 0 i0 * dr 1 s)) := by
  have hz0 := zvec_mem (r.cf.nS - s) _ _ (x 0) (hz 0 (by norm_num))
  have hz1 := zvec_mem (r.cf.nS - s) _ _ (x 1) (hz 1 (by norm_num))
  have hz2 := zvec_mem (r.cf.nS - s) _ _ (x 2) (hz 2 (by norm_num))
  have hd0 := (hDr 0 (by norm_num)).2.2 s hs
  have hd1 := (hDr 1 (by norm_num)).2.2 s hs
  have hl0 := sliceV_mem (hDl 0 (by norm_num)) s
  have hl1 := sliceV_mem (hDl 1 (by norm_num)) s
  have hW0 := mem_svP hz0 (s := (r.PT.Dr[0]!.lo[s]!, r.PT.Dr[0]!.hi[s]!)) hd0.1 hd0.2
  have hY1 := IVec.mem_add hz1 hz2
  have hW1 := IVec.mem_add (mem_svP hY1 (s := (r.PT.Dr[0]!.lo[s]!, r.PT.Dr[0]!.hi[s]!)) hd0.1 hd0.2)
    (mem_svP hz0 (s := (r.PT.Dr[1]!.lo[s]!, r.PT.Dr[1]!.hi[s]!)) hd1.1 hd1.2)
  exact ⟨mem_dmul hl0 hW0, IVec.mem_add (mem_dmul hl1 hW0) (mem_dmul hl0 hW1)⟩

/-! ### the Leibniz sums at orders 0 and 1 -/

/-- the CSR term of the Leibniz sum for the orders (j, k, l) -/
def Cjkl (F : OpFam) (f1 f2 : ℕ) (a1 a2 : ℕ → ℕ → ℕ → ℝ) (dr : ℕ → ℕ → ℝ) (ξ : ℕ → ℝ) (r j k l : ℕ) : ℝ :=
  csrRow ((F.A2M[f2]!)[j]!).indptr ((F.A2M[f2]!)[j]!).indices (a2 f2 j)
    (csrRow ((F.A1M[f1]!)[k]!).indptr ((F.A1M[f1]!)[k]!).indices (a1 f1 k) (fun s => dr l s * ξ s)) r

theorem leib0 (F : OpFam) (f1 f2 : ℕ) (dl dr : ℕ → ℕ → ℝ) (a1 a2 : ℕ → ℕ → ℕ → ℝ) (ξ : ℕ → ℝ) (r : ℕ) :
    G2Num.CertSJ3N.L5.leibnizR F f1 f2 0 dl dr a1 a2 ξ r = dl 0 r * Cjkl F f1 f2 a1 a2 dr ξ r 0 0 0 := by
  simp [G2Num.CertSJ3N.L5.leibnizR, Cjkl, fact]

theorem leib1 (F : OpFam) (f1 f2 : ℕ) (dl dr : ℕ → ℕ → ℝ) (a1 a2 : ℕ → ℕ → ℕ → ℝ) (ξ : ℕ → ℝ) (r : ℕ) :
    G2Num.CertSJ3N.L5.leibnizR F f1 f2 1 dl dr a1 a2 ξ r = dl 1 r * Cjkl F f1 f2 a1 a2 dr ξ r 0 0 0 +
      dl 0 r * ((Cjkl F f1 f2 a1 a2 dr ξ r 1 0 0 + Cjkl F f1 f2 a1 a2 dr ξ r 0 1 0) + Cjkl F f1 f2 a1 a2 dr ξ r 0 0 1) := by
  simp [G2Num.CertSJ3N.L5.leibnizR, Cjkl, fact, Finset.sum_range_succ]
  ring

/-- a CSR double product applied to d_l e_s: d_l(s) times the (r, s) entry of A2 A1 -/
theorem csr2_es (p1 ix1 p2 ix2 : Array ℕ) (a1 a2 d : ℕ → ℝ) (nH s r : ℕ) (hcol : ∀ e ∈ rowEnts p2 r, ix2[e]! < nH) :
    csrRow p2 ix2 a2 (csrRow p1 ix1 a1 (fun s' => d s' * (if s' = s then 1 else 0))) r =
      d s * ((List.range' 0 nH).map (fun g => ((rowEnts p2 r).map (fun e => if ix2[e]! = g then a2 e else 0)).sum *
        ((rowEnts p1 g).map (fun e => if ix1[e]! = s then a1 e else 0)).sum)).sum := by
  have hin : (csrRow p1 ix1 a1 (fun s' => d s' * (if s' = s then 1 else 0))) =
      fun g => d s * ((rowEnts p1 g).map (fun e => if ix1[e]! = s then a1 e else 0)).sum :=
    funext fun g => csr_es_inner p1 ix1 a1 d s g
  rw [hin]
  simp only [csrRow]
  rw [regroup (rowEnts p2 r) ix2 a2 (fun g => d s * ((rowEnts p1 g).map (fun e => if ix1[e]! = s then a1 e else 0)).sum)
    nH hcol, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left (fun g _ => ?_)
  try dsimp only
  ring

/-! ### the factor data of the point family (plain flag) -/

theorem InI_zero (iv : IvData) : InI iv 0 := by
  show |(0 : ℝ)| * 2 ^ Q ≤ ((s0Of iv).hq : ℝ)
  rw [abs_zero, zero_mul]
  exact_mod_cast M.hF_nonneg iv

theorem fin_sum_es {m : ℕ} (f : Fin m → ℝ) (s : ℕ) (hs : s < m) :
    ∑ j, f j * (if j.val = s then 1 else 0) = f ⟨s, hs⟩ := by
  rw [Finset.sum_eq_single ⟨s, hs⟩]
  · simp
  · intro j _ hj
    rw [if_neg (fun h => hj (Fin.ext h)), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem A1_data (iv : IvData) (hC : M.HypC3 iv) (κc : ℕ → ℝ) (hL : M.L53At3 iv κc) (k : ℕ) (hk : k ≤ 2) :
    (((s0Of iv).PT.A1[0]!)[k]!).Mem (M.aRe3 iv (G2Num.CertS3c.SOf iv).t1 (G2Num.CertS3c.SOf iv).off1 κc 0 0 k) ∧
      (((s0Of iv).PT.A1[0]!)[k]!).nr = M.nHub3 iv ∧
      (((s0Of iv).PT.A1[0]!)[k]!).indptr = (G2Num.CertS3c.SOf iv).t1.indptr ∧
      (((s0Of iv).PT.A1[0]!)[k]!).indices = (G2Num.CertS3c.SOf iv).t1.indices ∧
      (((s0Of iv).PT.A1[0]!)[k]!).WF (nSt iv) := by
  obtain ⟨h1, h2, h3⟩ := M.ptA1F_shape iv 0 (by norm_num) k hk
  have hT := hL.1
  have hwf := M.wf_of_tupWF hT h1 h2 h3
  refine ⟨M.ptA1F_mem iv hC κc hL 0 (by norm_num) k hk, h1.trans hT.1, h2, h3, ?_⟩
  rw [BS0.nSt_eqM iv]
  exact hwf

theorem A2_data (iv : IvData) (hC : M.HypC3 iv) (κc : ℕ → ℝ) (hL : M.L53At3 iv κc) (j : ℕ) (hj : j ≤ 2) :
    (((s0Of iv).PT.A2[0]!)[j]!).Mem (M.aRe3 iv (G2Num.CertS3c.SOf iv).t2 (G2Num.CertS3c.SOf iv).off2 κc 0 0 j) ∧
      (((s0Of iv).PT.A2[0]!)[j]!).nr = nSt iv ∧
      (((s0Of iv).PT.A2[0]!)[j]!).indptr = (G2Num.CertS3c.SOf iv).t2.indptr ∧
      (((s0Of iv).PT.A2[0]!)[j]!).indices = (G2Num.CertS3c.SOf iv).t2.indices ∧
      (((s0Of iv).PT.A2[0]!)[j]!).WF (M.nHub3 iv) := by
  obtain ⟨h1, h2, h3⟩ := M.ptA2F_shape iv 0 (by norm_num) j hj
  have hT := hL.2.1
  refine ⟨M.ptA2F_mem iv hC κc hL 0 (by norm_num) j hj, ?_, h2, h3, M.wf_of_tupWF hT h1 h2 h3⟩
  rw [BS0.nSt_eqM iv]
  exact h1.trans hT.1

/-- the CSR term of the Leibniz sum with e_s: d_l(s) times the (r, s) entry of A2_j A1_k -/
theorem C_val (iv : IvData) (hC : M.HypC3 iv) (κc : ℕ → ℝ) (hL : M.L53At3 iv κc) (j k l s r : ℕ) (hj : j ≤ 2) (hk : k ≤ 2)
    (hr : r < nSt iv) :
    Cjkl (G2Num.CertS3c.PTOf iv) 0 0 (M.aRe3 iv (G2Num.CertS3c.SOf iv).t1 (G2Num.CertS3c.SOf iv).off1 κc 0)
        (M.aRe3 iv (G2Num.CertS3c.SOf iv).t2 (G2Num.CertS3c.SOf iv).off2 κc 0) (M.dRe3 iv 0) (fun x => if x = s then 1 else 0)
        r j k l =
      M.dRe3 iv 0 l s * ((List.range' 0 (((s0Of iv).PT.A1[0]!)[k]!).nr).map (fun g =>
        ent (((s0Of iv).PT.A1[0]!)[k]!) (M.aRe3 iv (G2Num.CertS3c.SOf iv).t1 (G2Num.CertS3c.SOf iv).off1 κc 0 0 k) g s *
        ent (((s0Of iv).PT.A2[0]!)[j]!) (M.aRe3 iv (G2Num.CertS3c.SOf iv).t2 (G2Num.CertS3c.SOf iv).off2 κc 0 0 j) r g)).sum := by
  obtain ⟨_, hn1, hp1, hi1, _⟩ := A1_data iv hC κc hL k hk
  obtain ⟨_, hn2, hp2, hi2, hw2⟩ := A2_data iv hC κc hL j hj
  obtain ⟨_, hpM1, hiM1⟩ := M.ptA1_shape iv 0 (by norm_num) k hk
  obtain ⟨_, hpM2, hiM2⟩ := M.ptA2_shape iv 0 (by norm_num) j hj
  have hcol : ∀ e ∈ rowEnts (G2Num.CertS3c.SOf iv).t2.indptr r, (G2Num.CertS3c.SOf iv).t2.indices[e]! < M.nHub3 iv := by
    intro e he
    rw [← hp2] at he
    have he' := ents_lt hw2 (by rw [hn2]; exact hr) he
    rw [← hi2]
    exact hw2.2.2.2.2 e he'
  unfold Cjkl
  rw [hpM1, hiM1, hpM2, hiM2, csr2_es _ _ _ _ _ _ _ (M.nHub3 iv) s r hcol, hn1]
  congr 2
  refine List.map_congr_left (fun g _ => ?_)
  unfold ent
  rw [hp1, hi1, hp2, hi2]
  ring

/-! ### S0c -/

theorem S0c_holds (hE : stmt_stRep_isEnum) (hL53 : G2Num.L5SV3.stmt_L53V3_struct) : stmt_S0_dense := by
  intro iv hH s hs
  have hC := BS0.hypC_of3 iv hH
  have hmod : iv.model = 3 := hC.1
  have hn := BS0.nSt_eqM iv
  obtain ⟨κc, hL, hcomp⟩ := M.l53_at3 iv hC hH.2.2.2 hL53 G2S4a.L53V.stmt_states3V_eq_holds
  have hOp := M.ptEncl2_3_of_enum hE G2S4a.L53V.stmt_states3V_eq_holds iv hC κc hL
  -- the factors, their transposes and the transposed data
  obtain ⟨hm10, hn10, hp10, hi10, hw10⟩ := A1_data iv hC κc hL 0 (by norm_num)
  obtain ⟨hm11, hn11, hp11, hi11, hw11⟩ := A1_data iv hC κc hL 1 (by norm_num)
  obtain ⟨hm20, hn20, hp20, hi20, hw20⟩ := A2_data iv hC κc hL 0 (by norm_num)
  obtain ⟨hm21, hn21, hp21, hi21, hw21⟩ := A2_data iv hC κc hL 1 (by norm_num)
  obtain ⟨aT10, hT10m, hT10w, hT10i⟩ := mem_transposeF hm10 hw10
  obtain ⟨aT11, hT11m, hT11w, hT11i⟩ := mem_transposeF hm11 hw11
  obtain ⟨aT20, hT20m, hT20w, hT20i⟩ := mem_transposeF hm20 hw20
  obtain ⟨aT21, hT21m, hT21w, hT21i⟩ := mem_transposeF hm21 hw21
  obtain ⟨hq1p, hq1i, -⟩ := M.transposeF_pat (((s0Of iv).PT.A1[0]!)[1]!) (((s0Of iv).PT.A1[0]!)[0]!)
    (hn11.trans hn10.symm) (hp11.trans hp10.symm) (hi11.trans hi10.symm) (nSt iv)
  obtain ⟨hq2p, hq2i, -⟩ := M.transposeF_pat (((s0Of iv).PT.A2[0]!)[1]!) (((s0Of iv).PT.A2[0]!)[0]!)
    (hn21.trans hn20.symm) (hp21.trans hp20.symm) (hi21.trans hi20.symm) (M.nHub3 iv)
  -- the limb families of denseCol
  have hA1 : ∀ o < 2, (A1of (s0Of iv))[o]! = toFacM (transposeF (((s0Of iv).PT.A1[0]!)[o]!) (nSt iv)) := fun o ho =>
    M.get_range_map _ ho
  have hA2 : ∀ o < 2, (A2of (s0Of iv))[o]! = toFacM (transposeF (((s0Of iv).PT.A2[0]!)[o]!) (M.nHub3 iv)) := fun o ho =>
    M.get_range_map _ ho
  let aT1 : ℕ → ℕ → ℝ := fun o => if o = 0 then aT10 else aT11
  let aT2 : ℕ → ℕ → ℝ := fun o => if o = 0 then aT20 else aT21
  have hsz1 : ∀ o < 2, ((A1of (s0Of iv))[o]!).indices.size = (transposeF (((s0Of iv).PT.A1[0]!)[0]!) (nSt iv)).indices.size := by
    intro o ho
    rw [hA1 o ho, G2Num.CertSJ3N.S3L.toFacM_indices]
    interval_cases o
    · rfl
    · rw [hq1i]
  have hsz2 : ∀ o < 2, ((A2of (s0Of iv))[o]!).indices.size = (transposeF (((s0Of iv).PT.A2[0]!)[0]!) (M.nHub3 iv)).indices.size := by
    intro o ho
    rw [hA2 o ho, G2Num.CertSJ3N.S3L.toFacM_indices]
    interval_cases o
    · rfl
    · rw [hq2i]
  have hM1 : ∀ o < 2, ((A1of (s0Of iv))[o]!).MemM (aT1 o) := by
    intro o ho
    rw [hA1 o ho]
    interval_cases o
    · exact mem_toFacM hT10m
    · exact mem_toFacM hT11m
  have hM2 : ∀ o < 2, ((A2of (s0Of iv))[o]!).MemM (aT2 o) := by
    intro o ho
    rw [hA2 o ho]
    interval_cases o
    · exact mem_toFacM hT20m
    · exact mem_toFacM hT21m
  have hip1 : ((A1of (s0Of iv))[0]!).indptr = (transposeF (((s0Of iv).PT.A1[0]!)[0]!) (nSt iv)).indptr := by
    rw [hA1 0 (by norm_num), G2Num.CertSJ3N.S3L.toFacM_indptr]
  have hix1 : ((A1of (s0Of iv))[0]!).indices = (transposeF (((s0Of iv).PT.A1[0]!)[0]!) (nSt iv)).indices := by
    rw [hA1 0 (by norm_num), G2Num.CertSJ3N.S3L.toFacM_indices]
  have hip2 : ((A2of (s0Of iv))[0]!).indptr = (transposeF (((s0Of iv).PT.A2[0]!)[0]!) (M.nHub3 iv)).indptr := by
    rw [hA2 0 (by norm_num), G2Num.CertSJ3N.S3L.toFacM_indptr]
  have hix2 : ((A2of (s0Of iv))[0]!).indices = (transposeF (((s0Of iv).PT.A2[0]!)[0]!) (M.nHub3 iv)).indices := by
    rw [hA2 0 (by norm_num), G2Num.CertSJ3N.S3L.toFacM_indices]
  have hnr1 : (transposeF (((s0Of iv).PT.A1[0]!)[0]!) (nSt iv)).nr = nSt iv := by rw [transposeF_spec]
  have hnr2 : (transposeF (((s0Of iv).PT.A2[0]!)[0]!) (M.nHub3 iv)).nr = M.nHub3 iv := by rw [transposeF_spec]
  -- the hypotheses of zaCol_encl
  have hrow1 : ∀ e1 ∈ G2S4a.LimbCol.ents ((A1of (s0Of iv))[0]!).indptr s,
      e1 < (transposeF (((s0Of iv).PT.A1[0]!)[0]!) (nSt iv)).indices.size ∧
        ((A1of (s0Of iv))[0]!).indices[e1]! < M.nHub3 iv := by
    intro e1 he1
    rw [ents_eq, hip1] at he1
    have h := ents_lt hT10w (by rw [hnr1]; exact hs) he1
    refine ⟨h, ?_⟩
    rw [hix1, ← hn10]
    exact hT10w.2.2.2.2 e1 h
  have hrow2 : ∀ g < M.nHub3 iv, ∀ e2 ∈ G2S4a.LimbCol.ents ((A2of (s0Of iv))[0]!).indptr g,
      e2 < (transposeF (((s0Of iv).PT.A2[0]!)[0]!) (M.nHub3 iv)).indices.size ∧
        ((A2of (s0Of iv))[0]!).indices[e2]! < nSt iv := by
    intro g hg e2 he2
    rw [ents_eq, hip2] at he2
    have h := ents_lt hT20w (by rw [hnr2]; exact hg) he2
    refine ⟨h, ?_⟩
    rw [hix2, ← hn20]
    exact hT20w.2.2.2.2 e2 h
  have hJK : ∀ q < 3, (JK3[q]!).1 < 2 ∧ (JK3[q]!).2 < 2 := by
    intro q hq
    interval_cases q <;> exact ⟨by decide, by decide⟩
  have hMz : ∀ q < 3, ∀ e1 ∈ G2S4a.LimbCol.ents ((A1of (s0Of iv))[0]!).indptr s,
      (lfamOf (A1of (s0Of iv))).Mem P (JK3[q]!).2 e1 (aT1 (JK3[q]!).2 e1) ∧
        ∀ e2 ∈ G2S4a.LimbCol.ents ((A2of (s0Of iv))[0]!).indptr ((A1of (s0Of iv))[0]!).indices[e1]!,
          (lfamOf (A2of (s0Of iv))).Mem P (JK3[q]!).1 e2 (aT2 (JK3[q]!).1 e2) ∧
            ((A2of (s0Of iv))[0]!).indices[e2]! < (s0Of iv).cf.nS := by
    intro q hq e1 he1
    obtain ⟨hj2, hk2⟩ := hJK q hq
    obtain ⟨h1, h2⟩ := hrow1 e1 he1
    refine ⟨lfam_mem (hM1 _ hk2) (by rw [hsz1 _ hk2]; exact h1), fun e2 he2 => ?_⟩
    obtain ⟨h3, h4⟩ := hrow2 _ h2 e2 he2
    exact ⟨lfam_mem (hM2 _ hj2) (by rw [hsz2 _ hj2]; exact h3), h4⟩
  -- the block values
  let Pv : ℕ → ℕ → ℝ := fun q i0 =>
    ((List.range' 0 (((s0Of iv).PT.A1[0]!)[(JK3[q]!).2]!).nr).map (fun g =>
      ent (((s0Of iv).PT.A1[0]!)[(JK3[q]!).2]!)
        (M.aRe3 iv (G2Num.CertS3c.SOf iv).t1 (G2Num.CertS3c.SOf iv).off1 κc 0 0 (JK3[q]!).2) g s *
      ent (((s0Of iv).PT.A2[0]!)[(JK3[q]!).1]!)
        (M.aRe3 iv (G2Num.CertS3c.SOf iv).t2 (G2Num.CertS3c.SOf iv).off2 κc 0 0 (JK3[q]!).1) (s + i0) g)).sum
  have hc1 : ∀ e ∈ rowEnts (transposeF (((s0Of iv).PT.A1[0]!)[0]!) (nSt iv)).indptr s,
      (transposeF (((s0Of iv).PT.A1[0]!)[0]!) (nSt iv)).indices[e]! < M.nHub3 iv := by
    intro e he
    have h := (hrow1 e (by rw [ents_eq, hip1]; exact he)).2
    rw [hix1] at h
    exact h
  have hc1' : ∀ e ∈ rowEnts (transposeF (((s0Of iv).PT.A1[0]!)[1]!) (nSt iv)).indptr s,
      (transposeF (((s0Of iv).PT.A1[0]!)[1]!) (nSt iv)).indices[e]! < M.nHub3 iv := by
    rw [hq1p, hq1i]; exact hc1
  have hcol : ∀ q < 3, ∀ i0 < nSt iv - s,
      G2S4a.LimbCol.colSum ((A1of (s0Of iv))[0]!).indptr ((A1of (s0Of iv))[0]!).indices ((A2of (s0Of iv))[0]!).indptr
        ((A2of (s0Of iv))[0]!).indices s (s + i0) (fun e1 e2 => aT2 (JK3[q]!).1 e2 * aT1 (JK3[q]!).2 e1) = Pv q i0 := by
    intro q hq i0 hi0
    rw [hip1, hix1, hip2, hix2]
    interval_cases q
    · exact colSum_eq _ _ _ _ aT10 aT20 (nSt iv) (M.nHub3 iv) s hT10i hT20i hc1 hs (s + i0) (by rw [hn20]; omega)
    · rw [← hq2p, ← hq2i]
      exact colSum_eq _ _ _ _ aT10 aT21 (nSt iv) (M.nHub3 iv) s hT10i hT21i hc1 hs (s + i0) (by rw [hn21]; omega)
    · rw [← hq1p, ← hq1i]
      exact colSum_eq _ _ _ _ aT11 aT20 (nSt iv) (M.nHub3 iv) s hT11i hT20i hc1' hs (s + i0) (by rw [hn20]; omega)
  have hz : ∀ q < 3, ∀ i0 < (s0Of iv).cf.nS - s,
      ((G2S4a.LimbCol.fdivP P (G2S4a.LimbCol.Cv (zaOf (s0Of iv) s) ((q * ((s0Of iv).cf.nS - s) + i0) * 7) -
          G2S4a.LimbCol.Rv (zaOf (s0Of iv) s) ((q * ((s0Of iv).cf.nS - s) + i0) * 7)) : ℤ) : ℝ) ≤ Pv q i0 * 2 ^ P ∧
        Pv q i0 * 2 ^ P ≤ ((G2S4a.LimbCol.cdivP P (G2S4a.LimbCol.Cv (zaOf (s0Of iv) s) ((q * ((s0Of iv).cf.nS - s) + i0) * 7) +
          G2S4a.LimbCol.Rv (zaOf (s0Of iv) s) ((q * ((s0Of iv).cf.nS - s) + i0) * 7)) : ℤ) : ℝ) := by
    intro q hq i0 hi0
    have hb := G2S4a.LimbCol.zaCol_encl P (lfamOf (A1of (s0Of iv))) (lfamOf (A2of (s0Of iv))) ((A1of (s0Of iv))[0]!).indptr
      ((A1of (s0Of iv))[0]!).indices ((A2of (s0Of iv))[0]!).indptr ((A2of (s0Of iv))[0]!).indices JK3 3 (s0Of iv).cf.nS s
      aT1 aT2 hMz q hq i0 hi0
    rw [hcol q hq i0 hi0] at hb
    exact hb
  -- the diagonals
  have hDl : ∀ i ≤ 1, ((s0Of iv).PT.Dl[i]!).Mem (s0Of iv).cf.nS (M.dRe3 iv 0 i) := fun i hi => by
    have h := (hOp.1 i (by omega)).1
    rw [← hn] at h
    exact h
  have hDr : ∀ i ≤ 1, ((s0Of iv).PT.Dr[i]!).Mem (s0Of iv).cf.nS (M.dRe3 iv 0 i) := fun i hi => by
    have h := (hOp.1 i (by omega)).2
    rw [← hn] at h
    exact h
  obtain ⟨hR0, hR1⟩ := denseCol_struct (s0Of iv) s hs (M.dRe3 iv 0) (M.dRe3 iv 0) Pv hDl hDr hz
  -- the Leibniz identity with e_s
  have hk1 : G2Num.CertSJ3N.L5.kf1 (G2Num.CertS3c.PTOf iv) Kind.S = 0 := by
    show (if (G2Num.CertS3c.PTOf iv).swap then Kind.S.f2 else Kind.S.f1) = 0
    rw [show (G2Num.CertS3c.PTOf iv).swap = true from (by show (iv.model == 3) = true; rw [hmod]; rfl)]
    rfl
  have hk2 : G2Num.CertSJ3N.L5.kf2 (G2Num.CertS3c.PTOf iv) Kind.S = 0 := by
    show (if (G2Num.CertS3c.PTOf iv).swap then Kind.S.f1 else Kind.S.f2) = 0
    rw [show (G2Num.CertS3c.PTOf iv).swap = true from (by show (iv.model == 3) = true; rw [hmod]; rfl)]
    rfl
  have hleib : ∀ n ≤ 1, ∀ r (hr : r < nSt iv), XD iv n 0 ⟨r, hr⟩ ⟨s, hs⟩ =
      G2Num.CertSJ3N.L5.leibnizR (G2Num.CertS3c.PTOf iv) 0 0 n (M.dRe3 iv 0) (M.dRe3 iv 0)
        (M.aRe3 iv (G2Num.CertS3c.SOf iv).t1 (G2Num.CertS3c.SOf iv).off1 κc 0)
        (M.aRe3 iv (G2Num.CertS3c.SOf iv).t2 (G2Num.CertS3c.SOf iv).off2 κc 0) (fun x => if x = s then 1 else 0) r := by
    intro n hn1 r hr
    have hL3 := (G2Num.CertSJ3N.S3L.leibniz3pt_3_of_states G2S4a.L53V.stmt_states3V_eq_holds) iv hC κc hL hcomp Kind.S (fun x => if x = s then 1 else 0) n (by omega) 0
      (BS0.InI_M iv (InI_zero iv)) r (hn ▸ hr)
    rw [BS0.rowfun_eqM iv Kind.S (fun x => if x = s then 1 else 0) r hr,
      BS0.row_deriv iv hH (fun x => if x = s then 1 else 0) n (by omega) (InI_zero iv) r hr, hk1, hk2] at hL3
    rw [← hL3]
    exact (fin_sum_es (fun j => XD iv n 0 ⟨r, hr⟩ j) s hs).symm
  have hPv : ∀ (q j k : ℕ), q < 3 → JK3[q]! = (j, k) → ∀ i0 l, s + i0 < nSt iv →
      Cjkl (G2Num.CertS3c.PTOf iv) 0 0 (M.aRe3 iv (G2Num.CertS3c.SOf iv).t1 (G2Num.CertS3c.SOf iv).off1 κc 0)
        (M.aRe3 iv (G2Num.CertS3c.SOf iv).t2 (G2Num.CertS3c.SOf iv).off2 κc 0) (M.dRe3 iv 0) (fun x => if x = s then 1 else 0)
        (s + i0) j k l = M.dRe3 iv 0 l s * Pv q i0 := by
    intro q j k hq hjk i0 l hr
    have hj : (JK3[q]!).1 = j := by rw [hjk]
    have hk : (JK3[q]!).2 = k := by rw [hjk]
    obtain ⟨hj2, hk2'⟩ := hJK q hq
    rw [C_val iv hC κc hL j k l s (s + i0) (by omega) (by omega) hr]
    simp only [Pv, hj, hk]
  refine ⟨BS0.mem_congr (fun i0 hi0 => ?_) hR0, BS0.mem_congr (fun i0 hi0 => ?_) hR1⟩
  · have hr : s + i0 < nSt iv := by omega
    rw [dif_pos ⟨hr, hs⟩, hleib 0 (by norm_num) (s + i0) hr, leib0, hPv 0 0 0 (by norm_num) rfl i0 0 hr]
    ring
  · have hr : s + i0 < nSt iv := by omega
    rw [dif_pos ⟨hr, hs⟩, hleib 1 le_rfl (s + i0) hr, leib1, hPv 0 0 0 (by norm_num) rfl i0 0 hr,
      hPv 0 0 0 (by norm_num) rfl i0 1 hr, hPv 1 1 0 (by norm_num) rfl i0 0 hr, hPv 2 0 1 (by norm_num) rfl i0 0 hr]
    ring

end G2Num.CertSJ3Y.S0c
