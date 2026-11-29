/-
G2S4a.Invariant: the subspace H of O(N)-invariant functions in L²(ω^{⊗3}) (tex l.1757), its orthogonal projection
P_H, the top-bottom reflection, and the invariance of the operators K^{1/2}, R_τ K^{1/2}, K, V, X V, Y V, X Y V
(their kernels and weights are functions of the scalar products of the spins).
-/
import G2S4a.Bridge6
import G2S4a.Rot
import G2S0.SphereIso

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace

namespace G2S4a

open G2Kernel

variable {N : ℕ}

/-- the action of A ∈ O(N) on a point of the sphere -/
def rotS (A : Amb N ≃ₗᵢ[ℝ] Amb N) (x : Sph N) : Sph N := ⟨A (x : Amb N), by simp⟩

/-- the diagonal action of A ∈ O(N) on a column -/
def rotC (A : Amb N ≃ₗᵢ[ℝ] Amb N) (x : Col N) : Col N := fun τ => rotS A (x τ)

theorem mp_rotC (A : Amb N ≃ₗᵢ[ℝ] Amb N) : MeasurePreserving (rotC A) (mu3 N) (mu3 N) :=
  measurePreserving_pi (fun _ : Fin 3 => omega N) (fun _ => omega N) (fun _ => hSphereIso_holds N A)

/-- the diagonal action on L²(ω^{⊗3}) -/
def rotL (N : ℕ) (A : Amb N ≃ₗᵢ[ℝ] Amb N) : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N) := compL (mu3 N) (rotC A) (mp_rotC A)

/-- **H: the O(N)-invariant functions** -/
def Hinv (N : ℕ) : Submodule ℝ (Lp ℝ 2 (mu3 N)) :=
  ⨅ A : Amb N ≃ₗᵢ[ℝ] Amb N, LinearMap.ker ((rotL N A).toLinearMap - LinearMap.id)

theorem mem_Hinv (f : Lp ℝ 2 (mu3 N)) : f ∈ Hinv N ↔ ∀ A, rotL N A f = f := by
  simp only [Hinv, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
    ContinuousLinearMap.coe_coe, sub_eq_zero]

theorem isClosed_Hinv : IsClosed (Hinv N : Set (Lp ℝ 2 (mu3 N))) := by
  have h : (Hinv N : Set (Lp ℝ 2 (mu3 N))) = ⋂ A : Amb N ≃ₗᵢ[ℝ] Amb N, {f | rotL N A f = f} := by
    ext f
    simp only [SetLike.mem_coe, mem_Hinv, Set.mem_iInter, Set.mem_setOf_eq]
  rw [h]
  exact isClosed_iInter fun A => isClosed_eq (rotL N A).continuous continuous_id

instance Hinv_complete : CompleteSpace (Hinv N) := isClosed_Hinv.completeSpace_coe

/-- P_H, the orthogonal projection onto H -/
def PH (N : ℕ) : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N) := (Hinv N).starProjection

theorem PH_mem (f : Lp ℝ 2 (mu3 N)) : PH N f ∈ Hinv N := Submodule.starProjection_apply_mem _ f

theorem PH_of_mem (f : Lp ℝ 2 (mu3 N)) (hf : f ∈ Hinv N) : PH N f = f :=
  Submodule.starProjection_eq_self_iff.mpr hf

/-! ### Invariance of the kernels -/

theorem dot_rotS (A : Amb N ≃ₗᵢ[ℝ] Amb N) (x y : Sph N) : dot (rotS A x) (rotS A y) = dot x y := by
  unfold dot rotS
  exact A.inner_map_map (x : Amb N) (y : Amb N)

theorem zonal_rotS (A : Amb N ≃ₗᵢ[ℝ] Amb N) (l : ℕ) (x y : Sph N) :
    zonal N l (rotS A x) (rotS A y) = zonal N l x y := by
  unfold zonal; rw [dot_rotS]

theorem zser_rotS (A : Amb N ≃ₗᵢ[ℝ] Amb N) (c : ℕ → ℝ) (x y : Sph N) :
    zser N c (rotS A x) (rotS A y) = zser N c x y := by
  unfold zser; simp only [zonal_rotS]

theorem kerC_rot (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (S : Finset (Fin 3)) (A : Amb N ≃ₗᵢ[ℝ] Amb N) (x y : Col N) :
    kerC N J S (rotC A x, rotC A y) = kerC N J S (x, y) := by
  rw [kerC_apply hN hJ, kerC_apply hN hJ]
  unfold kerFn rowK gHalf gRate rotC
  simp only [zser_rotS]

theorem κJ_rot (J : ℝ) (A : Amb N ≃ₗᵢ[ℝ] Amb N) (x y : Col N) : κJ N J (rotC A x, rotC A y) = κJ N J (x, y) := by
  simp only [κJ, ContinuousMap.coe_mk, rowExp, rotC, dot_rotS]

theorem Xf_rot (A : Amb N ≃ₗᵢ[ℝ] Amb N) (x : Col N) : Xf (rotC A x) = Xf x := by
  unfold Xf rotC; rw [dot_rotS]
theorem Yf_rot (A : Amb N ≃ₗᵢ[ℝ] Amb N) (x : Col N) : Yf (rotC A x) = Yf x := by
  unfold Yf rotC; rw [dot_rotS]

theorem vJ_rot (J : ℝ) (A : Amb N ≃ₗᵢ[ℝ] Amb N) (x : Col N) : vJ N J (rotC A x) = vJ N J x := by
  simp only [vJ, ContinuousMap.coe_mk, Xf_rot, Yf_rot]

/-! ### The operators preserve H -/

theorem kop_mem_Hinv (k : C(Col N × Col N, ℝ)) (hk : ∀ A x y, k (rotC A x, rotC A y) = k (x, y))
    (f : Lp ℝ 2 (mu3 N)) (hf : f ∈ Hinv N) : kop (mu3 N) k f ∈ Hinv N := by
  rw [mem_Hinv] at hf ⊢
  intro A
  show compL (mu3 N) (rotC A) (mp_rotC A) (kop (mu3 N) k f) = _
  rw [kop_comm_comp (mu3 N) (rotC A) (mp_rotC A) k (hk A)]
  exact congrArg _ (hf A)

theorem mop_mem_Hinv (v : C(Col N, ℝ)) (hv : ∀ A x, v (rotC A x) = v x)
    (f : Lp ℝ 2 (mu3 N)) (hf : f ∈ Hinv N) : mop (mu3 N) v f ∈ Hinv N := by
  rw [mem_Hinv] at hf ⊢
  intro A
  show compL (mu3 N) (rotC A) (mp_rotC A) (mop (mu3 N) v f) = _
  rw [mop_comm_comp (mu3 N) (rotC A) (mp_rotC A) v (hv A)]
  exact congrArg _ (hf A)

theorem abs_mem_Hinv (f : Lp ℝ 2 (mu3 N)) (hf : f ∈ Hinv N) : |f| ∈ Hinv N := by
  rw [mem_Hinv] at hf ⊢
  intro A
  show compL (mu3 N) (rotC A) (mp_rotC A) |f| = _
  rw [compL_abs]
  exact congrArg _ (hf A)

theorem one_mem_Hinv : one N ∈ Hinv N := by
  rw [mem_Hinv]
  intro A
  refine Lp.ext_iff.mpr ?_
  filter_upwards [compL_ae (mu3 N) (rotC A) (mp_rotC A) (one N),
    (mp_rotC A).quasiMeasurePreserving.ae_eq_comp (toL2_ae (mu3 N) (1 : C(Col N, ℝ))),
    toL2_ae (mu3 N) (1 : C(Col N, ℝ))] with x a1 a2 a3
  show (compL (mu3 N) (rotC A) (mp_rotC A) (one N)) x = (one N) x
  rw [a1, Function.comp_apply]
  unfold one
  have a2' : ((toL2 (mu3 N) 1 : Lp ℝ 2 (mu3 N)) : Col N → ℝ) (rotC A x) = 1 := by
    simpa using a2
  rw [a2', a3]
  rfl

theorem Khalf_mem (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (f : Lp ℝ 2 (mu3 N)) (hf : f ∈ Hinv N) :
    Khalf N J f ∈ Hinv N := kop_mem_Hinv _ (kerC_rot hN hJ ∅) f hf

theorem RKhalf_mem (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (τ : Fin 3) (f : Lp ℝ 2 (mu3 N)) (hf : f ∈ Hinv N) :
    RKhalf N J τ f ∈ Hinv N := kop_mem_Hinv _ (kerC_rot hN hJ {τ}) f hf

theorem Kop_mem (J : ℝ) (f : Lp ℝ 2 (mu3 N)) (hf : f ∈ Hinv N) : Kop N J f ∈ Hinv N :=
  kop_mem_Hinv _ (κJ_rot J) f hf

theorem Vop_mem (J : ℝ) (f : Lp ℝ 2 (mu3 N)) (hf : f ∈ Hinv N) : Vop N J f ∈ Hinv N :=
  mop_mem_Hinv _ (vJ_rot J) f hf

theorem mopIns_mem (J : ℝ) (g : C(Col N, ℝ)) (hg : ∀ A x, g (rotC A x) = g x) (f : Lp ℝ 2 (mu3 N))
    (hf : f ∈ Hinv N) : mop (mu3 N) (vJ N J * g) f ∈ Hinv N :=
  mop_mem_Hinv _ (fun A x => by simp only [ContinuousMap.mul_apply, vJ_rot, hg]) f hf

theorem XC_rot (A : Amb N ≃ₗᵢ[ℝ] Amb N) (x : Col N) : XC N (rotC A x) = XC N x := Xf_rot A x
theorem YC_rot (A : Amb N ≃ₗᵢ[ℝ] Amb N) (x : Col N) : YC N (rotC A x) = YC N x := Yf_rot A x

theorem Top_mem (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (f : Lp ℝ 2 (mu3 N)) (hf : f ∈ Hinv N) :
    Top N J f ∈ Hinv N :=
  Khalf_mem hN hJ _ (Vop_mem J _ (Khalf_mem hN hJ f hf))

theorem Top_pow_mem (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (k : ℕ) (f : Lp ℝ 2 (mu3 N)) (hf : f ∈ Hinv N) :
    (Top N J ^ k) f ∈ Hinv N := by
  induction k with
  | zero => exact hf
  | succ k ih => rw [pow_succ']; exact Top_mem hN hJ _ ih

theorem bvec_mem (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) : bvec N J ∈ Hinv N :=
  Khalf_mem hN hJ _ (Vop_mem J _ one_mem_Hinv)

theorem chainVec_mem (J : ℝ) (i : ℕ) : chainVec N J i ∈ Hinv N := by
  induction i with
  | zero => exact Vop_mem J _ one_mem_Hinv
  | succ i ih =>
    rw [chainVec, pow_succ']
    exact Vop_mem J _ (Kop_mem J _ ih)

theorem L1_mem (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (ty : EType) (i : ℕ) : L1 N J ty i ∈ Hinv N :=
  Top_pow_mem hN hJ _ _ (bvec_mem hN hJ)

theorem LE_mem (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (ty : EType) (i : ℕ) : LE N J ty i ∈ Hinv N := by
  cases ty with
  | t => exact RKhalf_mem hN hJ 0 _ (chainVec_mem J i)
  | h => exact RKhalf_mem hN hJ 1 _ (chainVec_mem J i)
  | bb => exact RKhalf_mem hN hJ 2 _ (chainVec_mem J i)
  | a => exact Khalf_mem hN hJ _ (mopIns_mem J _ XC_rot _ (Khalf_mem hN hJ _ (Top_pow_mem hN hJ _ _ (bvec_mem hN hJ))))
  | b => exact Khalf_mem hN hJ _ (mopIns_mem J _ YC_rot _ (Khalf_mem hN hJ _ (Top_pow_mem hN hJ _ _ (bvec_mem hN hJ))))

/-! ### The top-bottom reflection -/

/-- the reflection (σ_T, σ_M, σ_B) ↦ (σ_B, σ_M, σ_T) of a column -/
def flipC (N : ℕ) : Col N → Col N := MeasurableEquiv.piCongrLeft (fun _ : Fin 3 => Sph N) (Equiv.swap 0 2)

theorem flipC_apply (x : Col N) (τ : Fin 3) : flipC N x (Equiv.swap 0 2 τ) = x τ :=
  MeasurableEquiv.piCongrLeft_apply_apply (Equiv.swap (0 : Fin 3) 2) (β := fun _ => Sph N) x τ

theorem mp_flipC : MeasurePreserving (flipC N) (mu3 N) (mu3 N) :=
  measurePreserving_piCongrLeft (fun _ : Fin 3 => omega N) (Equiv.swap 0 2)

/-- the top-bottom reflection on L²(ω^{⊗3}) -/
def flipL (N : ℕ) : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N) := compL (mu3 N) (flipC N) mp_flipC

end G2S4a
