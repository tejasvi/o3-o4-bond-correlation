/-
G2SJ.T3Iface3y2 (v2 of T3Iface3y 6ece3895 over the renamed helpers; kernel-only): the two statements of G2SJ.IfaceSJ3Y (f2ed8716; section 2),
proved by name over the T3 modules: stmt_stE_isEnum3 (N = 4 source CertS14H.stE_isEnum, with stmt_stRep_isEnum_holds)
and stmt_VF_encl3 (N = 4 source CertS14H.VF_encl, from the N = 3 frame enclosure). The five Spec3y stage statements of the
interface are G2SJ.T3Closed3y's theorems (under stmt_L53V3_struct).
-/
import G2SJ.T3Closed3y2
import G2SJ.S3S1Frame3y
import G2SJ.IfaceSJ3Y

set_option autoImplicit false

namespace G2Num.CertSJ3Y.T3

open G2S4a

/-- an enumeration reindexed along an equality of sizes (CertS14H.isEnum_reindex, copied) -/
theorem isEnum_reindexT3 {L m m' : ℕ} {st : Fin m → Fin 3 → ℕ} {st' : Fin m' → Fin 3 → ℕ} (e : m' = m)
    (h : ∀ i : Fin m', st' i = st (Fin.cast e i)) (hE : IsEnum L st) : IsEnum L st' := by
  obtain ⟨hinj, hmem⟩ := hE
  refine ⟨fun i j hij => ?_, fun s => ?_⟩
  · rw [h, h] at hij
    exact Fin.cast_injective e (hinj hij)
  · rw [hmem s]
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨Fin.cast e.symm i, ?_⟩
      rw [h, show Fin.cast e (Fin.cast e.symm i) = i from Fin.ext rfl]
      exact hi
    · rintro ⟨i, hi⟩
      exact ⟨Fin.cast e i, by rw [← hi, h]⟩

/-- **stmt_stE_isEnum3**: the cut states of the check enumerate admBox L -/
theorem stE_isEnum3_holds : stmt_stE_isEnum3 := fun iv =>
  isEnum_reindexT3 (S0b.nSt_eq iv) (fun i => S0b.stE_eq iv i) (G2S4a.L53.stmt_stRep_isEnum_holds iv.L)

/-- **stmt_VF_encl3**: the frame Taylor models enclose the frame vectors -/
theorem VF_encl3_holds : stmt_VF_encl3 := by
  intro iv hH k hk
  have h := G2Num.CertSJ3N.S3L.frame_encl iv (BS0.hypC_of3 iv hH) k hk
  rw [← BS0.nSt_eqM iv] at h
  exact h

end G2Num.CertSJ3Y.T3

#print axioms G2Num.CertSJ3Y.T3.stE_isEnum3_holds
#print axioms G2Num.CertSJ3Y.T3.VF_encl3_holds
