/-
G2S4a.LinkN3A (kernel-only; N = 3 port, hand-written): the N = 3 forms, on the signed basis eS3, of Link4's lemmas that need
only the enumeration, with the N = 4 argument lists (orthonormality from Char3's Theta3_pos_of_adm, so no hRecoupling3):
orthonormal_eS_enumN3, embS_mem_HinvN3, PL_embSN3, inner_eS_embSN3, norm_embSN3, coordS_embSN3. Used by the generated N = 3
cert modules (maps the N = 4 names to these).
-/
import G2S4a.Link3
import G2S4a.Link4
import G2S4a.Char3

set_option autoImplicit false

noncomputable section

namespace G2S4a

open MeasureTheory
open scoped InnerProductSpace

theorem norm_eS3_admN3 {s : Fin 3 → ℕ} (ha : adm (s 0) (s 1) (s 2)) : ‖eS3 s‖ = 1 := by
  unfold eS3
  rw [norm_smul, norm_eS s (Theta3_pos_of_adm s ha).ne', mul_one, norm_pow, norm_neg, norm_one, one_pow]

theorem orthonormal_eS_enumN3 {L m : ℕ} {st : Fin m → Fin 3 → ℕ} (hst : IsEnum L st) :
    Orthonormal ℝ (fun i => eS3 (st i)) :=
  ⟨fun i => norm_eS3_admN3 (Finset.mem_filter.mp (mem_enum hst i)).2,
    fun i j hij => inner_eS3_of_ne fun h => hij (hst.1 h)⟩

theorem embS_mem_HinvN3 {m : ℕ} (st : Fin m → Fin 3 → ℕ) (y : EuclideanSpace ℝ (Fin m)) : embS3 st y ∈ Hinv 3 :=
  embS3_mem_Hinv st y

theorem PL_embSN3 {L m : ℕ} {st : Fin m → Fin 3 → ℕ} (hst : IsEnum L st) (y : EuclideanSpace ℝ (Fin m)) :
    PL 3 L (embS3 st y) = embS3 st y := by
  unfold embS3
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold eS3
  rw [map_smul, map_smul, PL_eS (by norm_num) (Finset.mem_filter.mp (mem_enum hst i)).1]

theorem inner_eS_embSN3 {L m : ℕ} {st : Fin m → Fin 3 → ℕ} (hst : IsEnum L st) (y : EuclideanSpace ℝ (Fin m))
    (i : Fin m) : ⟪eS3 (st i), embS3 st y⟫_ℝ = y i :=
  inner_embE (orthonormal_eS_enumN3 hst) y i

theorem norm_embSN3 {L m : ℕ} {st : Fin m → Fin 3 → ℕ} (hst : IsEnum L st) (y : EuclideanSpace ℝ (Fin m)) :
    ‖embS3 st y‖ = ‖y‖ :=
  norm_embE (orthonormal_eS_enumN3 hst) y

theorem coordS_embSN3 {L m : ℕ} {st : Fin m → Fin 3 → ℕ} (hst : IsEnum L st) (y : EuclideanSpace ℝ (Fin m)) :
    coordS3 st (embS3 st y) = y :=
  coord_embE (orthonormal_eS_enumN3 hst) y

end G2S4a
