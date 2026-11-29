/- generated from G2SJ3.SignS fa3a97e2 -/
/-
G2SJ3.SignS (small-J S10 port, stage 10 signs): the sign and radius lemmas of my N = 3 G2Num.S3S10Sign that my S10
proofs read, over the small-J stage-10 objects (G2SJ3.MirS10S): kap0, yv0, dy (the formulas of classTruncS; trel depends on the
class data), r21^k, ed (the record field, through ed_def), the checks truncClassOk and the trel sign (op form: trel ≥ 0 from
S8TruncS.trel_ge). The lemmas that IR port already states in this world (s3_SQ_pos, s3_int_nonneg_of_div, s3_umul_nonneg,
s3_inI_zero, s3_schur1/2, s3_eps0_nonneg/ge, s3_memAt_of_encl, s3_lower_le_at, s3_le_upper_at, s3_verdict_parts) are used from IR.
-/
import G2SJ.MirS10S3y

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.S10

open G2Num.CertSJ3N G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 G2Num.CertSJ3Y.P14 G2Num.CertSJ3Y.IR MeasureTheory
open scoped InnerProductSpace

theorem s3_tco {iv : IvData} {s : ItSt} {data : Array CData} (h : truncClassOk iv s data = true) :
    0 < u0bOf iv ∧ SQ < 2 * (kap0Of iv data - trelOf iv s data) ∧ 0 < kap0Of iv data ∧ 0 < (veOf iv s data).lo ∧
      SQ < 2 * (s10Of iv s data).dene ∧ 0 < (SI.one - SI.pt (thTrOf iv 0)).lo := by
  unfold truncClassOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  exact h

/-- trel ≥ 0 (op form): the closed form of truncE at II + 2 lies below trel and is ≥ 0 -/
theorem s3_trel_nonneg {iv : IvData} (s : ItSt) (data : Array CData) (hllo : 0 < lloOf iv 0) (hu0b : 0 < u0bOf iv)
    (hr1 : 1 ≤ (rhoOf iv : ℝ) / 2 ^ Q) (hQb : 0 ≤ ((tcOf iv).Qb : ℝ)) (hebs : 0 ≤ (ebsOf iv : ℝ))
    (hec : 0 ≤ (epsVsOf iv : ℝ) / 2 ^ Q + (cQsOf iv : ℝ) / 2 ^ Q) : 0 ≤ trelOf iv s data := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have he0 : (0 : ℝ) ≤ (eps0Of data : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast IR.s3_eps0_nonneg data) hQ0.le
  have hl : (0 : ℝ) < (lloOf iv 0 : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hllo) hQ0
  have hu0b' : (0 : ℝ) < (u0bOf iv : ℝ) := by exact_mod_cast hu0b
  have h := trel_ge iv s data hllo hu0b hr1 hQb hebs hec he0
  have hE := truncE_nonneg (ρ := (rhoOf iv : ℝ) / 2 ^ Q) (E0 := ((tcOf iv).Qb : ℝ) * ebsOf iv / (2 ^ Q * u0bOf iv))
    (c := fun _ => ((epsVsOf iv : ℝ) / 2 ^ Q + (cQsOf iv : ℝ) / 2 ^ Q) * (1 + (eps0Of data : ℝ) / 2 ^ Q) /
      ((lloOf iv 0 : ℝ) / 2 ^ Q)) (by linarith)
    (div_nonneg (mul_nonneg hQb hebs) (mul_pos hQ0 hu0b').le) (fun _ => div_nonneg (mul_nonneg hec (by linarith)) hl.le)
    (iv.II + 2)
  exact IR.s3_int_nonneg_of_div (le_trans hE h)

theorem s3_kap0_le (iv : IvData) (data : Array CData) :
    (kap0Of iv data : ℝ) / 2 ^ Q ≤ 1 - (thTrOf iv 0 : ℝ) / 2 ^ Q * (1 + (eps0Of data : ℝ) / 2 ^ Q) := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have h := (SI.mem_sub mem_one' (SI.mem_mul (SI.mem_pt (thTrOf iv 0)) (SI.mem_add mem_one' (SI.mem_pt (eps0Of data))))).1
  unfold kap0Of
  rw [div_le_iff₀ hQ0]
  exact h

theorem s3_yv0_ge {iv : IvData} {data : Array CData} (hk : 0 < kap0Of iv data) :
    (1 + (eps0Of data : ℝ) / 2 ^ Q) / ((kap0Of iv data : ℝ) / 2 ^ Q) ≤ (yv0Of iv data : ℝ) / 2 ^ Q := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have h := (SI.mem_div (SI.mem_add mem_one' (SI.mem_pt (eps0Of data))) (SI.mem_pt (kap0Of iv data))
    (Or.inl (show (0 : ℤ) < (SI.pt (kap0Of iv data)).lo from hk))).2
  unfold yv0Of
  rw [le_div_iff₀ hQ0]
  exact h

theorem s3_dy_ge {iv : IvData} {s : ItSt} {data : Array CData} (hkt : trelOf iv s data < kap0Of iv data) :
    (trelOf iv s data : ℝ) / 2 ^ Q * (1 + (yv0Of iv data : ℝ) / 2 ^ Q) /
      ((kap0Of iv data : ℝ) / 2 ^ Q - (trelOf iv s data : ℝ) / 2 ^ Q) ≤ (dyF iv s data : ℝ) / 2 ^ Q := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have h := (SI.mem_div (SI.mem_mul (SI.mem_pt (trelOf iv s data)) (SI.mem_add mem_one' (SI.mem_pt (yv0Of iv data))))
    (SI.mem_sub (SI.mem_pt (kap0Of iv data)) (SI.mem_pt (trelOf iv s data)))
    (Or.inl (show (0 : ℤ) < (SI.pt (kap0Of iv data) - SI.pt (trelOf iv s data)).lo by
      show (0 : ℤ) < kap0Of iv data - trelOf iv s data; omega))).2
  unfold dyF
  rw [le_div_iff₀ hQ0]
  exact h

theorem s3_dy_nonneg {iv : IvData} {s : ItSt} {data : Array CData} (htr : 0 ≤ trelOf iv s data)
    (hkt : SQ < 2 * (kap0Of iv data - trelOf iv s data)) (hk : 0 < kap0Of iv data) : 0 ≤ dyF iv s data := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hSQ := s3_SQ_pos
  have hkt' : trelOf iv s data < kap0Of iv data := by omega
  have h := s3_dy_ge hkt'
  have hy := s3_yv0_ge (iv := iv) (data := data) hk
  have he : (0 : ℝ) ≤ 1 + (eps0Of data : ℝ) / 2 ^ Q :=
    add_nonneg zero_le_one (div_nonneg (by exact_mod_cast IR.s3_eps0_nonneg data) hQ0.le)
  have hk' : (0 : ℝ) < (kap0Of iv data : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hk) hQ0
  have hyv : (0 : ℝ) ≤ (yv0Of iv data : ℝ) / 2 ^ Q := le_trans (div_nonneg he hk'.le) hy
  have hd : (0 : ℝ) < (kap0Of iv data : ℝ) / 2 ^ Q - (trelOf iv s data : ℝ) / 2 ^ Q := by
    rw [← sub_div]; exact div_pos (by exact_mod_cast (show (0 : ℤ) < kap0Of iv data - trelOf iv s data by omega)) hQ0
  have h0 : (0 : ℝ) ≤ (trelOf iv s data : ℝ) / 2 ^ Q * (1 + (yv0Of iv data : ℝ) / 2 ^ Q) /
      ((kap0Of iv data : ℝ) / 2 ^ Q - (trelOf iv s data : ℝ) / 2 ^ Q) :=
    div_nonneg (mul_nonneg (div_nonneg (by exact_mod_cast htr) hQ0.le) (add_nonneg zero_le_one hyv)) hd.le
  exact s3_int_nonneg_of_div (le_trans h0 h)

theorem s3_r21P_succ (iv : IvData) (k : ℕ) : r21POf iv (k + 1) = umul (r21POf iv k) (r21Of iv) := by
  unfold r21POf; rw [arr_range_foldl, arr_range_foldl, List.range_succ, List.foldl_append]; rfl

theorem s3_r21P_ge (iv : IvData) (hr : 0 ≤ (r21Of iv : ℝ)) :
    ∀ k, ((r21Of iv : ℝ) / 2 ^ Q) ^ k * 2 ^ Q ≤ (r21POf iv k : ℝ)
  | 0 => by unfold r21POf; rw [arr_range_foldl]; simp [SQ_cast]
  | k + 1 => by
    rw [s3_r21P_succ]
    have ih := s3_r21P_ge iv hr k
    have h := s3_umul_ge (r21POf iv k) (r21Of iv)
    have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
    calc ((r21Of iv : ℝ) / 2 ^ Q) ^ (k + 1) * 2 ^ Q = (((r21Of iv : ℝ) / 2 ^ Q) ^ k * 2 ^ Q) * (r21Of iv : ℝ) / 2 ^ Q := by
          rw [pow_succ]; field_simp
      _ ≤ (r21POf iv k : ℝ) * (r21Of iv : ℝ) / 2 ^ Q := by gcongr
      _ ≤ _ := h

theorem s3_ed_gen (e R dn : ℤ) (hd : 0 < dn) :
    2 * (1 + (e : ℝ) / 2 ^ Q) * ((R : ℝ) / 2 ^ Q) * ((e : ℝ) / 2 ^ Q) / ((dn : ℝ) / 2 ^ Q) ≤
      ((SI.smulN 2 (SI.one + SI.pt e) * SI.pt R * SI.pt e / SI.pt dn).hi : ℝ) / 2 ^ Q := by
  have hm := SI.mem_div (SI.mem_mul (SI.mem_mul (SI.mem_smulN 2 (SI.mem_add mem_one' (SI.mem_pt e)))
    (SI.mem_pt R)) (SI.mem_pt e)) (SI.mem_pt dn) (Or.inl (show (0 : ℤ) < (SI.pt dn).lo from hd))
  have h2 : ((2 : ℤ) : ℝ) = 2 := by norm_num
  rw [h2] at hm
  rw [le_div_iff₀ (by positivity)]
  exact hm.2

theorem s3_r21_ge {iv : IvData} (hl0 : 0 < lloOf iv 0) :
    (lhiOf iv 1 : ℝ) / 2 ^ Q / ((lloOf iv 0 : ℝ) / 2 ^ Q) ≤ (r21Of iv : ℝ) / 2 ^ Q :=
  IR.s3_r21_ge (s0Of iv) (s1Of iv) (s3Of iv) (s5Of iv) hl0

theorem s3_r21_nonneg {iv : IvData} (hl0 : 0 < lloOf iv 0) (hh : 0 ≤ lhiOf iv 1) : 0 ≤ r21Of iv :=
  IR.s3_r21_nonneg (s0Of iv) (s1Of iv) (s3Of iv) (s5Of iv) hl0 hh

theorem s3_r21PS_eq (iv : IvData) (k : ℕ) : r21PS (s6Of iv) k = r21POf iv k := rfl

theorem s3_ed_ge {iv : IvData} {s : ItSt} {data : Array CData} (hd : 0 < (s10Of iv s data).dene) :
    2 * (1 + (eps0fOf iv s data : ℝ) / 2 ^ Q) * (((r21POf iv (iv.II + 1) + r21POf iv (iv.II + 2) : ℤ) : ℝ) / 2 ^ Q) *
      ((eps0fOf iv s data : ℝ) / 2 ^ Q) / (((s10Of iv s data).dene : ℝ) / 2 ^ Q) ≤ ((s10Of iv s data).ed : ℝ) / 2 ^ Q := by
  rw [ed_def, show (s0Of iv).II = iv.II from rfl, s3_r21PS_eq, s3_r21PS_eq]
  exact s3_ed_gen _ _ _ hd

theorem s3_ed_nonneg {iv : IvData} {s : ItSt} {data : Array CData} (hdy : 0 ≤ dyF iv s data)
    (hd : 0 < (s10Of iv s data).dene) (hr : 0 ≤ r21Of iv) : 0 ≤ (s10Of iv s data).ed := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have h := s3_ed_ge (iv := iv) (s := s) (data := data) hd
  have he : (0 : ℝ) ≤ (eps0fOf iv s data : ℝ) / 2 ^ Q := by
    unfold eps0fOf; push_cast
    exact div_nonneg (add_nonneg (by exact_mod_cast IR.s3_eps0_nonneg data) (by exact_mod_cast hdy)) hQ0.le
  have hr' : (0 : ℝ) ≤ (r21Of iv : ℝ) := by exact_mod_cast hr
  have hR : ∀ k, (0 : ℝ) ≤ (r21POf iv k : ℝ) / 2 ^ Q := fun k =>
    div_nonneg (le_trans (mul_nonneg (pow_nonneg (div_nonneg hr' hQ0.le) _) hQ0.le) (s3_r21P_ge iv hr' k)) hQ0.le
  have hRr : (0 : ℝ) ≤ ((r21POf iv (iv.II + 1) + r21POf iv (iv.II + 2) : ℤ) : ℝ) / 2 ^ Q := by
    push_cast; rw [add_div]; exact add_nonneg (hR _) (hR _)
  have hd' : (0 : ℝ) < ((s10Of iv s data).dene : ℝ) / 2 ^ Q := div_pos (by exact_mod_cast hd) hQ0
  have h0 : (0 : ℝ) ≤ 2 * (1 + (eps0fOf iv s data : ℝ) / 2 ^ Q) *
      (((r21POf iv (iv.II + 1) + r21POf iv (iv.II + 2) : ℤ) : ℝ) / 2 ^ Q) * ((eps0fOf iv s data : ℝ) / 2 ^ Q) /
        (((s10Of iv s data).dene : ℝ) / 2 ^ Q) :=
    div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (add_nonneg zero_le_one he)) hRr) he) hd'.le
  exact IR.s3_int_nonneg_of_div (le_trans h0 h)

end G2Num.CertSJ3Y.S10
