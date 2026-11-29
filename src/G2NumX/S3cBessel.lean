/-
G2NumX.S3cBessel (L5.1 for the small-J N = 3 core): `ksS3_holds`, `bessel_kS3_holds`, `bessel_rS3_holds`,
`bessel_J0S3_holds`. The small-J N = 3 core's besselTab is core 5c's code; as in G2NumX.S4cBessel its closed form with the
small-J types maps under the field map φ (G2NumX.S3cTransport) column by column onto core 5c's closed form of the mapped data, and
the mapped packed pairs are core 5c's pairs. At model 3 (k = W = the hull of the endpoint pairs, c1 = 2l + 2, c2 = 2l + 3) the
N = 3 enclosure lemmas of G2NumX.N3Bessel and N3Rate (mem_k3_of_pair, mem_u3_of_pairs, bt_rate_mem3) give the four statements,
with the small-J sizes (AE = L + 20, LV = L) from HypS3.
-/
import G2NumX.S3cTransport
import G2NumX.N3Rate

set_option autoImplicit false
set_option exponentiation.threshold 1024

noncomputable section

namespace G2Num.L5S3

open G2S4a G2Kernel G2Num.PilotS3c

theorem QS_eq : G2Num.PilotS3c.Q = G2Num.PilotF5c.Q := rfl

theorem phi_mk (a b : ℤ) : phiSI (⟨a, b⟩ : G2Num.PilotS3c.SI) = (⟨a, b⟩ : G2Num.PilotF5c.SI) := rfl
theorem phi_one : phiSI (1 : G2Num.PilotS3c.SI) = (1 : G2Num.PilotF5c.SI) := rfl
theorem phi_two : phiSI (2 : G2Num.PilotS3c.SI) = (2 : G2Num.PilotF5c.SI) := rfl
theorem phi_six : phiSI (6 : G2Num.PilotS3c.SI) = (6 : G2Num.PilotF5c.SI) := rfl

theorem getElem!_map_phi (a : Array G2Num.PilotS3c.SI) (i : ℕ) : (a.map phiSI)[i]! = phiSI a[i]! := by
  by_cases h : i < a.size
  · rw [getElem!_pos (a.map phiSI) i (by simpa using h), getElem!_pos a i h, Array.getElem_map]
  · rw [getElem!_neg (a.map phiSI) i (by simpa using h), getElem!_neg a i h]
    rfl

theorem pairsSIs3_size (d : G2Num.PilotS3c.PackedData) : (pairsSIs3 d).size = (G2Num.PilotS3c.unpackI d).size / 2 := by
  unfold pairsSIs3; simp

theorem pairsSIs3_map (d : G2Num.PilotS3c.PackedData) : (pairsSIs3 d).map phiSI = G2Num.L5.pairsSI (psiPD d) := by
  unfold pairsSIs3 G2Num.L5.pairsSI
  rw [unpackI_psi, Array.map_map]
  rfl

theorem phi_pairsSIs3 (d : G2Num.PilotS3c.PackedData) (i : ℕ) :
    phiSI ((pairsSIs3 d)[i]!) = (G2Num.L5.pairsSI (psiPD d))[i]! := by
  rw [← pairsSIs3_map, getElem!_map_phi]

/-! ### the closed form of the small-J besselTab (L5BesselR with the small-J types) -/

theorem foldl_btabS (K W R R1 R2 R3 : ℕ → SI) (L : List ℕ) (t : BTab) :
    List.foldl (fun b a => (⟨b.k.push (K a), b.W.push (W a), b.r.push (R a), b.r1.push (R1 a), b.r2.push (R2 a),
      b.r3.push (R3 a)⟩ : BTab)) t L = ⟨List.foldl (fun b a => b.push (K a)) t.k L, List.foldl (fun b a => b.push (W a)) t.W L,
      List.foldl (fun b a => b.push (R a)) t.r L, List.foldl (fun b a => b.push (R1 a)) t.r1 L,
      List.foldl (fun b a => b.push (R2 a)) t.r2 L, List.foldl (fun b a => b.push (R3 a)) t.r3 L⟩ := by
  induction L generalizing t with
  | nil => rfl
  | cons a L ih => exact ih _

def btX (jlo jhi : ℤ) : SI := SI.inv ⟨jlo, jhi⟩
def btU (model : ℕ) (Il Ih : Array SI) (a : ℕ) : SI :=
  SI.hull (Il[G2Num.L5.btNu model a + 1]! / Il[G2Num.L5.btNu model a]!)
    (Ih[G2Num.L5.btNu model a + 1]! / Ih[G2Num.L5.btNu model a]!)
def btW (model : ℕ) (jlo jhi : ℤ) (Il Ih : Array SI) (a : ℕ) : SI :=
  SI.hull (Il[G2Num.L5.btNu model a + 1]! / Il[G2Num.L5.btNu model a]! / SI.pt jlo)
    (Ih[G2Num.L5.btNu model a + 1]! / Ih[G2Num.L5.btNu model a]! / SI.pt jhi)
def btC1 (model a : ℕ) : SI := SI.ofInt (if model == 3 then 2 * a + 2 else 2 * G2Num.L5.btNu model a + 1)
def btC2 (model a : ℕ) : SI := SI.ofInt (if model == 3 then 2 * a + 3 else 2 * G2Num.L5.btNu model a + 2)
def btU1 (model : ℕ) (jlo jhi : ℤ) (Il Ih : Array SI) (a : ℕ) : SI :=
  1 - btC1 model a * btW model jlo jhi Il Ih a - btU model Il Ih a * btU model Il Ih a
def btW1 (model : ℕ) (jlo jhi : ℤ) (Il Ih : Array SI) (a : ℕ) : SI :=
  (1 - btC2 model a * btW model jlo jhi Il Ih a - btU model Il Ih a * btU model Il Ih a) * btX jlo jhi
def btU2 (model : ℕ) (jlo jhi : ℤ) (Il Ih : Array SI) (a : ℕ) : SI :=
  -(btC1 model a * btW1 model jlo jhi Il Ih a) - (2 : SI) * btU model Il Ih a * btU1 model jlo jhi Il Ih a
def btW2 (model : ℕ) (jlo jhi : ℤ) (Il Ih : Array SI) (a : ℕ) : SI :=
  (btU2 model jlo jhi Il Ih a - (2 : SI) * btW1 model jlo jhi Il Ih a) * btX jlo jhi
def btU3 (model : ℕ) (jlo jhi : ℤ) (Il Ih : Array SI) (a : ℕ) : SI :=
  -(btC1 model a * btW2 model jlo jhi Il Ih a) - (2 : SI) * btU1 model jlo jhi Il Ih a * btU1 model jlo jhi Il Ih a -
    (2 : SI) * btU model Il Ih a * btU2 model jlo jhi Il Ih a
def btK (model : ℕ) (jlo jhi : ℤ) (Il Ih : Array SI) (a : ℕ) : SI :=
  if model == 3 then Il[if model == 3 then a else a + 1]!.hull Ih[if model == 3 then a else a + 1]!
  else ((2 : SI) * Il[if model == 3 then a else a + 1]! / SI.pt jlo).hull
    ((2 : SI) * Ih[if model == 3 then a else a + 1]! / SI.pt jhi)
def btWc (model : ℕ) (jlo jhi : ℤ) (Il Ih : Array SI) (a : ℕ) : SI :=
  if model == 3 then btK model jlo jhi Il Ih a else SI.ofInt (a + 1) * btK model jlo jhi Il Ih a
def btR (model : ℕ) (jlo jhi : ℤ) (Il Ih : Array SI) (a : ℕ) : SI := SI.ofInt a * btX jlo jhi + btU model Il Ih a
def btR1 (model : ℕ) (jlo jhi : ℤ) (Il Ih : Array SI) (a : ℕ) : SI :=
  -(SI.ofInt a * btX jlo jhi * btX jlo jhi) + btU1 model jlo jhi Il Ih a
def btR2 (model : ℕ) (jlo jhi : ℤ) (Il Ih : Array SI) (a : ℕ) : SI :=
  (2 : SI) * SI.ofInt a * btX jlo jhi * btX jlo jhi * btX jlo jhi + btU2 model jlo jhi Il Ih a
def btR3 (model : ℕ) (jlo jhi : ℤ) (Il Ih : Array SI) (a : ℕ) : SI :=
  -((6 : SI) * SI.ofInt a * btX jlo jhi * btX jlo jhi * btX jlo jhi * btX jlo jhi) + btU3 model jlo jhi Il Ih a

theorem besselTabS_eq (model : ℕ) (jlo jhi : ℤ) (Il Ih : Array SI) (nmax : ℕ) :
    besselTab model jlo jhi Il Ih nmax = ⟨(List.map (btK model jlo jhi Il Ih) (List.range' 0 (nmax + 1))).toArray,
      (List.map (btWc model jlo jhi Il Ih) (List.range' 0 (nmax + 1))).toArray,
      (List.map (btR model jlo jhi Il Ih) (List.range' 0 (nmax + 1))).toArray,
      (List.map (btR1 model jlo jhi Il Ih) (List.range' 0 (nmax + 1))).toArray,
      (List.map (btR2 model jlo jhi Il Ih) (List.range' 0 (nmax + 1))).toArray,
      (List.map (btR3 model jlo jhi Il Ih) (List.range' 0 (nmax + 1))).toArray⟩ := by
  simp only [besselTab, Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, tsub_zero,
    add_tsub_cancel_right, Nat.div_one, List.forIn_pure_yield_eq_foldl, pure_bind]
  rw [foldl_btabS]
  simp only [List.foldl_push_eq_append, List.append_toArray, List.nil_append]
  rfl

/-! ### the columns under the field map -/

theorem phi_btX (jlo jhi : ℤ) : phiSI (btX jlo jhi) = G2Num.L5.btX jlo jhi := by
  unfold btX G2Num.L5.btX; rw [phi_inv, phi_mk]
theorem phi_btU (model : ℕ) (Il Ih : Array SI) (a : ℕ) :
    phiSI (btU model Il Ih a) = G2Num.L5.btU model (Il.map phiSI) (Ih.map phiSI) a := by
  unfold btU G2Num.L5.btU; simp only [phi_hull, phi_div, getElem!_map_phi]
theorem phi_btW (model : ℕ) (jlo jhi : ℤ) (Il Ih : Array SI) (a : ℕ) :
    phiSI (btW model jlo jhi Il Ih a) = G2Num.L5.btW model jlo jhi (Il.map phiSI) (Ih.map phiSI) a := by
  unfold btW G2Num.L5.btW; simp only [phi_hull, phi_div, phi_pt, getElem!_map_phi]
theorem phi_btC1 (model a : ℕ) : phiSI (btC1 model a) = G2Num.L5.btC1 model a := by
  unfold btC1 G2Num.L5.btC1; rw [phi_ofInt]
theorem phi_btC2 (model a : ℕ) : phiSI (btC2 model a) = G2Num.L5.btC2 model a := by
  unfold btC2 G2Num.L5.btC2; rw [phi_ofInt]
theorem phi_btU1 (model : ℕ) (jlo jhi : ℤ) (Il Ih : Array SI) (a : ℕ) :
    phiSI (btU1 model jlo jhi Il Ih a) = G2Num.L5.btU1 model jlo jhi (Il.map phiSI) (Ih.map phiSI) a := by
  unfold btU1 G2Num.L5.btU1; simp only [phi_sub, phi_mul, phi_one, phi_btC1, phi_btW, phi_btU]
theorem phi_btW1 (model : ℕ) (jlo jhi : ℤ) (Il Ih : Array SI) (a : ℕ) :
    phiSI (btW1 model jlo jhi Il Ih a) = G2Num.L5.btW1 model jlo jhi (Il.map phiSI) (Ih.map phiSI) a := by
  unfold btW1 G2Num.L5.btW1; simp only [phi_sub, phi_mul, phi_one, phi_btC2, phi_btW, phi_btU, phi_btX]
theorem phi_btU2 (model : ℕ) (jlo jhi : ℤ) (Il Ih : Array SI) (a : ℕ) :
    phiSI (btU2 model jlo jhi Il Ih a) = G2Num.L5.btU2 model jlo jhi (Il.map phiSI) (Ih.map phiSI) a := by
  unfold btU2 G2Num.L5.btU2; simp only [phi_sub, phi_neg, phi_mul, phi_two, phi_btC1, phi_btW1, phi_btU, phi_btU1]
theorem phi_btW2 (model : ℕ) (jlo jhi : ℤ) (Il Ih : Array SI) (a : ℕ) :
    phiSI (btW2 model jlo jhi Il Ih a) = G2Num.L5.btW2 model jlo jhi (Il.map phiSI) (Ih.map phiSI) a := by
  unfold btW2 G2Num.L5.btW2; simp only [phi_sub, phi_mul, phi_two, phi_btU2, phi_btW1, phi_btX]
theorem phi_btU3 (model : ℕ) (jlo jhi : ℤ) (Il Ih : Array SI) (a : ℕ) :
    phiSI (btU3 model jlo jhi Il Ih a) = G2Num.L5.btU3 model jlo jhi (Il.map phiSI) (Ih.map phiSI) a := by
  unfold btU3 G2Num.L5.btU3
  simp only [phi_sub, phi_neg, phi_mul, phi_two, phi_btC1, phi_btW2, phi_btU, phi_btU1, phi_btU2]
theorem phi_btK (model : ℕ) (jlo jhi : ℤ) (Il Ih : Array SI) (a : ℕ) :
    phiSI (btK model jlo jhi Il Ih a) = G2Num.L5.btK model jlo jhi (Il.map phiSI) (Ih.map phiSI) a := by
  unfold btK G2Num.L5.btK; simp only [apply_ite phiSI, phi_hull, phi_div, phi_mul, phi_two, phi_pt, getElem!_map_phi]
theorem phi_btWc (model : ℕ) (jlo jhi : ℤ) (Il Ih : Array SI) (a : ℕ) :
    phiSI (btWc model jlo jhi Il Ih a) = G2Num.L5.btWc model jlo jhi (Il.map phiSI) (Ih.map phiSI) a := by
  unfold btWc G2Num.L5.btWc; simp only [apply_ite phiSI, phi_mul, phi_ofInt, phi_btK]
theorem phi_btR (model : ℕ) (jlo jhi : ℤ) (Il Ih : Array SI) (a : ℕ) :
    phiSI (btR model jlo jhi Il Ih a) = G2Num.L5.btR model jlo jhi (Il.map phiSI) (Ih.map phiSI) a := by
  unfold btR G2Num.L5.btR; rw [phi_add, phi_mul, phi_ofInt, phi_btX, phi_btU]
theorem phi_btR1 (model : ℕ) (jlo jhi : ℤ) (Il Ih : Array SI) (a : ℕ) :
    phiSI (btR1 model jlo jhi Il Ih a) = G2Num.L5.btR1 model jlo jhi (Il.map phiSI) (Ih.map phiSI) a := by
  unfold btR1 G2Num.L5.btR1; rw [phi_add, phi_neg, phi_mul, phi_mul, phi_ofInt, phi_btX, phi_btU1]
theorem phi_btR2 (model : ℕ) (jlo jhi : ℤ) (Il Ih : Array SI) (a : ℕ) :
    phiSI (btR2 model jlo jhi Il Ih a) = G2Num.L5.btR2 model jlo jhi (Il.map phiSI) (Ih.map phiSI) a := by
  unfold btR2 G2Num.L5.btR2
  rw [phi_add, phi_mul, phi_mul, phi_mul, phi_mul, phi_two, phi_ofInt, phi_btX, phi_btU2]
theorem phi_btR3 (model : ℕ) (jlo jhi : ℤ) (Il Ih : Array SI) (a : ℕ) :
    phiSI (btR3 model jlo jhi Il Ih a) = G2Num.L5.btR3 model jlo jhi (Il.map phiSI) (Ih.map phiSI) a := by
  unfold btR3 G2Num.L5.btR3
  rw [phi_add, phi_neg, phi_mul, phi_mul, phi_mul, phi_mul, phi_mul, phi_six, phi_ofInt, phi_btX, phi_btU3]

theorem J0Qs3_cast (iv : IvData) (h : iv.j0Exp ≤ Q) :
    ((J0Qs3 iv : ℤ) : ℝ) = G2Num.LinkS3c.J0S3 iv * 2 ^ G2Num.PilotF5c.Q := by
  rw [← QS_eq]
  unfold J0Qs3 G2Num.LinkS3c.J0S3
  push_cast
  have e : (2 : ℝ) ^ Q = 2 ^ (Q - iv.j0Exp) * 2 ^ iv.j0Exp := by rw [← pow_add]; congr 1; omega
  rw [e]
  field_simp

theorem hQs3_cast (iv : IvData) (h : iv.hExp ≤ Q) :
    ((hQs3 iv : ℤ) : ℝ) = G2Num.LinkS3c.hS3 iv * 2 ^ G2Num.PilotF5c.Q := by
  rw [← QS_eq]
  unfold hQs3 G2Num.LinkS3c.hS3
  push_cast
  have e : (2 : ℝ) ^ Q = 2 ^ (Q - iv.hExp) * 2 ^ iv.hExp := by rw [← pow_add]; congr 1; omega
  rw [e]
  field_simp

theorem endpointsS3_pos {iv : IvData} (he : iv.j0Exp ≤ Q) (hhe : iv.hExp ≤ Q) (hpos : 0 < J0Qs3 iv - hQs3 iv) :
    0 < G2Num.LinkS3c.J0S3 iv - G2Num.LinkS3c.hS3 iv ∧ 0 < G2Num.LinkS3c.J0S3 iv + G2Num.LinkS3c.hS3 iv := by
  have hcl := J0Qs3_cast iv he
  have hch := hQs3_cast iv hhe
  have h2Q : (0 : ℝ) < 2 ^ G2Num.PilotF5c.Q := by positivity
  have hq : (0 : ℝ) < ((J0Qs3 iv - hQs3 iv : ℤ) : ℝ) := by exact_mod_cast hpos
  push_cast at hq
  rw [hcl, hch] at hq
  have hJl : 0 < G2Num.LinkS3c.J0S3 iv - G2Num.LinkS3c.hS3 iv := by nlinarith
  have hh0 : (0 : ℝ) ≤ G2Num.LinkS3c.hS3 iv := by unfold G2Num.LinkS3c.hS3; positivity
  exact ⟨hJl, by linarith⟩

theorem ksS3_holds : stmt_ksS3 := by
  intro iv cf hH l hl
  obtain ⟨_, ⟨_, hhi, _⟩, _, hszi, _, _, _, _, _⟩ := hH
  rw [pairsSIs3_size] at hszi
  have hks : (ksOfS3 iv cf)[l]! = (pairsSIs3 iv.iHi)[l]! := by
    unfold ksOfS3
    have h1 : l < (Array.range (cf.AE + 2)).size := by simp; omega
    rw [getElem!_amap _ _ h1]
    have h2 : (Array.range (cf.AE + 2))[l]! = l := by
      have h3 : l < cf.AE + 2 := by omega
      simp [h3]
    rw [h2]
  rw [hks, phi_mem, phi_pairsSIs3]
  rw [← unpackI_psi] at hhi
  exact G2Num.L5.mem_k3_of_pair l hhi (by rw [unpackI_psi]; omega)

theorem bessel_kS3_holds : stmt_bessel_kS3 := by
  intro iv cf hH l hl J hJ
  obtain ⟨hmod, ⟨hlo, hhi, _⟩, hszl, hszi, _, he, hhe, hpos, _⟩ := hH
  rw [pairsSIs3_size] at hszl hszi
  unfold BIofS3
  rw [besselTabS_eq]
  dsimp only
  rw [getElem!_map_range' _ (by omega : l < cf.AE + 1), phi_mem, phi_btK, pairsSIs3_map, pairsSIs3_map]
  have hm3 : (iv.model == 3) = true := by rw [hmod]; rfl
  simp only [G2Num.L5.btK, hm3, ↓reduceIte]
  obtain ⟨hJl, _⟩ := endpointsS3_pos he hhe hpos
  rw [← unpackI_psi] at hlo hhi
  exact G2Num.L5.mem_hull_between (G2Num.L5.mem_k3_of_pair l hlo (by rw [unpackI_psi]; omega))
    (G2Num.L5.mem_k3_of_pair l hhi (by rw [unpackI_psi]; omega)) (kConc_mono (by norm_num) l hJl.le hJ.1)
    (kConc_mono (by norm_num) l (le_trans hJl.le hJ.1) hJ.2)

theorem bessel_rS3_holds : stmt_bessel_rS3 := by
  intro iv cf hH l hl J hJ
  obtain ⟨hmod, ⟨hlo, hhi, _⟩, hszl, hszi, _, he, hhe, hpos, _⟩ := hH
  rw [pairsSIs3_size] at hszl hszi
  have hl' : l < cf.AE + 1 := by omega
  unfold BIofS3
  rw [besselTabS_eq]
  dsimp only
  rw [getElem!_map_range' _ hl', getElem!_map_range' _ hl', getElem!_map_range' _ hl', getElem!_map_range' _ hl',
    phi_mem, phi_mem, phi_mem, phi_mem, phi_btR, phi_btR1, phi_btR2, phi_btR3, pairsSIs3_map, pairsSIs3_map, hmod]
  have hcl := J0Qs3_cast iv he
  have hch := hQs3_cast iv hhe
  have hhQ : 0 ≤ hQs3 iv := by unfold hQs3; positivity
  obtain ⟨hJl, hJh⟩ := endpointsS3_pos he hhe hpos
  rw [← unpackI_psi] at hlo hhi
  have hUl := G2Num.L5.mem_u3_of_pairs l hlo (by rw [unpackI_psi]; omega) hJl
  have hUh := G2Num.L5.mem_u3_of_pairs l hhi (by rw [unpackI_psi]; omega) hJh
  exact G2Num.L5.bt_rate_mem3 l (jlo := J0Qs3 iv - hQs3 iv) (jhi := J0Qs3 iv + hQs3 iv) (by push_cast; rw [hcl, hch]; ring)
    (by push_cast; rw [hcl, hch]; ring) hJl hpos (by omega) hJ.1 hJ.2 hUl hUh

theorem bessel_J0S3_holds : stmt_bessel_J0S3 := by
  intro iv cf hH l hl
  obtain ⟨hmod, ⟨_, _, hmid⟩, _, _, hszm, he, _, hpos, _⟩ := hH
  rw [pairsSIs3_size] at hszm
  have hl' : l < cf.LV + 1 := by omega
  unfold B0ofS3
  rw [besselTabS_eq]
  dsimp only
  rw [getElem!_map_range' _ hl', getElem!_map_range' _ hl', getElem!_map_range' _ hl', getElem!_map_range' _ hl',
    getElem!_map_range' _ hl', phi_mem, phi_mem, phi_mem, phi_mem, phi_mem, phi_btK, phi_btWc, phi_btR, phi_btR1,
    phi_btR2, pairsSIs3_map, hmod]
  have hcl := J0Qs3_cast iv he
  have hhQ : 0 ≤ hQs3 iv := by unfold hQs3; positivity
  have h2Q : (0 : ℝ) < 2 ^ G2Num.PilotF5c.Q := by positivity
  have hj0 : 0 < J0Qs3 iv := by omega
  have hJ0 : 0 < G2Num.LinkS3c.J0S3 iv := by
    have hq : (0 : ℝ) < ((J0Qs3 iv : ℤ) : ℝ) := by exact_mod_cast hj0
    rw [hcl] at hq
    nlinarith
  rw [← unpackI_psi] at hmid
  have h33 : ((3 : ℕ) == 3) = true := rfl
  have hA := G2Num.L5.mem_k3_of_pair l hmid (by rw [unpackI_psi]; omega)
  have hK : (G2Num.L5.btK 3 (J0Qs3 iv) (J0Qs3 iv) (G2Num.L5.pairsSI (psiPD iv.iMid)) (G2Num.L5.pairsSI (psiPD iv.iMid)) l).Mem
      (kConc 3 l (G2Num.LinkS3c.J0S3 iv)) := by
    simp only [G2Num.L5.btK, h33, ↓reduceIte]
    exact G2Num.PilotF5c.SI.mem_hull_left _ hA
  have hU := G2Num.L5.mem_u3_of_pairs l hmid (by rw [unpackI_psi]; omega) hJ0
  obtain ⟨r0, r1, r2, _⟩ := G2Num.L5.bt_rate_mem3 l (jlo := J0Qs3 iv) (jhi := J0Qs3 iv) hcl hcl hJ0 hj0 hj0 le_rfl le_rfl hU hU
  refine ⟨hK, ?_, r0, r1, r2⟩
  simp only [G2Num.L5.btWc, h33, ↓reduceIte]
  exact hK

end G2Num.L5S3
