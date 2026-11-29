/-
G2Num.L5Bessel (kernel-only; L5.1 for core 5c, model 4, first part): the k table of the truncation constants, `ks_holds :
stmt_ks` (ks[l] = 2 I_{l+1}(J0 + h)/(J0 + h) encloses k_l(J0 + h)), from the data hypothesis Link5c.DataOK and the L4.1 lemmas
(G2Num.SISound5c). Helpers: pairsSI_get, J0Q_cast, hQ_cast.
-/
import G2Num.L5Stmts

noncomputable section

namespace G2Num.L5

open G2S4a G2Kernel G2Num.PilotF5c

theorem pairsSI_get (d : PackedData) {i : ℕ} (hi : 2 * i + 1 < (unpackI d).size) :
    (pairsSI d)[i]! = (⟨(unpackI d)[2 * i]!, (unpackI d)[2 * i + 1]!⟩ : SI) := by
  unfold pairsSI
  dsimp only
  have h1 : i < (Array.range ((unpackI d).size / 2)).size := by simp; omega
  rw [getElem!_amap _ _ h1]
  have h2 : (Array.range ((unpackI d).size / 2))[i]! = i := by
    have h3 : i < (unpackI d).size / 2 := by omega
    simp [h3]
  rw [h2]

theorem Q_eq : Q = 512 := rfl

theorem J0Q_cast (iv : IvData) (h : iv.j0Exp ≤ Q) : ((J0Q iv : ℤ) : ℝ) = G2Num.Link5c.J0F iv * 2 ^ Q := by
  unfold J0Q G2Num.Link5c.J0F
  push_cast
  have e : (2 : ℝ) ^ Q = 2 ^ (Q - iv.j0Exp) * 2 ^ iv.j0Exp := by rw [← pow_add]; congr 1; omega
  rw [e]
  first | (field_simp; done) | (field_simp; ring)

theorem hQ_cast (iv : IvData) (h : iv.hExp ≤ Q) : ((hQ iv : ℤ) : ℝ) = G2Num.Link5c.hF iv * 2 ^ Q := by
  unfold hQ G2Num.Link5c.hF
  push_cast
  have e : (2 : ℝ) ^ Q = 2 ^ (Q - iv.hExp) * 2 ^ iv.hExp := by rw [← pow_add]; congr 1; omega
  rw [e]
  first | (field_simp; done) | (field_simp; ring)

/-- an interval read from the packed data encloses the Bessel datum it brackets -/
theorem mem_pair_of {a : Array ℤ} {i : ℕ} {x : ℝ} (hlo : (a[2 * i]! : ℝ) / 2 ^ 512 ≤ x)
    (hhi : x ≤ (a[2 * i + 1]! : ℝ) / 2 ^ 512) : (⟨a[2 * i]!, a[2 * i + 1]!⟩ : SI).Mem x := by
  have hP : (0 : ℝ) < 2 ^ 512 := by positivity
  rw [div_le_iff₀ hP] at hlo
  rw [le_div_iff₀ hP] at hhi
  constructor
  · show (a[2 * i]! : ℝ) ≤ x * 2 ^ Q
    rw [Q_eq]; exact hlo
  · show x * 2 ^ Q ≤ (a[2 * i + 1]! : ℝ)
    rw [Q_eq]; exact hhi

theorem ks_holds : stmt_ks := by
  intro iv cf hH l hl
  obtain ⟨hmod, ⟨⟨he, hhe, _, hsz⟩, _, hhi, _⟩, _, _, hpos, hcf⟩ := hH
  have hAEX : cf.AEX = iv.L + 89 := by unfold Cfg.AEX; omega
  rw [if_neg (by omega)] at hsz
  obtain ⟨_, hszi, _⟩ := hsz
  -- the entry of ks
  have hks : (ksOf iv cf)[l]! = (2 : SI) * (pairsSI iv.iHi)[l + 1]! / SI.pt (J0Q iv + hQ iv) := by
    unfold ksOf
    have h1 : l < (Array.range (cf.AEX + 1)).size := by simp; omega
    rw [getElem!_amap _ _ h1]
    have h2 : (Array.range (cf.AEX + 1))[l]! = l := by
      have h3 : l < cf.AEX + 1 := by omega
      simp [h3]
    rw [h2]
    have h4 : (iv.model == 3) = false := by rw [hmod]; rfl
    rw [h4]
    rfl
  rw [hks]
  -- the data interval
  have hidx : 2 * (l + 1) + 1 < (unpackI iv.iHi).size := by omega
  have hb := hhi (l + 1) hidx (Or.inr (by omega))
  have hdat : G2Num.Link.besselDatum iv.model (l + 1) (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv) =
      (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv) / 2 * kConc 4 l (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv) := by
    unfold G2Num.Link.besselDatum
    rw [hmod, if_neg (by norm_num)]
    simp
  rw [hdat] at hb
  have hI : ((pairsSI iv.iHi)[l + 1]!).Mem
      ((G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv) / 2 * kConc 4 l (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv)) := by
    rw [pairsSI_get iv.iHi hidx]
    exact mem_pair_of hb.1 hb.2
  -- the factor 2 and the divisor J0 + h
  have h2 : (2 : SI).Mem 2 := by
    have := SI.mem_ofInt 2
    norm_num at this
    exact this
  have hJ : (SI.pt (J0Q iv + hQ iv)).Mem (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv) := by
    have := SI.mem_pt (J0Q iv + hQ iv)
    have e : ((J0Q iv + hQ iv : ℤ) : ℝ) / 2 ^ Q = G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv := by
      push_cast
      rw [J0Q_cast iv he, hQ_cast iv hhe]
      field_simp
    rwa [e] at this
  have hhQ : 0 ≤ hQ iv := by unfold hQ; positivity
  have hJpos : 0 < (SI.pt (J0Q iv + hQ iv)).lo := by show 0 < J0Q iv + hQ iv; omega
  have hm := SI.mem_div (SI.mem_mul h2 hI) hJ (Or.inl hJpos)
  have hJr : 0 < G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv := by
    have hc := J0Q_cast iv he
    have hd := hQ_cast iv hhe
    have hq : (0 : ℝ) < ((J0Q iv - hQ iv : ℤ) : ℝ) := by exact_mod_cast hpos
    push_cast at hq
    rw [hc, hd] at hq
    have h2Q : (0 : ℝ) < 2 ^ Q := by positivity
    have hh0 : (0 : ℝ) ≤ G2Num.Link5c.hF iv := by unfold G2Num.Link5c.hF; positivity
    nlinarith
  have ev : 2 * ((G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv) / 2 *
      kConc 4 l (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv)) / (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv) =
      kConc 4 l (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv) := by
    field_simp
  rw [ev] at hm
  exact hm

end G2Num.L5
