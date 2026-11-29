/-
G2Num.L5Bessel2 (kernel-only; L5.1 for core 5c, model 4, second part): `bessel_k_holds : stmt_bessel_k` — the k column of the
Bessel table over the interval encloses k_l(J) at every J of the interval (the hull of the two endpoint enclosures, k_l increasing
in J: G2S4a.kConc_mono). Helpers: the k column of besselTab as a list map (foldl_btab_k, besselTab_k), mem_k_of_pair (the
enclosure 2 I_{l+1}(J)/J ∋ k_l(J) from one packed pair), mem_hull_between.
-/
import G2Num.L5Bessel
import G2S4a.ZonalSum

noncomputable section

namespace G2Num.L5

open G2S4a G2Kernel G2Num.PilotF5c

theorem foldl_btab_k (K W R R1 R2 R3 : ℕ → SI) (L : List ℕ) (t : BTab) :
    (List.foldl (fun b a => (⟨b.k.push (K a), b.W.push (W a), b.r.push (R a), b.r1.push (R1 a), b.r2.push (R2 a),
      b.r3.push (R3 a)⟩ : BTab)) t L).k = List.foldl (fun b a => b.push (K a)) t.k L := by
  induction L generalizing t with
  | nil => rfl
  | cons a L ih => exact ih _

/-- the k column of besselTab at label a -/
def btK (model : ℕ) (jlo jhi : ℤ) (Il Ih : Array SI) (a : ℕ) : SI :=
  if model == 3 then Il[if model == 3 then a else a + 1]!.hull Ih[if model == 3 then a else a + 1]!
  else ((2 : SI) * Il[if model == 3 then a else a + 1]! / SI.pt jlo).hull
    ((2 : SI) * Ih[if model == 3 then a else a + 1]! / SI.pt jhi)

theorem besselTab_k (model : ℕ) (jlo jhi : ℤ) (Il Ih : Array SI) (nmax : ℕ) :
    (besselTab model jlo jhi Il Ih nmax).k = (List.map (btK model jlo jhi Il Ih) (List.range' 0 (nmax + 1))).toArray := by
  simp only [besselTab, Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, tsub_zero,
    add_tsub_cancel_right, Nat.div_one, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, pure_bind]
  show (List.foldl _ _ _ : BTab).k = _
  rw [foldl_btab_k]
  simp only [List.foldl_push_eq_append, List.append_toArray, List.nil_append] <;> rfl

/-- one packed pair gives the enclosure 2 I_{l+1}(J)/J ∋ k_l(J) (model 4) -/
theorem mem_k_of_pair {d : PackedData} {J : ℝ} {jQ : ℤ} (l : ℕ)
    (hE : G2Num.Link.PairsEncl 4 (unpackI d) J) (hidx : 2 * (l + 1) + 1 < (unpackI d).size)
    (hjQ : (jQ : ℝ) = J * 2 ^ Q) (hJ : 0 < J) (hjpos : 0 < jQ) :
    ((2 : SI) * (pairsSI d)[l + 1]! / SI.pt jQ).Mem (kConc 4 l J) := by
  have hb := hE (l + 1) hidx (Or.inr (by omega))
  have hdat : G2Num.Link.besselDatum 4 (l + 1) J = J / 2 * kConc 4 l J := by
    unfold G2Num.Link.besselDatum
    rw [if_neg (by norm_num)]
    simp
  rw [hdat] at hb
  have hI : ((pairsSI d)[l + 1]!).Mem (J / 2 * kConc 4 l J) := by
    rw [pairsSI_get d hidx]
    exact mem_pair_of hb.1 hb.2
  have h2 : (2 : SI).Mem 2 := by
    have := SI.mem_ofInt 2
    norm_num at this
    exact this
  have hJm : (SI.pt jQ).Mem J := by
    have := SI.mem_pt jQ
    have e : (jQ : ℝ) / 2 ^ Q = J := by rw [hjQ]; field_simp
    rwa [e] at this
  have hm := SI.mem_div (SI.mem_mul h2 hI) hJm (Or.inl (by show 0 < jQ; exact hjpos))
  have ev : 2 * (J / 2 * kConc 4 l J) / J = kConc 4 l J := by field_simp
  rw [ev] at hm
  exact hm

/-- the hull of two intervals holds every value between a member of the first and a member of the second -/
theorem mem_hull_between {A B : SI} {a b x : ℝ} (hA : A.Mem a) (hB : B.Mem b) (h1 : a ≤ x) (h2 : x ≤ b) :
    (SI.hull A B).Mem x := by
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  obtain ⟨a1, _⟩ := hA
  obtain ⟨_, b2⟩ := hB
  constructor
  · show ((min A.lo B.lo : ℤ) : ℝ) ≤ x * 2 ^ Q
    have : (min A.lo B.lo : ℝ) ≤ A.lo := min_le_left _ _
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right h1 hQ.le]
  · show x * 2 ^ Q ≤ ((max A.hi B.hi : ℤ) : ℝ)
    have : (B.hi : ℝ) ≤ max (A.hi : ℝ) B.hi := le_max_right _ _
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right h2 hQ.le]

theorem bessel_k_holds : stmt_bessel_k := by
  intro iv cf hH l hl J hJ
  obtain ⟨hmod, ⟨⟨he, hhe, _, hsz⟩, hlo, hhi, _⟩, _, _, hpos, hcf⟩ := hH
  have hAE : cf.AE = iv.L + 59 := by unfold Cfg.AE; omega
  rw [if_neg (by omega)] at hsz
  obtain ⟨hszl, hszi, _⟩ := hsz
  rw [hmod] at hlo hhi
  -- the k entry
  have hk : (BIof iv cf).k[l]! = btK iv.model (J0Q iv - hQ iv) (J0Q iv + hQ iv) (pairsSI iv.iLo) (pairsSI iv.iHi) l := by
    unfold BIof
    rw [besselTab_k]
    exact getElem!_map_range' _ (by omega)
  rw [hk]
  have hm3 : (iv.model == 3) = false := by rw [hmod]; rfl
  simp only [btK, hm3, if_false, Bool.false_eq_true]
  -- the endpoints
  have hcl := J0Q_cast iv he
  have hch := hQ_cast iv hhe
  have hhQ : 0 ≤ hQ iv := by unfold hQ; positivity
  have h2Q : (0 : ℝ) < 2 ^ Q := by positivity
  have hJl : 0 < G2Num.Link5c.J0F iv - G2Num.Link5c.hF iv := by
    have hq : (0 : ℝ) < ((J0Q iv - hQ iv : ℤ) : ℝ) := by exact_mod_cast hpos
    push_cast at hq
    rw [hcl, hch] at hq
    nlinarith
  have hJh : 0 < G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv := by
    have hh0 : (0 : ℝ) ≤ G2Num.Link5c.hF iv := by unfold G2Num.Link5c.hF; positivity
    linarith
  have hA := mem_k_of_pair l hlo (by omega) (jQ := J0Q iv - hQ iv) (by push_cast; rw [hcl, hch]; ring) hJl hpos
  have hB := mem_k_of_pair l hhi (by omega) (jQ := J0Q iv + hQ iv) (by push_cast; rw [hcl, hch]; ring) hJh (by omega)
  exact mem_hull_between hA hB (kConc_mono (by norm_num) l hJl.le hJ.1)
    (kConc_mono (by norm_num) l (le_trans hJl.le hJ.1) hJ.2)

end G2Num.L5
