/-
G2Num.L5BesselR (kernel-only; L5.1 for core 5c, model 4, fourth part): `bessel_r_holds : stmt_bessel_r` — the rate columns of the
Bessel table over the interval enclose r_l(J) and its first three derivatives at every J of the interval. besselTab_eq gives all six
columns as list maps of the loop body (btK, btWc, btR, btR1, btR2, btR3; nu and the lets inlined as in the core). u = I_{ν+1}/I_ν =
k_{l+1}/k_l lies in the hull of the two endpoint ratios (u increasing), w = u/J in the hull of the endpoint ratios over J (w
decreasing, G2Num.L5Rate), and the Riccati closed forms of L5Rate are evaluated in interval arithmetic exactly as besselTab does.
-/
import G2Num.L5Bessel2
import G2Num.L5Rate

noncomputable section

namespace G2Num.L5

open G2S4a G2Kernel G2Num.PilotF5c

theorem foldl_btab (K W R R1 R2 R3 : ℕ → SI) (L : List ℕ) (t : BTab) :
    List.foldl (fun b a => (⟨b.k.push (K a), b.W.push (W a), b.r.push (R a), b.r1.push (R1 a), b.r2.push (R2 a),
      b.r3.push (R3 a)⟩ : BTab)) t L = ⟨List.foldl (fun b a => b.push (K a)) t.k L, List.foldl (fun b a => b.push (W a)) t.W L,
      List.foldl (fun b a => b.push (R a)) t.r L, List.foldl (fun b a => b.push (R1 a)) t.r1 L,
      List.foldl (fun b a => b.push (R2 a)) t.r2 L, List.foldl (fun b a => b.push (R3 a)) t.r3 L⟩ := by
  induction L generalizing t with
  | nil => rfl
  | cons a L ih => exact ih _

/-! ### the label-a entries of besselTab (the loop body of the core, nu and the lets inlined) -/

def btX (jlo jhi : ℤ) : SI := SI.inv ⟨jlo, jhi⟩
def btNu (model a : ℕ) : ℕ := if model == 3 then a else a + 1
def btU (model : ℕ) (Il Ih : Array SI) (a : ℕ) : SI :=
  SI.hull (Il[btNu model a + 1]! / Il[btNu model a]!) (Ih[btNu model a + 1]! / Ih[btNu model a]!)
def btW (model : ℕ) (jlo jhi : ℤ) (Il Ih : Array SI) (a : ℕ) : SI :=
  SI.hull (Il[btNu model a + 1]! / Il[btNu model a]! / SI.pt jlo) (Ih[btNu model a + 1]! / Ih[btNu model a]! / SI.pt jhi)
def btC1 (model a : ℕ) : SI := SI.ofInt (if model == 3 then 2 * a + 2 else 2 * btNu model a + 1)
def btC2 (model a : ℕ) : SI := SI.ofInt (if model == 3 then 2 * a + 3 else 2 * btNu model a + 2)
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
def btWc (model : ℕ) (jlo jhi : ℤ) (Il Ih : Array SI) (a : ℕ) : SI :=
  if model == 3 then btK model jlo jhi Il Ih a else SI.ofInt (a + 1) * btK model jlo jhi Il Ih a
def btR (model : ℕ) (jlo jhi : ℤ) (Il Ih : Array SI) (a : ℕ) : SI := SI.ofInt a * btX jlo jhi + btU model Il Ih a
def btR1 (model : ℕ) (jlo jhi : ℤ) (Il Ih : Array SI) (a : ℕ) : SI :=
  -(SI.ofInt a * btX jlo jhi * btX jlo jhi) + btU1 model jlo jhi Il Ih a
def btR2 (model : ℕ) (jlo jhi : ℤ) (Il Ih : Array SI) (a : ℕ) : SI :=
  (2 : SI) * SI.ofInt a * btX jlo jhi * btX jlo jhi * btX jlo jhi + btU2 model jlo jhi Il Ih a
def btR3 (model : ℕ) (jlo jhi : ℤ) (Il Ih : Array SI) (a : ℕ) : SI :=
  -((6 : SI) * SI.ofInt a * btX jlo jhi * btX jlo jhi * btX jlo jhi * btX jlo jhi) + btU3 model jlo jhi Il Ih a

theorem besselTab_eq (model : ℕ) (jlo jhi : ℤ) (Il Ih : Array SI) (nmax : ℕ) :
    besselTab model jlo jhi Il Ih nmax = ⟨(List.map (btK model jlo jhi Il Ih) (List.range' 0 (nmax + 1))).toArray,
      (List.map (btWc model jlo jhi Il Ih) (List.range' 0 (nmax + 1))).toArray,
      (List.map (btR model jlo jhi Il Ih) (List.range' 0 (nmax + 1))).toArray,
      (List.map (btR1 model jlo jhi Il Ih) (List.range' 0 (nmax + 1))).toArray,
      (List.map (btR2 model jlo jhi Il Ih) (List.range' 0 (nmax + 1))).toArray,
      (List.map (btR3 model jlo jhi Il Ih) (List.range' 0 (nmax + 1))).toArray⟩ := by
  simp only [besselTab, Id.run, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, tsub_zero,
    add_tsub_cancel_right, Nat.div_one, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, pure_bind]
  rw [foldl_btab]
  simp only [List.foldl_push_eq_append, List.append_toArray, List.nil_append] <;> rfl

/-! ### enclosures -/

/-- the hull of two intervals holds every value between a member of the second and a member of the first -/
theorem mem_hull_between' {A B : SI} {a b x : ℝ} (hA : A.Mem a) (hB : B.Mem b) (h1 : b ≤ x) (h2 : x ≤ a) :
    (SI.hull A B).Mem x := by
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  obtain ⟨_, a2⟩ := hA
  obtain ⟨b1, _⟩ := hB
  constructor
  · show ((min A.lo B.lo : ℤ) : ℝ) ≤ x * 2 ^ Q
    have : (min A.lo B.lo : ℝ) ≤ B.lo := min_le_right _ _
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right h1 hQ.le]
  · show x * 2 ^ Q ≤ ((max A.hi B.hi : ℤ) : ℝ)
    have : (A.hi : ℝ) ≤ max (A.hi : ℝ) B.hi := le_max_left _ _
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right h2 hQ.le]

/-- one packed pair encloses I_i(J) = (J/2) k_{i-1}(J) (model 4, i ≥ 1) -/
theorem mem_I_of_pair {d : PackedData} {J : ℝ} (i : ℕ) (hE : G2Num.Link.PairsEncl 4 (unpackI d) J)
    (hidx : 2 * i + 1 < (unpackI d).size) (hi : 1 ≤ i) : ((pairsSI d)[i]!).Mem (J / 2 * kConc 4 (i - 1) J) := by
  have hb := hE i hidx (Or.inr hi)
  have hdat : G2Num.Link.besselDatum 4 i J = J / 2 * kConc 4 (i - 1) J := by
    unfold G2Num.Link.besselDatum
    rw [if_neg (by norm_num)]
  rw [hdat] at hb
  rw [pairsSI_get d hidx]
  exact mem_pair_of hb.1 hb.2

/-- the ratio of two packed pairs encloses u_l(J) = k_{l+1}(J)/k_l(J) -/
theorem mem_u_of_pairs {d : PackedData} {J : ℝ} (l : ℕ) (hE : G2Num.Link.PairsEncl 4 (unpackI d) J)
    (hidx : 2 * (l + 2) + 1 < (unpackI d).size) (hJ : 0 < J) :
    ((pairsSI d)[l + 2]! / (pairsSI d)[l + 1]!).Mem (uF l J) := by
  have h2 : ((pairsSI d)[l + 2]!).Mem (J / 2 * kConc 4 (l + 1) J) := mem_I_of_pair (l + 2) hE hidx (by omega)
  have h1 : ((pairsSI d)[l + 1]!).Mem (J / 2 * kConc 4 l J) := mem_I_of_pair (l + 1) hE (by omega) (by omega)
  have hk0 := kConc_pos (N := 4) (by norm_num) l hJ
  have hk1 := kConc_pos (N := 4) (by norm_num) (l + 1) hJ
  have e : J / 2 * kConc 4 (l + 1) J / (J / 2 * kConc 4 l J) = uF l J := by
    unfold uF
    field_simp
  have hq : |J / 2 * kConc 4 (l + 1) J / (J / 2 * kConc 4 l J)| ≤ 2 ^ Q * 2 ^ Q * 2 ^ Q := by
    rw [e]
    have hu1 : uF l J < 1 := (div_lt_one hk0).mpr (kConc_succ_lt 4 (by norm_num) l hJ)
    have hu0 : 0 < uF l J := div_pos hk1 hk0
    rw [abs_of_pos hu0]
    have hq1 : (1 : ℝ) ≤ 2 ^ Q := one_le_pow₀ (by norm_num)
    have : (1 : ℝ) ≤ 2 ^ Q * 2 ^ Q * 2 ^ Q :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hq1 hq1) hq1
    linarith
  have hm := SI.mem_div_gen h2 h1 hq
  rw [e] at hm
  exact hm

/-- an enclosure of u_l(J) divided by the point J encloses w_l(J) -/
theorem mem_w_of_u {U : SI} {jQ : ℤ} {J : ℝ} {l : ℕ} (hU : U.Mem (uF l J)) (hjQ : (jQ : ℝ) = J * 2 ^ Q) (hjpos : 0 < jQ) :
    (U / SI.pt jQ).Mem (wF l J) := by
  have hJm : (SI.pt jQ).Mem J := by
    have := SI.mem_pt jQ
    have e : (jQ : ℝ) / 2 ^ Q = J := by rw [hjQ]; field_simp
    rwa [e] at this
  exact SI.mem_div hU hJm (Or.inl (by show 0 < jQ; exact hjpos))

theorem mem_one_SI : (1 : SI).Mem 1 := by
  have := SI.mem_ofInt 1; norm_num at this; exact this
theorem mem_two_SI : (2 : SI).Mem 2 := by
  have := SI.mem_ofInt 2; norm_num at this; exact this
theorem mem_six_SI : (6 : SI).Mem 6 := by
  have := SI.mem_ofInt 6; norm_num at this; exact this

/-- the rate columns at label l over [jlo, jhi] (model 4): from the endpoint ratio enclosures to r_l and its derivatives -/
theorem bt_rate_mem {jlo jhi : ℤ} {Il Ih : Array SI} {Jl Jh J : ℝ} (l : ℕ)
    (hjl : (jlo : ℝ) = Jl * 2 ^ Q) (hjh : (jhi : ℝ) = Jh * 2 ^ Q) (hJl : 0 < Jl) (hjlo : 0 < jlo) (hjhi : 0 < jhi)
    (hJ1 : Jl ≤ J) (hJ2 : J ≤ Jh)
    (hUl : (Il[l + 2]! / Il[l + 1]!).Mem (uF l Jl)) (hUh : (Ih[l + 2]! / Ih[l + 1]!).Mem (uF l Jh)) :
    (btR 4 jlo jhi Il Ih l).Mem (rate 4 l J) ∧ (btR1 4 jlo jhi Il Ih l).Mem (deriv (rate 4 l) J) ∧
      (btR2 4 jlo jhi Il Ih l).Mem (deriv (deriv (rate 4 l)) J) ∧
      (btR3 4 jlo jhi Il Ih l).Mem (deriv (deriv (deriv (rate 4 l))) J) := by
  have hJ : 0 < J := lt_of_lt_of_le hJl hJ1
  have hJh : 0 < Jh := lt_of_lt_of_le hJ hJ2
  have h2Q : (0 : ℝ) < 2 ^ Q := by positivity
  -- x = 1/J
  have hx : (btX jlo jhi).Mem J⁻¹ := by
    have hm : (⟨jlo, jhi⟩ : SI).Mem J := by
      constructor
      · show (jlo : ℝ) ≤ J * 2 ^ Q
        rw [hjl]; exact mul_le_mul_of_nonneg_right hJ1 h2Q.le
      · show J * 2 ^ Q ≤ (jhi : ℝ)
        rw [hjh]; exact mul_le_mul_of_nonneg_right hJ2 h2Q.le
    have := SI.mem_inv hm (Or.inl (by show 0 < jlo; exact hjlo))
    rw [one_div] at this
    exact this
  have hnu : btNu 4 l = l + 1 := rfl
  -- u and w over the interval
  have hU : (btU 4 Il Ih l).Mem (uF l J) := by
    unfold btU; rw [hnu]
    exact mem_hull_between hUl hUh ((uF_strictMonoOn l).monotoneOn (Set.mem_Ioi.mpr hJl) (Set.mem_Ioi.mpr hJ) hJ1)
      ((uF_strictMonoOn l).monotoneOn (Set.mem_Ioi.mpr hJ) (Set.mem_Ioi.mpr hJh) hJ2)
  have hW : (btW 4 jlo jhi Il Ih l).Mem (wF l J) := by
    unfold btW; rw [hnu]
    exact mem_hull_between' (mem_w_of_u hUl hjl hjlo) (mem_w_of_u hUh hjh hjhi)
      ((wF_strictAntiOn l).antitoneOn (Set.mem_Ioi.mpr hJ) (Set.mem_Ioi.mpr hJh) hJ2)
      ((wF_strictAntiOn l).antitoneOn (Set.mem_Ioi.mpr hJl) (Set.mem_Ioi.mpr hJ) hJ1)
  -- the constants
  have hc1 : (btC1 4 l).Mem (2 * (l : ℝ) + 3) := by
    have e : (2 * (l : ℝ) + 3) = ((2 * ((l + 1 : ℕ) : ℤ) + 1 : ℤ) : ℝ) := by push_cast; ring
    rw [e]; exact SI.mem_ofInt _
  have hc2 : (btC2 4 l).Mem (2 * (l : ℝ) + 4) := by
    have e : (2 * (l : ℝ) + 4) = ((2 * ((l + 1 : ℕ) : ℤ) + 2 : ℤ) : ℝ) := by push_cast; ring
    rw [e]; exact SI.mem_ofInt _
  have hli : (SI.ofInt (l : ℤ)).Mem (l : ℝ) := by
    have := SI.mem_ofInt (l : ℤ); push_cast at this; exact this
  -- the Riccati columns
  have hU1 : (btU1 4 jlo jhi Il Ih l).Mem (U1F l J) := by
    unfold btU1 U1F
    exact SI.mem_sub (SI.mem_sub mem_one_SI (SI.mem_mul hc1 hW)) (SI.mem_mul hU hU)
  have hW1 : (btW1 4 jlo jhi Il Ih l).Mem (W1F l J) := by
    unfold btW1 W1F
    exact SI.mem_mul (SI.mem_sub (SI.mem_sub mem_one_SI (SI.mem_mul hc2 hW)) (SI.mem_mul hU hU)) hx
  have hU2 : (btU2 4 jlo jhi Il Ih l).Mem (U2F l J) := by
    unfold btU2 U2F
    exact SI.mem_sub (SI.mem_neg (SI.mem_mul hc1 hW1)) (SI.mem_mul (SI.mem_mul mem_two_SI hU) hU1)
  have hW2 : (btW2 4 jlo jhi Il Ih l).Mem (W2F l J) := by
    unfold btW2 W2F
    exact SI.mem_mul (SI.mem_sub hU2 (SI.mem_mul mem_two_SI hW1)) hx
  have hU3 : (btU3 4 jlo jhi Il Ih l).Mem (U3F l J) := by
    unfold btU3 U3F
    exact SI.mem_sub (SI.mem_sub (SI.mem_neg (SI.mem_mul hc1 hW2)) (SI.mem_mul (SI.mem_mul mem_two_SI hU1) hU1))
      (SI.mem_mul (SI.mem_mul mem_two_SI hU) hU2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold btR; rw [rate_eq l hJ]
    exact SI.mem_add (SI.mem_mul hli hx) hU
  · unfold btR1; rw [deriv_rate l hJ]
    exact SI.mem_add (SI.mem_neg (SI.mem_mul (SI.mem_mul hli hx) hx)) hU1
  · unfold btR2; rw [deriv_rate1 l hJ]
    exact SI.mem_add (SI.mem_mul (SI.mem_mul (SI.mem_mul (SI.mem_mul mem_two_SI hli) hx) hx) hx) hU2
  · unfold btR3; rw [deriv_rate2 l hJ]
    exact SI.mem_add (SI.mem_neg (SI.mem_mul (SI.mem_mul (SI.mem_mul (SI.mem_mul (SI.mem_mul mem_six_SI hli) hx) hx) hx) hx))
      hU3

/-! ### L5.1: the rate columns over the interval -/

theorem bessel_r_holds : stmt_bessel_r := by
  intro iv cf hH l hl J hJ
  obtain ⟨hmod, ⟨⟨he, hhe, _, hsz⟩, hlo, hhi, _⟩, _, _, hpos, hcf⟩ := hH
  have hAE : cf.AE = iv.L + 59 := by unfold Cfg.AE; omega
  rw [if_neg (by omega)] at hsz
  obtain ⟨hszl, hszi, _⟩ := hsz
  rw [hmod] at hlo hhi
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
  have hcols := besselTab_eq iv.model (J0Q iv - hQ iv) (J0Q iv + hQ iv) (pairsSI iv.iLo) (pairsSI iv.iHi) cf.AE
  have hl' : l < cf.AE + 1 := by omega
  unfold BIof
  rw [hcols]
  dsimp only
  rw [getElem!_map_range' _ hl', getElem!_map_range' _ hl', getElem!_map_range' _ hl', getElem!_map_range' _ hl', hmod]
  have hUl := mem_u_of_pairs l hlo (by omega) hJl
  have hUh := mem_u_of_pairs l hhi (by omega) hJh
  exact bt_rate_mem l (jlo := J0Q iv - hQ iv) (jhi := J0Q iv + hQ iv) (by push_cast; rw [hcl, hch]; ring)
    (by push_cast; rw [hcl, hch]; ring) hJl hpos (by omega) hJ.1 hJ.2 hUl hUh

end G2Num.L5
