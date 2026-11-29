/-
G2Num.L5Stmts (statements only; design (a) of milestone 18,: the L5 boundary statements for core
5c (G2Num.PilotFullCore5c), model 4 (N = 4), stated against frozen definitions so that the proofs cite TriMode, VecMode
and Trunc7 instead of restating them. The data preparation of checkInterval (J0, h at scale 2^Q, the Bessel tables B0 and BI, the k
table ks, the truncation constants tc) is mirrored by J0Q, hQ, pairsSI, B0of, BIof, ksOf, tcOf (the same terms as in the core).
- L5.1 Bessel data: BI encloses k_l, the rate r_l = k_l'/k_l and its first three derivatives at every J of the interval; B0 the
  same at J0 (with W_l = (l + 1) k_l); ks[l] encloses k_l(J0 + h).
- L5.4 truncation constants: τ∞ ≥ e^{2J} κ_Q^tri (TriMode norm_QL_S0_QL_le_tri and the T_X, T_Y, T_XY forms), c ≥ e^{2J}
  (k_0³ κ_Q^tri)^{1/2} (norm_QL_S0_PL_le_tri, …), |Q b| ≤ Qb (norm_QL_bvec_sq_adm4), (Σ_τ |Q R_τ K^{1/2} V 1|²)^{1/2} ≤ RQb
  (norm_QL_RKhalf_V_sq_adm4), r_l (k_l/k_{L+1})^{1/2} ≤ r_Q for l > L (rate_sqrt_kS_le_tri).
The N = 3 forms (TriN3, VecN3a/b) and the small-J op-mode forms (Trunc7) are recorded in and follow in their
own modules.
-/
import G2Num.LinkStmts5c
import G2Num.IVecSound5c
import G2S4a.TriMode
import G2S4a.ZonalSum

noncomputable section

namespace G2Num.L5

open G2S4a G2Kernel G2Num.PilotF5c

/-- J0 of a core-5c interval at scale 2^Q (checkInterval's J0) -/
def J0Q (iv : IvData) : Int := (iv.j0Num : Int) * ((2 ^ (Q - iv.j0Exp) : Nat) : Int)

/-- h at scale 2^Q (checkInterval's hq) -/
def hQ (iv : IvData) : Int := (iv.hNum : Int) * ((2 ^ (Q - iv.hExp) : Nat) : Int)

/-- the packed data as intervals (checkInterval's pairsSI) -/
def pairsSI (d : PackedData) : Array SI :=
  let a := unpackI d
  (Array.range (a.size / 2)).map (fun i => (⟨a[2 * i]!, a[2 * i + 1]!⟩ : SI))

/-- the Bessel table at J0 (checkInterval's B0, before the cw scaling of W) -/
def B0of (iv : IvData) (cf : Cfg) : BTab := besselTab iv.model (J0Q iv) (J0Q iv) (pairsSI iv.iMid) (pairsSI iv.iMid) cf.LV

/-- the Bessel table over the interval (checkInterval's BI) -/
def BIof (iv : IvData) (cf : Cfg) : BTab :=
  besselTab iv.model (J0Q iv - hQ iv) (J0Q iv + hQ iv) (pairsSI iv.iLo) (pairsSI iv.iHi) cf.AE

/-- the k table of the truncation constants (checkInterval's ks) -/
def ksOf (iv : IvData) (cf : Cfg) : Array SI :=
  (Array.range (cf.AEX + 1)).map (fun l => if iv.model == 3 then (pairsSI iv.iHi)[l]! else
    (2 : SI) * (pairsSI iv.iHi)[l + 1]! / SI.pt (J0Q iv + hQ iv))

/-- the truncation constants (checkInterval's tc) -/
def tcOf (iv : IvData) (cf : Cfg) : TC :=
  truncConsts iv.model cf (ksOf iv cf) (BIof iv cf) (SI.pt (J0Q iv + hQ iv)) (SI.pt (J0Q iv - hQ iv))

/-- the common hypotheses: a model-4 interval with its data, exponents at most Q, positive lower end, the configuration's L -/
def Hyp4 (iv : IvData) (cf : Cfg) : Prop :=
  iv.model = 4 ∧ G2Num.Link5c.DataOK iv ∧ iv.j0Exp ≤ Q ∧ iv.hExp ≤ Q ∧ 0 < J0Q iv - hQ iv ∧ cf.L = iv.L

/-- the interval [J0 - h, J0 + h] of an interval record -/
def Ivl (iv : IvData) : Set ℝ := Set.Icc (G2Num.Link5c.J0F iv - G2Num.Link5c.hF iv) (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv)

/-! ### L5.1 Bessel data -/

/-- BI encloses k_l at every J of the interval -/
def stmt_bessel_k : Prop :=
  ∀ (iv : IvData) (cf : Cfg), Hyp4 iv cf → ∀ l ≤ cf.AE, ∀ J ∈ Ivl iv, ((BIof iv cf).k[l]!).Mem (kConc 4 l J)

/-- BI encloses the rate r_l = k_l'/k_l and its first three derivatives at every J of the interval -/
def stmt_bessel_r : Prop :=
  ∀ (iv : IvData) (cf : Cfg), Hyp4 iv cf → ∀ l ≤ cf.AE, ∀ J ∈ Ivl iv,
    ((BIof iv cf).r[l]!).Mem (rate 4 l J) ∧ ((BIof iv cf).r1[l]!).Mem (deriv (rate 4 l) J) ∧
      ((BIof iv cf).r2[l]!).Mem (deriv (deriv (rate 4 l)) J) ∧ ((BIof iv cf).r3[l]!).Mem (deriv (deriv (deriv (rate 4 l))) J)

/-- B0 encloses k_l, W_l = (l + 1) k_l, r_l and its derivatives at J0 -/
def stmt_bessel_J0 : Prop :=
  ∀ (iv : IvData) (cf : Cfg), Hyp4 iv cf → ∀ l ≤ cf.LV,
    ((B0of iv cf).k[l]!).Mem (kConc 4 l (G2Num.Link5c.J0F iv)) ∧
      ((B0of iv cf).W[l]!).Mem (((l : ℝ) + 1) * kConc 4 l (G2Num.Link5c.J0F iv)) ∧
      ((B0of iv cf).r[l]!).Mem (rate 4 l (G2Num.Link5c.J0F iv)) ∧
      ((B0of iv cf).r1[l]!).Mem (deriv (rate 4 l) (G2Num.Link5c.J0F iv)) ∧
      ((B0of iv cf).r2[l]!).Mem (deriv (deriv (rate 4 l)) (G2Num.Link5c.J0F iv))

/-- ks[l] encloses k_l(J0 + h) -/
def stmt_ks : Prop :=
  ∀ (iv : IvData) (cf : Cfg), Hyp4 iv cf → ∀ l ≤ cf.AEX,
    ((ksOf iv cf)[l]!).Mem (kConc 4 l (G2Num.Link5c.J0F iv + G2Num.Link5c.hF iv))

/-! ### L5.4 truncation constants (tri and vec modes; the proofs cite the authors) -/

/-- τ∞ bounds e^{2J} κ_Q^tri (TriMode: ‖Q S0 Q‖, ‖Q T_X Q‖, ‖Q T_Y Q‖, ‖Q T_XY Q‖ ≤ e^{2J} κ_Q^tri) -/
def stmt_tauInf : Prop :=
  ∀ (iv : IvData) (cf : Cfg), Hyp4 iv cf → (tcOf iv cf).ok = true → ∀ J ∈ Ivl iv,
    Real.exp (2 * J) * kapQtri 4 J iv.L ≤ ((tcOf iv cf).tauInf : ℝ) / 2 ^ Q

/-- c bounds e^{2J} (k_0³ κ_Q^tri)^{1/2} (TriMode: ‖Q S0 P‖ and the T_X, T_Y, T_XY forms) -/
def stmt_cQ : Prop :=
  ∀ (iv : IvData) (cf : Cfg), Hyp4 iv cf → (tcOf iv cf).ok = true → ∀ J ∈ Ivl iv,
    Real.exp (2 * J) * Real.sqrt (kConc 4 0 J ^ 3 * kapQtri 4 J iv.L) ≤ ((tcOf iv cf).cQ : ℝ) / 2 ^ Q

/-- |Q b| ≤ Qb (TriMode norm_QL_bvec_sq_adm4) -/
def stmt_Qb : Prop :=
  ∀ (iv : IvData) (cf : Cfg), Hyp4 iv cf → (tcOf iv cf).ok = true → ∀ J ∈ Ivl iv,
    ‖QL 4 iv.L (bvec 4 J)‖ ≤ ((tcOf iv cf).Qb : ℝ) / 2 ^ Q

/-- (Σ_τ |Q R_τ K^{1/2} V 1|²)^{1/2} ≤ RQb (TriMode norm_QL_RKhalf_V_sq_adm4) -/
def stmt_RQb : Prop :=
  ∀ (iv : IvData) (cf : Cfg), Hyp4 iv cf → (tcOf iv cf).ok = true → ∀ J ∈ Ivl iv,
    Real.sqrt (∑ τ : Fin 3, ‖QL 4 iv.L (RKhalf 4 J τ (Vop 4 J (one 4)))‖ ^ 2) ≤ ((tcOf iv cf).RQb : ℝ) / 2 ^ Q

/-- r_l (k_l / k_{L+1})^{1/2} ≤ r_Q for every label l > L (VecMode3 rate_sqrt_kS_le_tri) -/
def stmt_rQ : Prop :=
  ∀ (iv : IvData) (cf : Cfg), Hyp4 iv cf → (tcOf iv cf).ok = true → ∀ J ∈ Ivl iv, ∀ l : ℕ, iv.L + 1 ≤ l →
    rate 4 l J * Real.sqrt (kConc 4 l J / kConc 4 (iv.L + 1) J) ≤ ((tcOf iv cf).rQ : ℝ) / 2 ^ Q

end G2Num.L5
