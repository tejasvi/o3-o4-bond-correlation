/-
G2S1.W2cPyN3 (generated 3): the formulas of W2c boxes (the
transcription of records/weak_coupling/enclosures.py) as named real functions of the input list ρ, one def per named or shared node
of the generator's DAG (inputs: nthR ρ i; constants: cq n d = n/d as in Ex.eval), and the unfolding identities e_X.eval ρ = bx_X ρ.
-/
import G2Num.WeakW2cN3

set_option maxRecDepth 200000

noncomputable section

namespace G2S1W.PyN3

open G2Num

/-- a constant of the DAG, as Ex.eval reads `cst n d` -/
def cq (n : ℤ) (d : ℕ) : ℝ := (n : ℝ) / (d : ℝ)

def Ar (ρ : List ℝ) : ℝ :=
  (((nthR ρ 2) - (nthR ρ 5)) * (cq (1) 2))

def Br (ρ : List ℝ) : ℝ :=
  ((((cq (3) 1) * (nthR ρ 5)) - (nthR ρ 2)) * (cq (1) 2))

def e_h1 (ρ : List ℝ) : ℝ :=
  ((((cq (6) 1) * (Ar ρ)) + ((cq (2) 1) * (Br ρ))) + ((nthR ρ 1) * ((((cq (9) 1) * ((Ar ρ) ^ 2)) + (((cq (6) 1) * (Ar ρ)) * (Br ρ))) + ((cq (3) 1) * ((Br ρ) ^ 2)))))

def k0 (ρ : List ℝ) : ℝ :=
  ((cq (1) 1) + ((nthR ρ 1) * (nthR ρ 2)))

def b2kw2 (ρ : List ℝ) : ℝ :=
  (((cq (3) 1) * ((k0 ρ) ^ 3)) * ((nthR ρ 3) ^ 4))

def k1w (ρ : List ℝ) : ℝ :=
  (((nthR ρ 3) ^ 2) * (k0 ρ))

def Z (ρ : List ℝ) : ℝ :=
  (((nthR ρ 1) * (k1w ρ)) * ((cq (1) 1) + (((cq (3) 5) * (nthR ρ 0)) * (nthR ρ 7))))

def den (ρ : List ℝ) : ℝ :=
  (((k0 ρ) ^ 5) - (Z ρ))

def sw (ρ : List ℝ) : ℝ :=
  ((e_h1 ρ) - (((nthR ρ 1) * (b2kw2 ρ)) * ((den ρ))⁻¹))

def e_hp (ρ : List ℝ) : ℝ :=
  ((((nthR ρ 2) + ((cq (3) 1) * (nthR ρ 5))) + ((((cq (3) 1) * (nthR ρ 1)) * (nthR ρ 2)) * (nthR ρ 5))) + ((cq (3) 1) * ((nthR ρ 3) ^ 2)))

def a2kw (ρ : List ℝ) : ℝ :=
  (((cq (6) 1) * ((k0 ρ) ^ 5)) * ((nthR ρ 3) ^ 2))

def pw (ρ : List ℝ) : ℝ :=
  ((e_hp ρ) - ((a2kw ρ) * ((den ρ))⁻¹))

def s2 (ρ : List ℝ) : ℝ :=
  (Real.sqrt (cq (2) 1))

def m2 (ρ : List ℝ) : ℝ :=
  ((cq (1) 3) + ((nthR ρ 1) * (nthR ρ 5)))

def omJ (ρ : List ℝ) : ℝ :=
  ((((s2 ρ) * (cq (3) 1)) * (nthR ρ 3)) * (m2 ρ))

def abkJ3 (ρ : List ℝ) : ℝ :=
  ((((s2 ρ) * (cq (3) 1)) * ((k0 ρ) ^ 4)) * ((nthR ρ 3) ^ 3))

def qJ (ρ : List ℝ) : ℝ :=
  ((omJ ρ) - (((nthR ρ 1) * (abkJ3 ρ)) * ((den ρ))⁻¹))

def bx_t2e (ρ : List ℝ) : ℝ :=
  (((sw ρ) - (pw ρ)) * (((cq (2) 1) * (qJ ρ)))⁻¹)

def aw (ρ : List ℝ) : ℝ :=
  (((Real.sqrt (cq (6) 1)) * ((k0 ρ) ^ 3)) * ((nthR ρ 3) ^ 2))

def sN (ρ : List ℝ) : ℝ :=
  (Real.sqrt (cq (3) 1))

def bJ3 (ρ : List ℝ) : ℝ :=
  (((sN ρ) * ((k0 ρ) ^ 2)) * ((nthR ρ 3) ^ 3))

def bx_psi0w (ρ : List ℝ) : ℝ :=
  ((Real.sqrt (((aw ρ) ^ 2) + (((nthR ρ 0) ^ 2) * ((bJ3 ρ) ^ 2)))) * ((den ρ))⁻¹)

def u_rho (ρ : List ℝ) : ℝ :=
  ((((nthR ρ 5) - (nthR ρ 4)) * ((nthR ρ 3))⁻¹) - ((nthR ρ 3) * ((k0 ρ))⁻¹))

def mu1 (ρ : List ℝ) : ℝ :=
  ((cq (1) 1) + ((nthR ρ 1) * (nthR ρ 9)))

def k1_ (ρ : List ℝ) : ℝ :=
  ((nthR ρ 1) * (k1w ρ))

def h1 (ρ : List ℝ) : ℝ :=
  ((cq (1) 1) + ((nthR ρ 1) * (e_h1 ρ)))

def hp (ρ : List ℝ) : ℝ :=
  ((cq (1) 1) + ((nthR ρ 1) * (e_hp ρ)))

def om (ρ : List ℝ) : ℝ :=
  ((nthR ρ 0) * (omJ ρ))

def det (ρ : List ℝ) : ℝ :=
  ((((mu1 ρ) - ((k1_ ρ) * (hp ρ))) * ((mu1 ρ) - ((k1_ ρ) * (h1 ρ)))) - (((k1_ ρ) ^ 2) * ((om ρ) ^ 2)))

def betaw (ρ : List ℝ) : ℝ :=
  (((((mu1 ρ) - ((k1_ ρ) * (h1 ρ))) * (aw ρ)) + (((((nthR ρ 1) * (nthR ρ 1)) * (k1w ρ)) * (omJ ρ)) * (bJ3 ρ))) * (((s2 ρ) * (det ρ)))⁻¹)

def gamJ3 (ρ : List ℝ) : ℝ :=
  ((((((nthR ρ 1) * (k1w ρ)) * (omJ ρ)) * (aw ρ)) + (((mu1 ρ) - ((k1_ ρ) * (hp ρ))) * (bJ3 ρ))) * ((det ρ))⁻¹)

def N1 (ρ : List ℝ) : ℝ :=
  ((cq (1) 1) * ((Real.sqrt (((cq (1) 1) + ((cq (2) 1) * (((nthR ρ 1) * (betaw ρ)) ^ 2))) + ((((nthR ρ 1) * (nthR ρ 0)) * (gamJ3 ρ)) ^ 2))))⁻¹)

def u_N (ρ : List ℝ) : ℝ :=
  ((((-(N1 ρ)) * (nthR ρ 1)) * (((cq (2) 1) * ((betaw ρ) ^ 2)) + ((nthR ρ 1) * ((gamJ3 ρ) ^ 2)))) * ((((cq (1) 1) * ((N1 ρ))⁻¹) + (cq (1) 1)))⁻¹)

def x512 (ρ : List ℝ) : ℝ :=
  ((cq (1) 1) + ((nthR ρ 1) * (u_rho ρ)))

def X1 (ρ : List ℝ) : ℝ :=
  ((((-((k0 ρ) ^ 3)) * (k1w ρ)) * ((((hp ρ) * ((mu1 ρ) - ((k1_ ρ) * (h1 ρ)))) + ((k1_ ρ) * ((om ρ) ^ 2))) + (((((mu1 ρ) * (nthR ρ 1)) * (omJ ρ)) * (bJ3 ρ)) * ((aw ρ))⁻¹))) * (((mu1 ρ) * (det ρ)))⁻¹)

def Bm1_w (ρ : List ℝ) : ℝ :=
  (((((nthR ρ 2) * (((cq (3) 1) + (((cq (3) 1) * (nthR ρ 1)) * (nthR ρ 2))) + (((nthR ρ 1) ^ 2) * ((nthR ρ 2) ^ 2)))) - (nthR ρ 9)) * ((mu1 ρ))⁻¹) - (X1 ρ))

def beta0 (ρ : List ℝ) : ℝ :=
  ((sN ρ) * (cq (1) 9))

def u_beta (ρ : List ℝ) : ℝ :=
  (((sN ρ) * ((((nthR ρ 3) ^ 2) * (Bm1_w ρ)) + ((nthR ρ 4) * ((nthR ρ 3) + (cq (1) 3))))) * ((beta0 ρ))⁻¹)

def x518 (ρ : List ℝ) : ℝ :=
  ((x512 ρ) * ((cq (1) 1) + ((nthR ρ 1) * (u_N ρ))))

def sig_w2 (ρ : List ℝ) : ℝ :=
  (((N1 ρ) ^ 2) * (((betaw ρ) ^ 2) + ((nthR ρ 1) * ((gamJ3 ρ) ^ 2))))

def u_sig (ρ : List ℝ) : ℝ :=
  (((cq (-2) 1) * (nthR ρ 1)) * (sig_w2 ρ))

def x524 (ρ : List ℝ) : ℝ :=
  ((x518 ρ) * ((cq (1) 1) + ((nthR ρ 1) * (u_beta ρ))))

def u_cc2 (ρ : List ℝ) : ℝ :=
  (((nthR ρ 12) + (nthR ρ 14)) + (((nthR ρ 1) * (nthR ρ 12)) * (nthR ρ 14)))

def inner2 (ρ : List ℝ) : ℝ :=
  (((((u_rho ρ) + ((u_N ρ) * (x512 ρ))) + ((u_beta ρ) * (x518 ρ))) + ((u_sig ρ) * (x524 ρ))) + ((u_cc2 ρ) * ((x524 ρ) * ((cq (1) 1) + ((nthR ρ 1) * (u_sig ρ))))))

def x539 (ρ : List ℝ) : ℝ :=
  ((cq (1) 1) + ((nthR ρ 1) * (u_rho ρ)))

def x545 (ρ : List ℝ) : ℝ :=
  ((x539 ρ) * ((cq (1) 1) + ((nthR ρ 1) * (u_N ρ))))

def x551 (ρ : List ℝ) : ℝ :=
  ((x545 ρ) * ((cq (1) 1) + ((nthR ρ 1) * (u_beta ρ))))

def u_cc4 (ρ : List ℝ) : ℝ :=
  (((nthR ρ 13) + (nthR ρ 15)) + (((nthR ρ 1) * (nthR ρ 13)) * (nthR ρ 15)))

def inner4 (ρ : List ℝ) : ℝ :=
  (((((u_rho ρ) + ((u_N ρ) * (x539 ρ))) + ((u_beta ρ) * (x545 ρ))) + ((u_sig ρ) * (x551 ρ))) + ((u_cc4 ρ) * ((x551 ρ) * ((cq (1) 1) + ((nthR ρ 1) * (u_sig ρ))))))

def Pp (ρ : List ℝ) : ℝ :=
  (((((cq (1) 1) + ((nthR ρ 1) * (u_rho ρ))) * ((cq (1) 1) + ((nthR ρ 1) * (u_N ρ)))) * ((cq (1) 1) + ((nthR ρ 1) * (u_beta ρ)))) * ((cq (1) 1) + ((nthR ρ 1) * (u_sig ρ))))

def nu4 (ρ : List ℝ) : ℝ :=
  ((cq (1) 1) + ((nthR ρ 1) * (nthR ρ 15)))

def nu2 (ρ : List ℝ) : ℝ :=
  ((cq (1) 1) + ((nthR ρ 1) * (nthR ρ 14)))

def S_J (ρ : List ℝ) : ℝ :=
  ((((nu4 ρ) * (nthR ρ 11)) - ((nu2 ρ) * (nthR ρ 10))) * (cq (1) 2))

def Jrho (ρ : List ℝ) : ℝ :=
  (((m2 ρ) * ((nthR ρ 3))⁻¹) - (((nthR ρ 1) * (nthR ρ 3)) * ((k0 ρ))⁻¹))

def pref0 (ρ : List ℝ) : ℝ :=
  ((((cq (2) 1) * (Jrho ρ)) * (N1 ρ)) * ((beta0 ρ))⁻¹)

def cos2 (ρ : List ℝ) : ℝ :=
  ((cq (1) 1) + ((nthR ρ 1) * (nthR ρ 12)))

def cos4 (ρ : List ℝ) : ℝ :=
  ((cq (1) 1) + ((nthR ρ 1) * (nthR ρ 13)))

def gam_term (ρ : List ℝ) : ℝ :=
  ((((pref0 ρ) * (gamJ3 ρ)) * ((cq (1) 1) - (((nthR ρ 1) * (nthR ρ 1)) * (sig_w2 ρ)))) * (((((nu2 ρ) * (cos2 ρ)) - ((nu4 ρ) * (cos4 ρ))) * ((s2 ρ))⁻¹) + (((nthR ρ 0) * (((nu2 ρ) * (nthR ρ 10)) + ((nu4 ρ) * (nthR ρ 11)))) * ((s2 ρ))⁻¹)))

def pp_term (ρ : List ℝ) : ℝ :=
  ((((-(pref0 ρ)) * ((nthR ρ 0) ^ 3)) * (sig_w2 ρ)) * (((cq (2) 1) * (nthR ρ 19)) * (cq (272188377807) 1000000000000)))

def bx_dpd (ρ : List ℝ) : ℝ :=
  (((((nthR ρ 0) * ((inner2 ρ) + (inner4 ρ))) + (((cq (2) 1) * (Pp ρ)) * (S_J ρ))) + (gam_term ρ)) + (pp_term ρ))

def bp (ρ : List ℝ) : ℝ :=
  ((betaw ρ) * ((cq (1) 1) - ((((cq (2) 1) * (nthR ρ 1)) * (nthR ρ 1)) * (sig_w2 ρ))))

def dcos_J (ρ : List ℝ) : ℝ :=
  ((((nthR ρ 16) * (nthR ρ 0)) * (cq (11260236241775126857969) 1000000000000000000000000)) * (cq (1) 2))

def term_b (ρ : List ℝ) : ℝ :=
  ((bp ρ) * ((((((nthR ρ 17) * ((nthR ρ 0) ^ 3)) * (cq (74086513013206170129249) 1000000000000000000000000)) * (cq (1) 1)) * ((s2 ρ))⁻¹) + (((nu4 ρ) * ((dcos_J ρ) - ((nthR ρ 10) + (nthR ρ 11)))) * (cq (1) 2))))

def sinth2 (ρ : List ℝ) : ℝ :=
  (((cos2 ρ) + ((nthR ρ 0) * (nthR ρ 10))) * ((s2 ρ))⁻¹)

def costh4 (ρ : List ℝ) : ℝ :=
  (((cos4 ρ) - ((nthR ρ 0) * (nthR ρ 11))) * ((s2 ρ))⁻¹)

def term_g (ρ : List ℝ) : ℝ :=
  (((gamJ3 ρ) * ((cq (1) 1) - (((nthR ρ 1) * (nthR ρ 1)) * (sig_w2 ρ)))) * (((nu2 ρ) * (sinth2 ρ)) + ((nu4 ρ) * (costh4 ρ))))

def term_p (ρ : List ℝ) : ℝ :=
  (((-((nthR ρ 0) ^ 3)) * (sig_w2 ρ)) * (((cq (2) 1) * (nthR ρ 18)) * (cq (272188377807) 1000000000000)))

def bx_dmd (ρ : List ℝ) : ℝ :=
  ((pref0 ρ) * (((term_b ρ) + (term_g ρ)) + (term_p ρ)))

def bx_d2 (ρ : List ℝ) : ℝ :=
  (((bx_dpd ρ) + (bx_dmd ρ)) * (cq (1) 2))

def bx_d4 (ρ : List ℝ) : ℝ :=
  (((bx_dpd ρ) - (bx_dmd ρ)) * (cq (1) 2))

def T0r (ρ : List ℝ) : ℝ :=
  ((((nthR ρ 3) * ((k0 ρ) ^ 2)) * (sN ρ)) * (((((k0 ρ) * (m2 ρ)) * (betaw ρ)) + ((((nthR ρ 1) * (nthR ρ 3)) * (m2 ρ)) * (gamJ3 ρ))) + (((nthR ρ 1) * ((nthR ρ 3) ^ 2)) * (betaw ρ))))

def A_ (ρ : List ℝ) : ℝ :=
  ((cq (1) 3) + ((nthR ρ 1) * (Ar ρ)))

def Apr (ρ : List ℝ) : ℝ :=
  (((nthR ρ 3) - (nthR ρ 6)) * (cq (1) 2))

def B_ (ρ : List ℝ) : ℝ :=
  ((nthR ρ 1) * (Br ρ))

def Bpr (ρ : List ℝ) : ℝ :=
  ((((cq (3) 1) * (nthR ρ 6)) - (nthR ρ 3)) * (cq (1) 2))

def C101 (ρ : List ℝ) : ℝ :=
  ((((((cq (3) 1) * (A_ ρ)) * (Apr ρ)) + ((Apr ρ) * (B_ ρ))) + ((A_ ρ) * (Bpr ρ))) + ((B_ ρ) * (Bpr ρ)))

def Rest_w (ρ : List ℝ) : ℝ :=
  ((((((((((((((cq (2) 1) * (nthR ρ 3)) * ((k0 ρ) ^ 3)) * (betaw ρ)) * (sN ρ)) * (m2 ρ)) + (((((((cq (2) 1) * (nthR ρ 1)) * ((nthR ρ 3) ^ 2)) * ((k0 ρ) ^ 2)) * (gamJ3 ρ)) * (sN ρ)) * (m2 ρ))) + ((((((cq (2) 1) * (nthR ρ 1)) * ((nthR ρ 3) ^ 3)) * ((k0 ρ) ^ 2)) * (betaw ρ)) * (sN ρ))) + (((((((nthR ρ 1) ^ 2) * ((nthR ρ 3) ^ 2)) * ((k0 ρ) ^ 2)) * ((betaw ρ) ^ 2)) * (cq (3) 1)) * (nthR ρ 6))) + ((((((((cq (2) 1) * ((nthR ρ 1) ^ 3)) * ((nthR ρ 3) ^ 3)) * (k0 ρ)) * (betaw ρ)) * (gamJ3 ρ)) * (cq (3) 1)) * (nthR ρ 6))) + (((((((cq (2) 1) * ((nthR ρ 1) ^ 2)) * ((nthR ρ 3) ^ 3)) * (k0 ρ)) * ((betaw ρ) ^ 2)) * (cq (3) 1)) * (m2 ρ))) + (((((((nthR ρ 1) ^ 3) * ((nthR ρ 3) ^ 2)) * (k0 ρ)) * ((gamJ3 ρ) ^ 2)) * (cq (3) 1)) * (C101 ρ))) + ((((((((cq (2) 1) * ((nthR ρ 1) ^ 2)) * ((nthR ρ 3) ^ 2)) * (k0 ρ)) * (gamJ3 ρ)) * (betaw ρ)) * (cq (3) 1)) * ((m2 ρ) ^ 2))) + (((((((nthR ρ 1) ^ 2) * ((nthR ρ 3) ^ 3)) * (k0 ρ)) * ((betaw ρ) ^ 2)) * (cq (3) 1)) * (m2 ρ)))

def ua0_J3 (ρ : List ℝ) : ℝ :=
  (((N1 ρ) * ((((((((k0 ρ) ^ 4) * (nthR ρ 3)) * ((N1 ρ) ^ 2)) * (nthR ρ 1)) * (((cq (2) 1) * ((betaw ρ) ^ 2)) + ((nthR ρ 1) * ((gamJ3 ρ) ^ 2)))) + (T0r ρ)) - (((N1 ρ) ^ 2) * (Rest_w ρ)))) * ((mu1 ρ))⁻¹)

def D0_J3 (ρ : List ℝ) : ℝ :=
  ((ua0_J3 ρ) + (((Jrho ρ) * (N1 ρ)) * (sig_w2 ρ)))

def cth2 (ρ : List ℝ) : ℝ :=
  (((cos2 ρ) - ((nthR ρ 0) * (nthR ρ 10))) * ((s2 ρ))⁻¹)

def Bt (ρ : List ℝ) : ℝ :=
  ((betaw ρ) * (((sN ρ) * ((nthR ρ 3) ^ 2)))⁻¹)

def caJ (ρ : List ℝ) : ℝ :=
  ((((N1 ρ) ^ 2) * ((((k0 ρ) ^ 4) * (nthR ρ 3)) + ((nthR ρ 1) * (Rest_w ρ)))) * ((mu1 ρ))⁻¹)

def D110_Jw (ρ : List ℝ) : ℝ :=
  (((((((N1 ρ) * (sN ρ)) * (nthR ρ 3)) * (((m2 ρ) * (X1 ρ)) + (((Bt ρ) * ((nthR ρ 3) ^ 2)) * ((k0 ρ))⁻¹))) + (((((Jrho ρ) * (N1 ρ)) * (betaw ρ)) * (nthR ρ 1)) * (sig_w2 ρ))) + (((((((N1 ρ) * (nthR ρ 1)) * ((nthR ρ 3) ^ 2)) * (k0 ρ)) * (cq (3) 1)) * (((((k0 ρ) * (nthR ρ 6)) * (betaw ρ)) + ((((nthR ρ 1) * (nthR ρ 3)) * (nthR ρ 6)) * (gamJ3 ρ))) + (((nthR ρ 3) * (m2 ρ)) * (betaw ρ)))) * ((mu1 ρ))⁻¹)) - (((caJ ρ) * (N1 ρ)) * (betaw ρ)))

def e_k05 (ρ : List ℝ) : ℝ :=
  ((nthR ρ 2) * (((((cq (5) 1) + (((cq (10) 1) * (nthR ρ 1)) * (nthR ρ 2))) + (((cq (10) 1) * ((nthR ρ 1) ^ 2)) * ((nthR ρ 2) ^ 2))) + (((cq (5) 1) * ((nthR ρ 1) ^ 3)) * ((nthR ρ 2) ^ 3))) + (((nthR ρ 1) ^ 4) * ((nthR ρ 2) ^ 4))))

def Y (ρ : List ℝ) : ℝ :=
  (((((nthR ρ 9) - (e_k05 ρ)) + (((((N1 ρ) ^ 2) * (nthR ρ 1)) * (((cq (2) 1) * ((betaw ρ) ^ 2)) + ((nthR ρ 1) * ((gamJ3 ρ) ^ 2)))) * ((k0 ρ) ^ 5))) * ((mu1 ρ))⁻¹) + ((((N1 ρ) ^ 2) * ((k0 ρ) ^ 2)) * (X1 ρ)))

def Rca_w (ρ : List ℝ) : ℝ :=
  ((((N1 ρ) ^ 2) * (Rest_w ρ)) * ((mu1 ρ))⁻¹)

def ua011_J5 (ρ : List ℝ) : ℝ :=
  (((((N1 ρ) * (sN ρ)) * ((nthR ρ 3) ^ 2)) * (((((nthR ρ 3) * ((k0 ρ) ^ 2)) * ((mu1 ρ))⁻¹) * (Y ρ)) - ((Rca_w ρ) * (Bt ρ)))) + (((N1 ρ) * (((((((cq (2) 1) * ((nthR ρ 3) ^ 3)) * (k0 ρ)) * (cq (3) 1)) * (m2 ρ)) * (betaw ρ)) + ((((((nthR ρ 3) ^ 2) * (k0 ρ)) * (cq (3) 1)) * ((m2 ρ) ^ 2)) * (gamJ3 ρ)))) * ((mu1 ρ))⁻¹))

def D011_J5 (ρ : List ℝ) : ℝ :=
  ((ua011_J5 ρ) + ((((Jrho ρ) * (N1 ρ)) * (sig_w2 ρ)) * (betaw ρ)))

def sth2 (ρ : List ℝ) : ℝ :=
  (((cos2 ρ) + ((nthR ρ 0) * (nthR ρ 10))) * ((s2 ρ))⁻¹)

def X2 (ρ : List ℝ) : ℝ :=
  (((-(k1w ρ)) * ((((h1 ρ) * ((mu1 ρ) - ((k1_ ρ) * (hp ρ)))) + ((k1_ ρ) * ((om ρ) ^ 2))) + ((((mu1 ρ) * (omJ ρ)) * (aw ρ)) * ((((sN ρ) * ((k0 ρ) ^ 2)) * ((nthR ρ 3) ^ 3)))⁻¹))) * (((mu1 ρ) * (det ρ)))⁻¹)

def Gt (ρ : List ℝ) : ℝ :=
  ((gamJ3 ρ) * ((((sN ρ) * ((k0 ρ) ^ 2)) * ((nthR ρ 3) ^ 3)))⁻¹)

def D101_w2 (ρ : List ℝ) : ℝ :=
  ((((((((N1 ρ) * (sN ρ)) * ((k0 ρ) ^ 2)) * ((nthR ρ 3) ^ 2)) * (((m2 ρ) * (X2 ρ)) + (((Gt ρ) * ((nthR ρ 3) ^ 2)) * ((k0 ρ))⁻¹))) + (((N1 ρ) * ((((((((nthR ρ 1) * ((nthR ρ 3) ^ 3)) * (k0 ρ)) * (cq (3) 1)) * (nthR ρ 6)) * (betaw ρ)) + ((((((nthR ρ 1) * ((nthR ρ 3) ^ 2)) * (k0 ρ)) * (cq (3) 1)) * (C101 ρ)) * (gamJ3 ρ))) + ((((((nthR ρ 3) ^ 2) * (k0 ρ)) * (cq (3) 1)) * ((m2 ρ) ^ 2)) * (betaw ρ)))) * ((mu1 ρ))⁻¹)) - (((caJ ρ) * (N1 ρ)) * (gamJ3 ρ))) + (((((Jrho ρ) * (N1 ρ)) * (gamJ3 ρ)) * (nthR ρ 1)) * (sig_w2 ρ)))

def dd2 (ρ : List ℝ) : ℝ :=
  ((((((((((cq (2) 1) * (nthR ρ 1)) * (nthR ρ 0)) * (cq (272188377807) 1000000000000)) * (nthR ρ 22)) * (D0_J3 ρ)) + (((((s2 ρ) * (nu2 ρ)) * (cth2 ρ)) * (nthR ρ 0)) * (D110_Jw ρ))) + ((((((s2 ρ) * (nu2 ρ)) * (cth2 ρ)) * (nthR ρ 0)) * (nthR ρ 1)) * (D011_J5 ρ))) + (((((cq (2) 1) * (nu2 ρ)) * (sth2 ρ)) * (nthR ρ 1)) * (D101_w2 ρ))) * ((beta0 ρ))⁻¹)

def bx_d2a (ρ : List ℝ) : ℝ :=
  ((bx_d2 ρ) + (dd2 ρ))

def sth4 (ρ : List ℝ) : ℝ :=
  (((cos4 ρ) + ((nthR ρ 0) * (nthR ρ 11))) * ((s2 ρ))⁻¹)

def cth4 (ρ : List ℝ) : ℝ :=
  (((cos4 ρ) - ((nthR ρ 0) * (nthR ρ 11))) * ((s2 ρ))⁻¹)

def dd4 (ρ : List ℝ) : ℝ :=
  ((((((((((cq (2) 1) * (nthR ρ 1)) * (nthR ρ 0)) * (cq (272188377807) 1000000000000)) * (nthR ρ 23)) * (D0_J3 ρ)) + (((((s2 ρ) * (nu4 ρ)) * (sth4 ρ)) * (nthR ρ 0)) * (D110_Jw ρ))) + ((((((s2 ρ) * (nu4 ρ)) * (sth4 ρ)) * (nthR ρ 0)) * (nthR ρ 1)) * (D011_J5 ρ))) - (((((cq (2) 1) * (nu4 ρ)) * (cth4 ρ)) * (nthR ρ 1)) * (D101_w2 ρ))) * ((beta0 ρ))⁻¹)

def bx_d4a (ρ : List ℝ) : ℝ :=
  ((bx_d4 ρ) + (dd4 ρ))

def x640 (ρ : List ℝ) : ℝ :=
  ((cq (1) 1) + ((nthR ρ 1) * (u_rho ρ)))

def x646 (ρ : List ℝ) : ℝ :=
  ((x640 ρ) * ((cq (1) 1) + ((nthR ρ 1) * (u_N ρ))))

def sigh_w2 (ρ : List ℝ) : ℝ :=
  (((cq (2) 1) * ((N1 ρ) ^ 2)) * ((betaw ρ) ^ 2))

def u_sigh (ρ : List ℝ) : ℝ :=
  ((-(nthR ρ 1)) * (sigh_w2 ρ))

def x652 (ρ : List ℝ) : ℝ :=
  ((x646 ρ) * ((cq (1) 1) + ((nthR ρ 1) * (u_beta ρ))))

def x658 (ρ : List ℝ) : ℝ :=
  ((x652 ρ) * ((cq (1) 1) + ((nthR ρ 1) * (u_sigh ρ))))

def inner_h2 (ρ : List ℝ) : ℝ :=
  ((((((u_rho ρ) + ((u_N ρ) * (x640 ρ))) + ((u_beta ρ) * (x646 ρ))) + ((u_sigh ρ) * (x652 ρ))) + ((nthR ρ 14) * (x658 ρ))) + ((nthR ρ 12) * ((x658 ρ) * ((cq (1) 1) + ((nthR ρ 1) * (nthR ρ 14))))))

def Php (ρ : List ℝ) : ℝ :=
  (((((cq (1) 1) + ((nthR ρ 1) * (u_rho ρ))) * ((cq (1) 1) + ((nthR ρ 1) * (u_N ρ)))) * ((cq (1) 1) + ((nthR ρ 1) * (u_beta ρ)))) * ((cq (1) 1) + ((nthR ρ 1) * (u_sigh ρ))))

def small_h2 (ρ : List ℝ) : ℝ :=
  ((pref0 ρ) * ((nthR ρ 20) * (((((nthR ρ 1) * (sigh_w2 ρ)) * (cq (272188377807) 1000000000000)) * (nthR ρ 0)) + (((((nthR ρ 1) * (nthR ρ 1)) * (sigh_w2 ρ)) * (nthR ρ 0)) * (gamJ3 ρ)))))

def bx_d2h (ρ : List ℝ) : ℝ :=
  (((((cq (2) 1) * (nthR ρ 0)) * (inner_h2 ρ)) - ((((cq (2) 1) * (Php ρ)) * (nu2 ρ)) * (nthR ρ 10))) + (small_h2 ρ))

def x673 (ρ : List ℝ) : ℝ :=
  ((cq (1) 1) + ((nthR ρ 1) * (u_rho ρ)))

def x679 (ρ : List ℝ) : ℝ :=
  ((x673 ρ) * ((cq (1) 1) + ((nthR ρ 1) * (u_N ρ))))

def x685 (ρ : List ℝ) : ℝ :=
  ((x679 ρ) * ((cq (1) 1) + ((nthR ρ 1) * (u_beta ρ))))

def x691 (ρ : List ℝ) : ℝ :=
  ((x685 ρ) * ((cq (1) 1) + ((nthR ρ 1) * (u_sigh ρ))))

def inner_h4 (ρ : List ℝ) : ℝ :=
  ((((((u_rho ρ) + ((u_N ρ) * (x673 ρ))) + ((u_beta ρ) * (x679 ρ))) + ((u_sigh ρ) * (x685 ρ))) + ((nthR ρ 15) * (x691 ρ))) + ((nthR ρ 13) * ((x691 ρ) * ((cq (1) 1) + ((nthR ρ 1) * (nthR ρ 15))))))

def small_h4 (ρ : List ℝ) : ℝ :=
  ((pref0 ρ) * ((nthR ρ 21) * (((((nthR ρ 1) * (sigh_w2 ρ)) * (cq (272188377807) 1000000000000)) * (nthR ρ 0)) + (((((nthR ρ 1) * (nthR ρ 1)) * (sigh_w2 ρ)) * (nthR ρ 0)) * (gamJ3 ρ)))))

def bx_d4h (ρ : List ℝ) : ℝ :=
  (((((cq (2) 1) * (nthR ρ 0)) * (inner_h4 ρ)) + ((((cq (2) 1) * (Php ρ)) * (nu4 ρ)) * (nthR ρ 11))) + (small_h4 ρ))

def gam0 (ρ : List ℝ) : ℝ :=
  ((sN ρ) * (cq (1) 27))

def bx_f0 (ρ : List ℝ) : ℝ :=
  (((((Jrho ρ) ^ 2) * ((N1 ρ) ^ 2)) * (((((gamJ3 ρ) ^ 2) * (((cq (1) 1) - (((nthR ρ 1) * (nthR ρ 1)) * (sig_w2 ρ))) ^ 2)) - (((((cq (2) 1) * (nthR ρ 1)) * ((betaw ρ) ^ 2)) * (sig_w2 ρ)) * ((cq (1) 1) - (((nthR ρ 1) * (nthR ρ 1)) * (sig_w2 ρ))))) + ((nthR ρ 1) * ((sig_w2 ρ) ^ 2)))) * (((gam0 ρ) ^ 2))⁻¹)

def betab_w (ρ : List ℝ) : ℝ :=
  (((sN ρ) * ((nthR ρ 3) ^ 2)) * (((k0 ρ) ^ 2))⁻¹)

def gamb_J3 (ρ : List ℝ) : ℝ :=
  (((sN ρ) * ((nthR ρ 3) ^ 3)) * (((k0 ρ) ^ 3))⁻¹)

def Nb (ρ : List ℝ) : ℝ :=
  ((cq (1) 1) * (((N1 ρ) * (((cq (1) 1) + (((((cq (2) 1) * (nthR ρ 1)) * (nthR ρ 1)) * (betaw ρ)) * (betab_w ρ))) + ((((nthR ρ 1) ^ 3) * (gamJ3 ρ)) * (gamb_J3 ρ)))))⁻¹)

def sb_w2 (ρ : List ℝ) : ℝ :=
  ((((betaw ρ) * (betab_w ρ)) + (((nthR ρ 1) * (gamJ3 ρ)) * (gamb_J3 ρ))) * ((((cq (1) 1) + (((((cq (2) 1) * (nthR ρ 1)) * (nthR ρ 1)) * (betaw ρ)) * (betab_w ρ))) + ((((nthR ρ 1) ^ 3) * (gamJ3 ρ)) * (gamb_J3 ρ))))⁻¹)

def VT0_0 (ρ : List ℝ) : ℝ :=
  (((-(Jrho ρ)) * (Nb ρ)) * (sb_w2 ρ))

def VT_0 (ρ : List ℝ) : ℝ :=
  (((-(Jrho ρ)) * (N1 ρ)) * (sig_w2 ρ))

def VT0_1 (ρ : List ℝ) : ℝ :=
  ((((Jrho ρ) * (Nb ρ)) * (betab_w ρ)) * ((cq (1) 1) - (((nthR ρ 1) * (nthR ρ 1)) * (sb_w2 ρ))))

def VT_3 (ρ : List ℝ) : ℝ :=
  ((((-(Jrho ρ)) * (N1 ρ)) * (sig_w2 ρ)) * (betaw ρ))

def VT0_2 (ρ : List ℝ) : ℝ :=
  ((((Jrho ρ) * (Nb ρ)) * (gamb_J3 ρ)) * ((cq (1) 1) - (((nthR ρ 1) * (nthR ρ 1)) * (sb_w2 ρ))))

def VT_2 (ρ : List ℝ) : ℝ :=
  ((((Jrho ρ) * (N1 ρ)) * (gamJ3 ρ)) * ((cq (1) 1) - (((nthR ρ 1) * (nthR ρ 1)) * (sig_w2 ρ))))

def VT0_3 (ρ : List ℝ) : ℝ :=
  ((((-(Jrho ρ)) * (Nb ρ)) * (sb_w2 ρ)) * (betab_w ρ))

def VT_1 (ρ : List ℝ) : ℝ :=
  ((((Jrho ρ) * (N1 ρ)) * (betaw ρ)) * ((cq (1) 1) - (((nthR ρ 1) * (nthR ρ 1)) * (sig_w2 ρ))))

def bx_f0_t0bb (ρ : List ℝ) : ℝ :=
  (((((((VT0_0 ρ) * (VT_0 ρ)) * (nthR ρ 1)) + (((VT0_1 ρ) * (VT_3 ρ)) * (nthR ρ 1))) + ((VT0_2 ρ) * (VT_2 ρ))) + (((VT0_3 ρ) * (VT_1 ρ)) * (nthR ρ 1))) * (((gam0 ρ) ^ 2))⁻¹)

def bx_f0_t0bb0 (ρ : List ℝ) : ℝ :=
  (((((((VT0_0 ρ) * (VT0_0 ρ)) * (nthR ρ 1)) + (((VT0_1 ρ) * (VT0_3 ρ)) * (nthR ρ 1))) + ((VT0_2 ρ) * (VT0_2 ρ))) + (((VT0_3 ρ) * (VT0_1 ρ)) * (nthR ρ 1))) * (((gam0 ρ) ^ 2))⁻¹)

def ua110_J (ρ : List ℝ) : ℝ :=
  ((((N1 ρ) * (((((nthR ρ 3) * ((k0 ρ) ^ 3)) * (sN ρ)) * (m2 ρ)) + ((((((nthR ρ 1) ^ 2) * ((nthR ρ 3) ^ 2)) * (k0 ρ)) * (cq (3) 1)) * (((((k0 ρ) * (nthR ρ 6)) * (betaw ρ)) + ((((nthR ρ 1) * (nthR ρ 3)) * (nthR ρ 6)) * (gamJ3 ρ))) + (((nthR ρ 3) * (m2 ρ)) * (betaw ρ)))))) * ((mu1 ρ))⁻¹) - ((((caJ ρ) * (N1 ρ)) * (nthR ρ 1)) * (betaw ρ)))

def ua101_w (ρ : List ℝ) : ℝ :=
  ((((N1 ρ) * ((((((((nthR ρ 3) ^ 2) * ((k0 ρ) ^ 2)) * (sN ρ)) * (m2 ρ)) + (((((((nthR ρ 1) ^ 2) * ((nthR ρ 3) ^ 3)) * (k0 ρ)) * (cq (3) 1)) * (nthR ρ 6)) * (betaw ρ))) + (((((((nthR ρ 1) ^ 2) * ((nthR ρ 3) ^ 2)) * (k0 ρ)) * (cq (3) 1)) * (C101 ρ)) * (gamJ3 ρ))) + ((((((nthR ρ 1) * ((nthR ρ 3) ^ 2)) * (k0 ρ)) * (cq (3) 1)) * ((m2 ρ) ^ 2)) * (betaw ρ)))) * ((mu1 ρ))⁻¹) - ((((nthR ρ 1) * (caJ ρ)) * (N1 ρ)) * (gamJ3 ρ)))

def bx_f0_abb (ρ : List ℝ) : ℝ :=
  (((((((ua0_J3 ρ) * (VT_0 ρ)) * (nthR ρ 1)) + (((ua110_J ρ) * (VT_3 ρ)) * (nthR ρ 1))) + ((ua101_w ρ) * (VT_2 ρ))) + (((ua011_J5 ρ) * (VT_1 ρ)) * (nthR ρ 1))) * (((gam0 ρ) ^ 2))⁻¹)

def bx_f0_ab (ρ : List ℝ) : ℝ :=
  (((((((ua0_J3 ρ) * (ua0_J3 ρ)) * (nthR ρ 1)) + (((ua110_J ρ) * (ua011_J5 ρ)) * (nthR ρ 1))) + ((ua101_w ρ) * (ua101_w ρ))) + (((ua011_J5 ρ) * (ua110_J ρ)) * (nthR ρ 1))) * (((gam0 ρ) ^ 2))⁻¹)

def bx_f0_t0b (ρ : List ℝ) : ℝ :=
  (((((((VT0_0 ρ) * (ua0_J3 ρ)) * (nthR ρ 1)) + (((VT0_1 ρ) * (ua011_J5 ρ)) * (nthR ρ 1))) + ((VT0_2 ρ) * (ua101_w ρ))) + (((VT0_3 ρ) * (ua110_J ρ)) * (nthR ρ 1))) * (((gam0 ρ) ^ 2))⁻¹)

set_option maxHeartbeats 4000000 in
theorem eval_t2e (ρ : List ℝ) : G2Num.WeakW2cN3.e_t2e.eval ρ = bx_t2e ρ := rfl

set_option maxHeartbeats 4000000 in
theorem eval_psi0w (ρ : List ℝ) : G2Num.WeakW2cN3.e_psi0w.eval ρ = bx_psi0w ρ := rfl

set_option maxHeartbeats 4000000 in
theorem eval_d2 (ρ : List ℝ) : G2Num.WeakW2cN3.e_d2.eval ρ = bx_d2 ρ := rfl

set_option maxHeartbeats 4000000 in
theorem eval_d4 (ρ : List ℝ) : G2Num.WeakW2cN3.e_d4.eval ρ = bx_d4 ρ := rfl

set_option maxHeartbeats 4000000 in
theorem eval_d2a (ρ : List ℝ) : G2Num.WeakW2cN3.e_d2a.eval ρ = bx_d2a ρ := rfl

set_option maxHeartbeats 4000000 in
theorem eval_d4a (ρ : List ℝ) : G2Num.WeakW2cN3.e_d4a.eval ρ = bx_d4a ρ := rfl

set_option maxHeartbeats 4000000 in
theorem eval_d2h (ρ : List ℝ) : G2Num.WeakW2cN3.e_d2h.eval ρ = bx_d2h ρ := rfl

set_option maxHeartbeats 4000000 in
theorem eval_d4h (ρ : List ℝ) : G2Num.WeakW2cN3.e_d4h.eval ρ = bx_d4h ρ := rfl

set_option maxHeartbeats 4000000 in
theorem eval_dmd (ρ : List ℝ) : G2Num.WeakW2cN3.e_dmd.eval ρ = bx_dmd ρ := rfl

set_option maxHeartbeats 4000000 in
theorem eval_dpd (ρ : List ℝ) : G2Num.WeakW2cN3.e_dpd.eval ρ = bx_dpd ρ := rfl

set_option maxHeartbeats 4000000 in
theorem eval_f0 (ρ : List ℝ) : G2Num.WeakN3.e_f0.eval ρ = bx_f0 ρ := rfl

set_option maxHeartbeats 4000000 in
theorem eval_f0_t0bb (ρ : List ℝ) : G2Num.WeakW2cN3.e_f0_t0bb.eval ρ = bx_f0_t0bb ρ := rfl

set_option maxHeartbeats 4000000 in
theorem eval_f0_t0bb0 (ρ : List ℝ) : G2Num.WeakW2cN3.e_f0_t0bb0.eval ρ = bx_f0_t0bb0 ρ := rfl

set_option maxHeartbeats 4000000 in
theorem eval_f0_abb (ρ : List ℝ) : G2Num.WeakW2cN3.e_f0_abb.eval ρ = bx_f0_abb ρ := rfl

set_option maxHeartbeats 4000000 in
theorem eval_f0_ab (ρ : List ℝ) : G2Num.WeakW2cN3.e_f0_ab.eval ρ = bx_f0_ab ρ := rfl

set_option maxHeartbeats 4000000 in
theorem eval_f0_t0b (ρ : List ℝ) : G2Num.WeakW2cN3.e_f0_t0b.eval ρ = bx_f0_t0b ρ := rfl

end G2S1W.PyN3
