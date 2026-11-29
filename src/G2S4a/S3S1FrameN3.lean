/-
G2S4a.S3S1FrameN3 (kernel-only; N = 3 port, hand-written): frame enclosure (G2Num.S3S1Frame 3318524f: cfOf_nS,
VOf_size, frame_encl) for a model-3 interval of core 5c (HypC3): the model-3 configuration and frame sizes use buildStruct3,
whose state count equals the strip's (L53Va). The frame polynomials vFn and VFOf are the authors', unchanged.
-/
import G2Num.S3S1Frame
import G2Num.CertStmtsSt3
import G2S4a.L53Va

set_option autoImplicit false

noncomputable section

namespace G2S4a.Cert

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 G2Num.Cert5c

theorem cfOf_nSN3 (iv : IvData) (h : iv.model = 3) : (cfOf iv).nS = nSt iv := by
  have hc : cfOf iv = ⟨iv.L, (G2Num.StripS3.buildStruct3 iv.L P).nS, (G2Num.StripS3.buildStruct3 iv.L P).nH⟩ := by
    simp [cfOf, h]
  rw [hc]
  show (G2Num.StripS3.buildStruct3 iv.L P).nS = (G2Num.StripS.buildStruct iv.L 0).nS
  rw [G2S4a.L53V.buildStruct3_nS, G2S4a.L53.buildStruct_nS]

theorem VOf_sizeFrN3 (iv : IvData) (hC : HypC3 iv) (k b : ℕ) (hk : k < 4) (hb : b < 3) :
    (((VOf iv)[k]!)[b]!).size = nSt iv := by
  have hm : iv.model = 3 := hC.1
  have hfr : (unpackI iv.frames).size = 12 * nSF iv := hC.2.1.1.2.2.1
  have hnSF : nSF iv = nSt iv := by
    unfold nSF
    rw [if_pos hm]
    show (G2Num.StripS3.buildStruct3 iv.L P).nS = (G2Num.StripS.buildStruct iv.L 0).nS
    rw [G2S4a.L53V.buildStruct3_nS, G2S4a.L53.buildStruct_nS]
  unfold VOf
  rw [G2Num.S3L.range_map_get _ hk, G2Num.S3L.range_map_get _ hb]
  simp only [Array.size_extract]
  rw [cfOf_nSN3 iv hm, hfr, hnSF]
  have hle : (3 * k + b + 1) * nSt iv ≤ 12 * nSt iv := Nat.mul_le_mul_right _ (by omega)
  rw [min_eq_left hle, Nat.add_mul (3 * k + b) 1 (nSt iv), one_mul, Nat.add_sub_cancel_left]

/-- the frame vectors of a model-3 interval: VFOf encloses v_k(t) (frame_encl at model 3) -/
theorem frame_enclN3 (iv : IvData) (hC : HypC3 iv) (k : ℕ) (hk : k < 4) :
    VT.Encl (G2Num.L5.hQ iv) ((VFOf iv)[k]!) (nSt iv) (G2Num.S3L.vFn iv k) := by
  have hsz := fun b (hb : b < 3) => VOf_sizeFrN3 iv hC k b hk hb
  have hVF : (VFOf iv)[k]! = ⟨IVec.ofPoint ((VOf iv)[k]!)[0]!, IVec.ofPoint ((VOf iv)[k]!)[1]!,
      IVec.ofPoint ((VOf iv)[k]!)[2]!, IVec.zero (cfOf iv).nS⟩ := by
    unfold VFOf
    rw [getElem!_amap _ _ (by simp [VOf]; omega)]
  rw [hVF]
  refine ⟨fun j => ((((VOf iv)[k]!)[0]!)[j]! : ℝ) / 2 ^ P, fun j => ((((VOf iv)[k]!)[1]!)[j]! : ℝ) / 2 ^ P,
    fun j => ((((VOf iv)[k]!)[2]!)[j]! : ℝ) / 2 ^ P, ?_, ?_, ?_, fun t _ => ⟨fun _ => 0, ?_, fun i _ => ?_⟩⟩
  · have h := IVec.mem_ofPoint (((VOf iv)[k]!)[0]!)
    rwa [hsz 0 (by norm_num)] at h
  · have h := IVec.mem_ofPoint (((VOf iv)[k]!)[1]!)
    rwa [hsz 1 (by norm_num)] at h
  · have h := IVec.mem_ofPoint (((VOf iv)[k]!)[2]!)
    rwa [hsz 2 (by norm_num)] at h
  · show (IVec.zero (cfOf iv).nS).Mem (nSt iv) (fun _ => 0)
    rw [cfOf_nSN3 iv hC.1]
    exact IVec.mem_zero _
  · unfold G2Num.S3L.vFn
    ring

end G2S4a.Cert
