/-
G2NumX.S3S10Vt2N3 (kernel-only; generated from G2NumX.S3S10Vt2M with the port file and the name map;
do not edit by hand): the N = 3 (model 3) forms of the model-dependent declarations of G2NumX.S3S10Vt2M used by S10. Hand blocks
scripts/n3s10hand/S3S10Vt2N3__<name>.lean replace generated blocks; model-free declarations are used from G2NumX.S3S10Vt2M.
-/
import G2NumX.S3S10Vt2M
import G2NumX.S3S10Vt1N3
import G2NumX.S3S10Vt2N3
import G2NumX.S3S10IterN3F

set_option autoImplicit false
noncomputable section
namespace G2Num.Cert5c
open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace
theorem itOf_spec2N3F {iv : IvData} {s : ItSt} (h : itOfF iv = some s) : ∀ i < II + 1, StepOK2 iv s i := by
  unfold itOfF at h
  split at h
  · exact absurd h (by simp)
  · split at h
    · exact absurd h (by simp)
    · rename_i s' hs'
      obtain rfl := (Option.some.inj h)
      exact fold_spec2 iv _ (II + 1) s' hs'









theorem s3_alo_geN3F {iv : IvData} {s : ItSt} {data : Array CData} (hd : 0 < (dAlOfF iv s data).lo) :
    (aloOfF iv s data : ℝ) / 2 ^ Q * (1 + (umul (umul sq2C (thetaOf iv 0)) (yvfOfF iv s data) : ℝ) / 2 ^ Q) ≤
      (afrOf iv s : ℝ) / 2 ^ Q - (umul (umul (umul sq2C (thetaOf iv 0)) (lhiOf iv 0)) (yvfOfF iv s data) : ℝ) / 2 ^ Q := by
  have ha : aloOfF = fun (iv : IvData) (s : ItSt) (data : Array CData) => ((SI.pt (afrOf iv s) -
      SI.pt (umul (umul (umul sq2C (thetaOf iv 0)) (lhiOf iv 0)) (yvfOfF iv s data))) / dAlOfF iv s data).lo := rfl
  have hD : dAlOfF = fun (iv : IvData) (s : ItSt) (data : Array CData) =>
      SI.one + SI.pt (umul (umul sq2C (thetaOf iv 0)) (yvfOfF iv s data)) := rfl
  have ha1 : aloOfF iv s data = ((SI.pt (afrOf iv s) - SI.pt (umul (umul (umul sq2C (thetaOf iv 0)) (lhiOf iv 0))
      (yvfOfF iv s data))) / dAlOfF iv s data).lo := congrFun (congrFun (congrFun ha iv) s) data
  have hD1 : dAlOfF iv s data = SI.one + SI.pt (umul (umul sq2C (thetaOf iv 0)) (yvfOfF iv s data)) :=
    congrFun (congrFun (congrFun hD iv) s) data
  rw [ha1, hD1]
  rw [hD1] at hd
  exact s3_alo_gen _ _ _ hd

theorem s3_d1_geN3F {iv : IvData} {s : ItSt} {data : Array CData} (hk : 0 < kap0Of iv data) :
    (lhiOf iv 0 : ℝ) / 2 ^ Q * ((dyOfF iv s data : ℝ) / 2 ^ Q) +
      (bxmaxOf iv s : ℝ) / 2 ^ Q / ((kap0Of iv data : ℝ) / 2 ^ Q) ≤ (d1OfF iv s data : ℝ) / 2 ^ Q := by
  have hm := SI.mem_div (SI.mem_pt (bxmaxOf iv s)) (SI.mem_pt (kap0Of iv data))
    (Or.inl (show (0 : ℤ) < (SI.pt (kap0Of iv data)).lo from hk))
  have h1 : (bxmaxOf iv s : ℝ) / 2 ^ Q / ((kap0Of iv data : ℝ) / 2 ^ Q) ≤
      ((SI.pt (bxmaxOf iv s) / SI.pt (kap0Of iv data)).hi : ℝ) / 2 ^ Q := le_hi_of_mem hm
  have h2 := s3_umul_ge (lhiOf iv 0) (dyOfF iv s data)
  unfold d1OfF
  push_cast
  rw [add_div]
  linarith

theorem s3_dE_geN3F (iv : IvData) (s : ItSt) (data : Array CData) :
    (lhiOf iv 0 : ℝ) / 2 ^ Q * ((dyOfF iv s data : ℝ) / 2 ^ Q) +
      2 * ((cQsOf iv : ℝ) / 2 ^ Q) * ((yv0Of iv data : ℝ) / 2 ^ Q) ≤ (dEOfF iv s data : ℝ) / 2 ^ Q := by
  have h1 := s3_umul_ge (lhiOf iv 0) (dyOfF iv s data)
  have h2 := s3_umul_ge (2 * cQsOf iv) (yv0Of iv data)
  unfold dEOfF
  push_cast at h2 ⊢
  rw [add_div]
  have e : 2 * ((cQsOf iv : ℝ) / 2 ^ Q) * ((yv0Of iv data : ℝ) / 2 ^ Q) =
      2 * (cQsOf iv : ℝ) / 2 ^ Q * ((yv0Of iv data : ℝ) / 2 ^ Q) := by ring
  linarith

theorem s3_nfzv_geN3F {iv : IvData} {s : ItSt} {data : Array CData} (hal : 0 < aloOfF iv s data) (ham : 0 < amOfF iv s data) :
    (dEOfF iv s data : ℝ) / 2 ^ Q / ((amOfF iv s data : ℝ) / 2 ^ Q) +
      (umul (lhiOf iv 0) (yv0Of iv data) : ℝ) / 2 ^ Q * ((d1OfF iv s data : ℝ) / 2 ^ Q) / ((aloOfF iv s data : ℝ) / 2 ^ Q) /
        ((amOfF iv s data : ℝ) / 2 ^ Q) +
      (dEOfF iv s data : ℝ) / 2 ^ Q * ((umul (lhiOf iv 0) (yv0Of iv data) : ℝ) / 2 ^ Q + (d1OfF iv s data : ℝ) / 2 ^ Q) /
        ((amOfF iv s data : ℝ) / 2 ^ Q) / ((amOfF iv s data : ℝ) / 2 ^ Q) +
      (umul (TqaOf iv) (yv0Of iv data) : ℝ) / 2 ^ Q * ((d1OfF iv s data : ℝ) / 2 ^ Q) / ((amOfF iv s data : ℝ) / 2 ^ Q) /
        ((amOfF iv s data : ℝ) / 2 ^ Q) +
      (umul (TqaOf iv) (yv0Of iv data) : ℝ) / 2 ^ Q * ((umul (lhiOf iv 0) (yv0Of iv data) : ℝ) / 2 ^ Q) *
        ((d1OfF iv s data : ℝ) / 2 ^ Q) * (2 * ((aloOfF iv s data : ℝ) / 2 ^ Q) + (d1OfF iv s data : ℝ) / 2 ^ Q) /
        ((aloOfF iv s data : ℝ) / 2 ^ Q) / ((aloOfF iv s data : ℝ) / 2 ^ Q) / ((amOfF iv s data : ℝ) / 2 ^ Q) /
        ((amOfF iv s data : ℝ) / 2 ^ Q) ≤ (nfzvOfF iv s data : ℝ) / 2 ^ Q := by
  have hn : nfzvOfF = fun (iv : IvData) (s : ItSt) (data : Array CData) =>
      (SI.pt (dEOfF iv s data) / SI.pt (amOfF iv s data) +
        SI.pt (umul (lhiOf iv 0) (yv0Of iv data)) * SI.pt (d1OfF iv s data) / SI.pt (aloOfF iv s data) /
          SI.pt (amOfF iv s data) +
        SI.pt (dEOfF iv s data) * (SI.pt (umul (lhiOf iv 0) (yv0Of iv data)) + SI.pt (d1OfF iv s data)) /
          SI.pt (amOfF iv s data) / SI.pt (amOfF iv s data) +
        SI.pt (umul (TqaOf iv) (yv0Of iv data)) * SI.pt (d1OfF iv s data) / SI.pt (amOfF iv s data) /
          SI.pt (amOfF iv s data) +
        SI.pt (umul (TqaOf iv) (yv0Of iv data)) * SI.pt (umul (lhiOf iv 0) (yv0Of iv data)) * SI.pt (d1OfF iv s data) *
          (SI.smulN 2 (SI.pt (aloOfF iv s data)) + SI.pt (d1OfF iv s data)) / SI.pt (aloOfF iv s data) /
          SI.pt (aloOfF iv s data) / SI.pt (amOfF iv s data) / SI.pt (amOfF iv s data)).hi := rfl
  have hn' := congrFun (congrFun (congrFun hn iv) s) data
  beta_reduce at hn'
  rw [hn']
  exact s3_nfzv_gen _ _ _ _ _ _ _ hal ham

theorem s3_dvv_geN3F {iv : IvData} {s : ItSt} {data : Array CData} (hal : 0 < aloOfF iv s data) (ham : 0 < amOfF iv s data) :
    ∃ a b : ℤ, dvvOfF iv s data = (a, b) ∧
      ((d1OfF iv s data : ℝ) / 2 ^ Q + (umul (lhiOf iv 0) (yv0Of iv data) : ℝ) / 2 ^ Q * ((d1OfF iv s data : ℝ) / 2 ^ Q) /
        ((aloOfF iv s data : ℝ) / 2 ^ Q)) / ((amOfF iv s data : ℝ) / 2 ^ Q) ≤ (a : ℝ) / 2 ^ Q ∧
      ((dEOfF iv s data : ℝ) / 2 ^ Q + (umul (lhiOf iv 0) (yv0Of iv data) : ℝ) / 2 ^ Q * ((d1OfF iv s data : ℝ) / 2 ^ Q) /
        ((aloOfF iv s data : ℝ) / 2 ^ Q)) / ((amOfF iv s data : ℝ) / 2 ^ Q) ≤ (b : ℝ) / 2 ^ Q := by
  have hv : dvvOfF = fun (iv : IvData) (s : ItSt) (data : Array CData) =>
      (((SI.pt (d1OfF iv s data) + SI.pt (umul (lhiOf iv 0) (yv0Of iv data)) * SI.pt (d1OfF iv s data) /
          SI.pt (aloOfF iv s data)) / SI.pt (amOfF iv s data)).hi,
        ((SI.pt (dEOfF iv s data) + SI.pt (umul (lhiOf iv 0) (yv0Of iv data)) * SI.pt (d1OfF iv s data) /
          SI.pt (aloOfF iv s data)) / SI.pt (amOfF iv s data)).hi) := rfl
  have hv' := congrFun (congrFun (congrFun hv iv) s) data
  beta_reduce at hv'
  exact ⟨_, _, hv', s3_dvv_gen _ _ _ _ _ _ hal ham⟩

theorem s3_geo_geN3F {iv : IvData} {s : ItSt} {data : Array CData} (hd : 0 < deneOfF iv s data) (i : ℕ) :
    2 * (1 + (eps0fOfF iv s data : ℝ) / 2 ^ Q) * ((r21POf iv i : ℝ) / 2 ^ Q) * ((eps0fOfF iv s data : ℝ) / 2 ^ Q) /
        ((deneOfF iv s data : ℝ) / 2 ^ Q) + (thtr0Of iv : ℝ) / 2 ^ Q ≤ (geoOfF iv s data i : ℝ) / 2 ^ Q := by
  have hg : geoOfF = fun (iv : IvData) (s : ItSt) (data : Array CData) (i : ℕ) =>
      (SI.smulN 2 (SI.one + SI.pt (eps0fOfF iv s data)) * SI.pt (r21POf iv i) * SI.pt (eps0fOfF iv s data) /
        SI.pt (deneOfF iv s data) + SI.pt (thtr0Of iv)).hi := rfl
  have hg' := congrFun (congrFun (congrFun (congrFun hg iv) s) data) i
  beta_reduce at hg'
  rw [hg']
  exact s3_geo_gen _ _ _ _ hd

end G2Num.Cert5c
