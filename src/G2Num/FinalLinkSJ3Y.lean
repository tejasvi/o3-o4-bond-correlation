/-
G2Num.FinalLinkSJ3Y (generated
): the per-interval small-J links at N = 3 (115 intervals of r3y run
on the extended rerun core over the sign-fixed core, RC.checkIntervalCX) and hsj3_of, the hypothesis hsj3 of T3_N3_final from the cover
sjCov3. Native: only each interval's run theorem G2Num.R3Y.ok<K>; the data hypothesis is kernel-only (G2Num.PKS3.p<K> with 
pairsOkBS3_spec). The cover is a permutation of the interval rows (moved, cover -> interval: 73 -> 74, 74 -> 73, 88 -> 89, 89 -> 88); each
entry meets its interval's link by definitional equality of the dyadic numerals.
-/
import G2Num.LinkSJ3Y
import G2NumX.PairsB
import G2Num.CoverAsmN3F
import G2Num.R3Y.Nat0
import G2Num.R3Y.Nat1
import G2Num.R3Y.Nat2
import G2Num.R3Y.Nat3
import G2Num.R3Y.Nat4
import G2Num.R3Y.Nat5
import G2Num.R3Y.Nat6
import G2Num.R3Y.Nat7
import G2Num.R3Y.Nat8
import G2Num.R3Y.Nat9
import G2Num.R3Y.Nat10
import G2Num.R3Y.Nat11
import G2Num.R3Y.Nat12
import G2Num.R3Y.Nat13
import G2Num.R3Y.Nat14
import G2Num.R3Y.Nat15
import G2Num.R3Y.Nat16
import G2Num.R3Y.Nat17
import G2Num.R3Y.Nat18
import G2Num.R3Y.Nat19
import G2Num.R3Y.Nat20
import G2Num.R3Y.Nat21
import G2Num.R3Y.Nat22
import G2Num.R3Y.Nat23
import G2Num.R3Y.Nat24
import G2Num.R3Y.Nat25
import G2Num.R3Y.Nat26
import G2Num.R3Y.Nat27
import G2Num.R3Y.Nat28
import G2Num.R3Y.Nat29
import G2Num.R3Y.Nat30
import G2Num.R3Y.Nat31
import G2Num.R3Y.Nat32
import G2Num.R3Y.Nat33
import G2Num.R3Y.Nat34
import G2Num.R3Y.Nat35
import G2Num.R3Y.Nat36
import G2Num.R3Y.Nat37
import G2Num.R3Y.Nat38
import G2Num.R3Y.Nat39
import G2Num.R3Y.Nat40
import G2Num.R3Y.Nat41
import G2Num.R3Y.Nat42
import G2Num.R3Y.Nat43
import G2Num.R3Y.Nat44
import G2Num.R3Y.Nat45
import G2Num.R3Y.Nat46
import G2Num.R3Y.Nat47
import G2Num.R3Y.Nat48
import G2Num.R3Y.Nat49
import G2Num.R3Y.Nat50
import G2Num.R3Y.Nat51
import G2Num.R3Y.Nat52
import G2Num.R3Y.Nat53
import G2Num.R3Y.Nat54
import G2Num.R3Y.Nat55
import G2Num.R3Y.Nat56
import G2Num.R3Y.Nat57
import G2Num.R3Y.Nat58
import G2Num.R3Y.Nat59
import G2Num.R3Y.Nat60
import G2Num.R3Y.Nat61
import G2Num.R3Y.Nat62
import G2Num.R3Y.Nat63
import G2Num.R3Y.Nat64
import G2Num.R3Y.Nat65
import G2Num.R3Y.Nat66
import G2Num.R3Y.Nat67
import G2Num.R3Y.Nat68
import G2Num.R3Y.Nat69
import G2Num.R3Y.Nat70
import G2Num.R3Y.Nat71
import G2Num.R3Y.Nat72
import G2Num.R3Y.Nat73
import G2Num.R3Y.Nat74
import G2Num.R3Y.Nat75
import G2Num.R3Y.Nat76
import G2Num.R3Y.Nat77
import G2Num.R3Y.Nat78
import G2Num.R3Y.Nat79
import G2Num.R3Y.Nat80
import G2Num.R3Y.Nat81
import G2Num.R3Y.Nat82
import G2Num.R3Y.Nat83
import G2Num.R3Y.Nat84
import G2Num.R3Y.Nat85
import G2Num.R3Y.Nat86
import G2Num.R3Y.Nat87
import G2Num.R3Y.Nat88
import G2Num.R3Y.Nat89
import G2Num.R3Y.Nat90
import G2Num.R3Y.Nat91
import G2Num.R3Y.Nat92
import G2Num.R3Y.Nat93
import G2Num.R3Y.Nat94
import G2Num.R3Y.Nat95
import G2Num.R3Y.Nat96
import G2Num.R3Y.Nat97
import G2Num.R3Y.Nat98
import G2Num.R3Y.Nat99
import G2Num.R3Y.Nat100
import G2Num.R3Y.Nat101
import G2Num.R3Y.Nat102
import G2Num.R3Y.Nat103
import G2Num.R3Y.Nat104
import G2Num.R3Y.Nat105
import G2Num.R3Y.Nat106
import G2Num.R3Y.Nat107
import G2Num.R3Y.Nat108
import G2Num.R3Y.Nat109
import G2Num.R3Y.Nat110
import G2Num.R3Y.Nat111
import G2Num.R3Y.Nat112
import G2Num.R3Y.Nat113
import G2Num.R3Y.Nat114
import G2Num.PKS3.P0
import G2Num.PKS3.P1
import G2Num.PKS3.P2
import G2Num.PKS3.P3
import G2Num.PKS3.P4
import G2Num.PKS3.P5
import G2Num.PKS3.P6
import G2Num.PKS3.P7
import G2Num.PKS3.P8
import G2Num.PKS3.P9
import G2Num.PKS3.P10
import G2Num.PKS3.P11
import G2Num.PKS3.P12
import G2Num.PKS3.P13
import G2Num.PKS3.P14
import G2Num.PKS3.P15
import G2Num.PKS3.P16
import G2Num.PKS3.P17
import G2Num.PKS3.P18
import G2Num.PKS3.P19
import G2Num.PKS3.P20
import G2Num.PKS3.P21
import G2Num.PKS3.P22
import G2Num.PKS3.P23
import G2Num.PKS3.P24
import G2Num.PKS3.P25
import G2Num.PKS3.P26
import G2Num.PKS3.P27
import G2Num.PKS3.P28
import G2Num.PKS3.P29
import G2Num.PKS3.P30
import G2Num.PKS3.P31
import G2Num.PKS3.P32
import G2Num.PKS3.P33
import G2Num.PKS3.P34
import G2Num.PKS3.P35
import G2Num.PKS3.P36
import G2Num.PKS3.P37
import G2Num.PKS3.P38
import G2Num.PKS3.P39
import G2Num.PKS3.P40
import G2Num.PKS3.P41
import G2Num.PKS3.P42
import G2Num.PKS3.P43
import G2Num.PKS3.P44
import G2Num.PKS3.P45
import G2Num.PKS3.P46
import G2Num.PKS3.P47
import G2Num.PKS3.P48
import G2Num.PKS3.P49
import G2Num.PKS3.P50
import G2Num.PKS3.P51
import G2Num.PKS3.P52
import G2Num.PKS3.P53
import G2Num.PKS3.P54
import G2Num.PKS3.P55
import G2Num.PKS3.P56
import G2Num.PKS3.P57
import G2Num.PKS3.P58
import G2Num.PKS3.P59
import G2Num.PKS3.P60
import G2Num.PKS3.P61
import G2Num.PKS3.P62
import G2Num.PKS3.P63
import G2Num.PKS3.P64
import G2Num.PKS3.P65
import G2Num.PKS3.P66
import G2Num.PKS3.P67
import G2Num.PKS3.P68
import G2Num.PKS3.P69
import G2Num.PKS3.P70
import G2Num.PKS3.P71
import G2Num.PKS3.P72
import G2Num.PKS3.P73
import G2Num.PKS3.P74
import G2Num.PKS3.P75
import G2Num.PKS3.P76
import G2Num.PKS3.P77
import G2Num.PKS3.P78
import G2Num.PKS3.P79
import G2Num.PKS3.P80
import G2Num.PKS3.P81
import G2Num.PKS3.P82
import G2Num.PKS3.P83
import G2Num.PKS3.P84
import G2Num.PKS3.P85
import G2Num.PKS3.P86
import G2Num.PKS3.P87
import G2Num.PKS3.P88
import G2Num.PKS3.P89
import G2Num.PKS3.P90
import G2Num.PKS3.P91
import G2Num.PKS3.P92
import G2Num.PKS3.P93
import G2Num.PKS3.P94
import G2Num.PKS3.P95
import G2Num.PKS3.P96
import G2Num.PKS3.P97
import G2Num.PKS3.P98
import G2Num.PKS3.P99
import G2Num.PKS3.P100
import G2Num.PKS3.P101
import G2Num.PKS3.P102
import G2Num.PKS3.P103
import G2Num.PKS3.P104
import G2Num.PKS3.P105
import G2Num.PKS3.P106
import G2Num.PKS3.P107
import G2Num.PKS3.P108
import G2Num.PKS3.P109
import G2Num.PKS3.P110
import G2Num.PKS3.P111
import G2Num.PKS3.P112
import G2Num.PKS3.P113
import G2Num.PKS3.P114

set_option autoImplicit false

noncomputable section

namespace G2Num.FinalSJ3Y

theorem link0 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv0 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv0) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv0 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv0),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv0 G2Num.R3Y.ok0 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv0 G2Num.PKS3.p0)

theorem link1 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv1 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv1) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv1 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv1),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv1 G2Num.R3Y.ok1 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv1 G2Num.PKS3.p1)

theorem link2 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv2 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv2) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv2 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv2),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv2 G2Num.R3Y.ok2 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv2 G2Num.PKS3.p2)

theorem link3 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv3 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv3) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv3 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv3),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv3 G2Num.R3Y.ok3 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv3 G2Num.PKS3.p3)

theorem link4 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv4 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv4) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv4 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv4),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv4 G2Num.R3Y.ok4 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv4 G2Num.PKS3.p4)

theorem link5 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv5 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv5) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv5 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv5),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv5 G2Num.R3Y.ok5 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv5 G2Num.PKS3.p5)

theorem link6 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv6 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv6) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv6 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv6),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv6 G2Num.R3Y.ok6 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv6 G2Num.PKS3.p6)

theorem link7 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv7 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv7) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv7 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv7),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv7 G2Num.R3Y.ok7 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv7 G2Num.PKS3.p7)

theorem link8 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv8 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv8) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv8 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv8),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv8 G2Num.R3Y.ok8 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv8 G2Num.PKS3.p8)

theorem link9 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv9 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv9) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv9 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv9),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv9 G2Num.R3Y.ok9 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv9 G2Num.PKS3.p9)

theorem link10 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv10 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv10) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv10 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv10),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv10 G2Num.R3Y.ok10 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv10 G2Num.PKS3.p10)

theorem link11 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv11 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv11) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv11 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv11),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv11 G2Num.R3Y.ok11 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv11 G2Num.PKS3.p11)

theorem link12 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv12 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv12) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv12 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv12),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv12 G2Num.R3Y.ok12 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv12 G2Num.PKS3.p12)

theorem link13 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv13 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv13) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv13 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv13),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv13 G2Num.R3Y.ok13 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv13 G2Num.PKS3.p13)

theorem link14 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv14 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv14) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv14 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv14),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv14 G2Num.R3Y.ok14 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv14 G2Num.PKS3.p14)

theorem link15 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv15 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv15) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv15 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv15),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv15 G2Num.R3Y.ok15 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv15 G2Num.PKS3.p15)

theorem link16 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv16 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv16) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv16 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv16),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv16 G2Num.R3Y.ok16 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv16 G2Num.PKS3.p16)

theorem link17 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv17 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv17) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv17 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv17),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv17 G2Num.R3Y.ok17 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv17 G2Num.PKS3.p17)

theorem link18 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv18 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv18) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv18 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv18),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv18 G2Num.R3Y.ok18 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv18 G2Num.PKS3.p18)

theorem link19 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv19 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv19) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv19 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv19),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv19 G2Num.R3Y.ok19 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv19 G2Num.PKS3.p19)

theorem link20 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv20 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv20) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv20 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv20),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv20 G2Num.R3Y.ok20 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv20 G2Num.PKS3.p20)

theorem link21 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv21 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv21) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv21 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv21),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv21 G2Num.R3Y.ok21 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv21 G2Num.PKS3.p21)

theorem link22 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv22 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv22) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv22 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv22),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv22 G2Num.R3Y.ok22 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv22 G2Num.PKS3.p22)

theorem link23 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv23 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv23) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv23 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv23),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv23 G2Num.R3Y.ok23 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv23 G2Num.PKS3.p23)

theorem link24 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv24 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv24) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv24 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv24),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv24 G2Num.R3Y.ok24 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv24 G2Num.PKS3.p24)

theorem link25 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv25 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv25) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv25 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv25),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv25 G2Num.R3Y.ok25 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv25 G2Num.PKS3.p25)

theorem link26 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv26 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv26) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv26 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv26),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv26 G2Num.R3Y.ok26 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv26 G2Num.PKS3.p26)

theorem link27 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv27 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv27) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv27 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv27),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv27 G2Num.R3Y.ok27 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv27 G2Num.PKS3.p27)

theorem link28 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv28 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv28) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv28 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv28),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv28 G2Num.R3Y.ok28 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv28 G2Num.PKS3.p28)

theorem link29 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv29 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv29) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv29 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv29),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv29 G2Num.R3Y.ok29 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv29 G2Num.PKS3.p29)

theorem link30 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv30 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv30) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv30 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv30),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv30 G2Num.R3Y.ok30 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv30 G2Num.PKS3.p30)

theorem link31 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv31 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv31) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv31 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv31),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv31 G2Num.R3Y.ok31 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv31 G2Num.PKS3.p31)

theorem link32 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv32 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv32) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv32 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv32),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv32 G2Num.R3Y.ok32 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv32 G2Num.PKS3.p32)

theorem link33 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv33 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv33) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv33 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv33),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv33 G2Num.R3Y.ok33 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv33 G2Num.PKS3.p33)

theorem link34 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv34 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv34) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv34 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv34),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv34 G2Num.R3Y.ok34 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv34 G2Num.PKS3.p34)

theorem link35 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv35 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv35) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv35 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv35),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv35 G2Num.R3Y.ok35 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv35 G2Num.PKS3.p35)

theorem link36 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv36 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv36) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv36 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv36),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv36 G2Num.R3Y.ok36 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv36 G2Num.PKS3.p36)

theorem link37 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv37 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv37) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv37 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv37),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv37 G2Num.R3Y.ok37 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv37 G2Num.PKS3.p37)

theorem link38 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv38 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv38) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv38 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv38),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv38 G2Num.R3Y.ok38 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv38 G2Num.PKS3.p38)

theorem link39 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv39 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv39) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv39 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv39),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv39 G2Num.R3Y.ok39 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv39 G2Num.PKS3.p39)

theorem link40 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv40 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv40) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv40 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv40),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv40 G2Num.R3Y.ok40 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv40 G2Num.PKS3.p40)

theorem link41 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv41 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv41) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv41 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv41),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv41 G2Num.R3Y.ok41 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv41 G2Num.PKS3.p41)

theorem link42 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv42 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv42) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv42 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv42),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv42 G2Num.R3Y.ok42 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv42 G2Num.PKS3.p42)

theorem link43 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv43 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv43) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv43 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv43),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv43 G2Num.R3Y.ok43 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv43 G2Num.PKS3.p43)

theorem link44 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv44 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv44) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv44 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv44),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv44 G2Num.R3Y.ok44 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv44 G2Num.PKS3.p44)

theorem link45 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv45 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv45) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv45 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv45),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv45 G2Num.R3Y.ok45 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv45 G2Num.PKS3.p45)

theorem link46 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv46 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv46) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv46 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv46),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv46 G2Num.R3Y.ok46 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv46 G2Num.PKS3.p46)

theorem link47 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv47 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv47) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv47 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv47),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv47 G2Num.R3Y.ok47 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv47 G2Num.PKS3.p47)

theorem link48 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv48 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv48) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv48 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv48),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv48 G2Num.R3Y.ok48 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv48 G2Num.PKS3.p48)

theorem link49 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv49 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv49) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv49 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv49),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv49 G2Num.R3Y.ok49 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv49 G2Num.PKS3.p49)

theorem link50 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv50 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv50) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv50 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv50),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv50 G2Num.R3Y.ok50 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv50 G2Num.PKS3.p50)

theorem link51 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv51 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv51) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv51 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv51),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv51 G2Num.R3Y.ok51 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv51 G2Num.PKS3.p51)

theorem link52 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv52 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv52) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv52 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv52),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv52 G2Num.R3Y.ok52 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv52 G2Num.PKS3.p52)

theorem link53 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv53 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv53) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv53 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv53),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv53 G2Num.R3Y.ok53 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv53 G2Num.PKS3.p53)

theorem link54 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv54 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv54) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv54 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv54),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv54 G2Num.R3Y.ok54 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv54 G2Num.PKS3.p54)

theorem link55 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv55 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv55) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv55 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv55),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv55 G2Num.R3Y.ok55 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv55 G2Num.PKS3.p55)

theorem link56 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv56 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv56) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv56 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv56),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv56 G2Num.R3Y.ok56 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv56 G2Num.PKS3.p56)

theorem link57 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv57 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv57) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv57 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv57),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv57 G2Num.R3Y.ok57 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv57 G2Num.PKS3.p57)

theorem link58 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv58 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv58) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv58 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv58),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv58 G2Num.R3Y.ok58 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv58 G2Num.PKS3.p58)

theorem link59 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv59 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv59) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv59 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv59),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv59 G2Num.R3Y.ok59 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv59 G2Num.PKS3.p59)

theorem link60 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv60 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv60) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv60 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv60),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv60 G2Num.R3Y.ok60 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv60 G2Num.PKS3.p60)

theorem link61 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv61 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv61) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv61 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv61),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv61 G2Num.R3Y.ok61 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv61 G2Num.PKS3.p61)

theorem link62 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv62 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv62) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv62 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv62),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv62 G2Num.R3Y.ok62 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv62 G2Num.PKS3.p62)

theorem link63 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv63 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv63) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv63 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv63),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv63 G2Num.R3Y.ok63 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv63 G2Num.PKS3.p63)

theorem link64 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv64 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv64) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv64 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv64),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv64 G2Num.R3Y.ok64 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv64 G2Num.PKS3.p64)

theorem link65 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv65 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv65) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv65 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv65),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv65 G2Num.R3Y.ok65 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv65 G2Num.PKS3.p65)

theorem link66 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv66 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv66) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv66 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv66),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv66 G2Num.R3Y.ok66 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv66 G2Num.PKS3.p66)

theorem link67 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv67 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv67) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv67 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv67),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv67 G2Num.R3Y.ok67 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv67 G2Num.PKS3.p67)

theorem link68 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv68 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv68) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv68 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv68),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv68 G2Num.R3Y.ok68 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv68 G2Num.PKS3.p68)

theorem link69 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv69 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv69) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv69 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv69),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv69 G2Num.R3Y.ok69 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv69 G2Num.PKS3.p69)

theorem link70 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv70 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv70) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv70 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv70),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv70 G2Num.R3Y.ok70 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv70 G2Num.PKS3.p70)

theorem link71 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv71 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv71) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv71 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv71),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv71 G2Num.R3Y.ok71 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv71 G2Num.PKS3.p71)

theorem link72 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv72 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv72) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv72 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv72),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv72 G2Num.R3Y.ok72 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv72 G2Num.PKS3.p72)

theorem link73 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv73 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv73) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv73 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv73),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv73 G2Num.R3Y.ok73 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv73 G2Num.PKS3.p73)

theorem link74 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv74 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv74) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv74 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv74),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv74 G2Num.R3Y.ok74 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv74 G2Num.PKS3.p74)

theorem link75 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv75 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv75) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv75 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv75),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv75 G2Num.R3Y.ok75 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv75 G2Num.PKS3.p75)

theorem link76 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv76 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv76) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv76 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv76),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv76 G2Num.R3Y.ok76 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv76 G2Num.PKS3.p76)

theorem link77 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv77 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv77) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv77 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv77),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv77 G2Num.R3Y.ok77 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv77 G2Num.PKS3.p77)

theorem link78 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv78 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv78) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv78 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv78),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv78 G2Num.R3Y.ok78 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv78 G2Num.PKS3.p78)

theorem link79 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv79 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv79) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv79 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv79),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv79 G2Num.R3Y.ok79 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv79 G2Num.PKS3.p79)

theorem link80 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv80 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv80) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv80 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv80),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv80 G2Num.R3Y.ok80 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv80 G2Num.PKS3.p80)

theorem link81 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv81 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv81) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv81 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv81),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv81 G2Num.R3Y.ok81 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv81 G2Num.PKS3.p81)

theorem link82 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv82 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv82) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv82 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv82),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv82 G2Num.R3Y.ok82 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv82 G2Num.PKS3.p82)

theorem link83 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv83 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv83) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv83 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv83),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv83 G2Num.R3Y.ok83 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv83 G2Num.PKS3.p83)

theorem link84 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv84 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv84) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv84 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv84),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv84 G2Num.R3Y.ok84 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv84 G2Num.PKS3.p84)

theorem link85 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv85 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv85) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv85 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv85),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv85 G2Num.R3Y.ok85 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv85 G2Num.PKS3.p85)

theorem link86 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv86 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv86) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv86 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv86),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv86 G2Num.R3Y.ok86 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv86 G2Num.PKS3.p86)

theorem link87 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv87 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv87) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv87 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv87),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv87 G2Num.R3Y.ok87 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv87 G2Num.PKS3.p87)

theorem link88 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv88 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv88) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv88 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv88),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv88 G2Num.R3Y.ok88 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv88 G2Num.PKS3.p88)

theorem link89 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv89 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv89) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv89 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv89),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv89 G2Num.R3Y.ok89 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv89 G2Num.PKS3.p89)

theorem link90 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv90 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv90) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv90 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv90),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv90 G2Num.R3Y.ok90 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv90 G2Num.PKS3.p90)

theorem link91 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv91 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv91) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv91 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv91),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv91 G2Num.R3Y.ok91 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv91 G2Num.PKS3.p91)

theorem link92 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv92 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv92) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv92 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv92),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv92 G2Num.R3Y.ok92 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv92 G2Num.PKS3.p92)

theorem link93 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv93 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv93) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv93 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv93),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv93 G2Num.R3Y.ok93 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv93 G2Num.PKS3.p93)

theorem link94 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv94 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv94) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv94 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv94),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv94 G2Num.R3Y.ok94 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv94 G2Num.PKS3.p94)

theorem link95 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv95 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv95) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv95 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv95),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv95 G2Num.R3Y.ok95 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv95 G2Num.PKS3.p95)

theorem link96 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv96 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv96) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv96 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv96),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv96 G2Num.R3Y.ok96 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv96 G2Num.PKS3.p96)

theorem link97 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv97 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv97) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv97 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv97),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv97 G2Num.R3Y.ok97 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv97 G2Num.PKS3.p97)

theorem link98 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv98 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv98) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv98 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv98),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv98 G2Num.R3Y.ok98 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv98 G2Num.PKS3.p98)

theorem link99 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv99 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv99) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv99 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv99),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv99 G2Num.R3Y.ok99 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv99 G2Num.PKS3.p99)

theorem link100 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv100 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv100) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv100 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv100),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv100 G2Num.R3Y.ok100 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv100 G2Num.PKS3.p100)

theorem link101 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv101 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv101) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv101 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv101),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv101 G2Num.R3Y.ok101 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv101 G2Num.PKS3.p101)

theorem link102 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv102 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv102) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv102 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv102),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv102 G2Num.R3Y.ok102 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv102 G2Num.PKS3.p102)

theorem link103 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv103 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv103) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv103 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv103),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv103 G2Num.R3Y.ok103 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv103 G2Num.PKS3.p103)

theorem link104 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv104 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv104) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv104 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv104),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv104 G2Num.R3Y.ok104 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv104 G2Num.PKS3.p104)

theorem link105 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv105 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv105) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv105 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv105),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv105 G2Num.R3Y.ok105 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv105 G2Num.PKS3.p105)

theorem link106 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv106 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv106) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv106 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv106),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv106 G2Num.R3Y.ok106 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv106 G2Num.PKS3.p106)

theorem link107 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv107 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv107) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv107 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv107),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv107 G2Num.R3Y.ok107 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv107 G2Num.PKS3.p107)

theorem link108 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv108 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv108) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv108 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv108),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv108 G2Num.R3Y.ok108 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv108 G2Num.PKS3.p108)

theorem link109 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv109 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv109) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv109 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv109),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv109 G2Num.R3Y.ok109 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv109 G2Num.PKS3.p109)

theorem link110 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv110 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv110) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv110 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv110),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv110 G2Num.R3Y.ok110 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv110 G2Num.PKS3.p110)

theorem link111 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv111 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv111) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv111 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv111),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv111 G2Num.R3Y.ok111 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv111 G2Num.PKS3.p111)

theorem link112 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv112 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv112) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv112 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv112),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv112 G2Num.R3Y.ok112 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv112 G2Num.PKS3.p112)

theorem link113 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv113 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv113) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv113 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv113),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv113 G2Num.R3Y.ok113 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv113 G2Num.PKS3.p113)

theorem link114 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ J ∈ Set.Icc (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv114 - G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv114) (G2Num.LinkS3c.J0S3 G2Num.PilotS3c.iv114 + G2Num.LinkS3c.hS3 G2Num.PilotS3c.iv114),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  G2Num.LinkSJ3Y.link_SJ3Y_of_parts hst hcert G2Num.PilotS3c.iv114 G2Num.R3Y.ok114 (G2Num.PairsB.pairsOkBS3_spec G2Num.PilotS3c.iv114 G2Num.PKS3.p114)

set_option maxRecDepth 100000 in
/-- **the small-J side of Theorem 6.6 at N = 3**: every entry of sjCov3, in cover order (the hypothesis hsj3 of T3_N3_final) -/
theorem hsj3_of (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ3Y.stmt_cert_SJ3) :
    ∀ p ∈ G2Num.CoverAsm.sjCov3.map G2Num.Cover.IvB.toRC, ∀ J ∈ Set.Icc (p.1 - p.2) (p.1 + p.2), ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 3 J m0 :=
  List.forall_mem_map.2 (List.forall_mem_cons.2 ⟨link0 hst hcert, List.forall_mem_cons.2 ⟨link1 hst hcert, List.forall_mem_cons.2 ⟨link2 hst hcert, List.forall_mem_cons.2 ⟨link3 hst hcert, List.forall_mem_cons.2 ⟨link4 hst hcert, List.forall_mem_cons.2 ⟨link5 hst hcert, List.forall_mem_cons.2 ⟨link6 hst hcert, List.forall_mem_cons.2 ⟨link7 hst hcert, List.forall_mem_cons.2 ⟨link8 hst hcert, List.forall_mem_cons.2 ⟨link9 hst hcert, List.forall_mem_cons.2 ⟨link10 hst hcert, List.forall_mem_cons.2 ⟨link11 hst hcert, List.forall_mem_cons.2 ⟨link12 hst hcert, List.forall_mem_cons.2 ⟨link13 hst hcert, List.forall_mem_cons.2 ⟨link14 hst hcert, List.forall_mem_cons.2 ⟨link15 hst hcert, List.forall_mem_cons.2 ⟨link16 hst hcert, List.forall_mem_cons.2 ⟨link17 hst hcert, List.forall_mem_cons.2 ⟨link18 hst hcert, List.forall_mem_cons.2 ⟨link19 hst hcert, List.forall_mem_cons.2 ⟨link20 hst hcert, List.forall_mem_cons.2 ⟨link21 hst hcert, List.forall_mem_cons.2 ⟨link22 hst hcert, List.forall_mem_cons.2 ⟨link23 hst hcert, List.forall_mem_cons.2 ⟨link24 hst hcert, List.forall_mem_cons.2 ⟨link25 hst hcert, List.forall_mem_cons.2 ⟨link26 hst hcert, List.forall_mem_cons.2 ⟨link27 hst hcert, List.forall_mem_cons.2 ⟨link28 hst hcert, List.forall_mem_cons.2 ⟨link29 hst hcert, List.forall_mem_cons.2 ⟨link30 hst hcert, List.forall_mem_cons.2 ⟨link31 hst hcert, List.forall_mem_cons.2 ⟨link32 hst hcert, List.forall_mem_cons.2 ⟨link33 hst hcert, List.forall_mem_cons.2 ⟨link34 hst hcert, List.forall_mem_cons.2 ⟨link35 hst hcert, List.forall_mem_cons.2 ⟨link36 hst hcert, List.forall_mem_cons.2 ⟨link37 hst hcert, List.forall_mem_cons.2 ⟨link38 hst hcert, List.forall_mem_cons.2 ⟨link39 hst hcert, List.forall_mem_cons.2 ⟨link40 hst hcert, List.forall_mem_cons.2 ⟨link41 hst hcert, List.forall_mem_cons.2 ⟨link42 hst hcert, List.forall_mem_cons.2 ⟨link43 hst hcert, List.forall_mem_cons.2 ⟨link44 hst hcert, List.forall_mem_cons.2 ⟨link45 hst hcert, List.forall_mem_cons.2 ⟨link46 hst hcert, List.forall_mem_cons.2 ⟨link47 hst hcert, List.forall_mem_cons.2 ⟨link48 hst hcert, List.forall_mem_cons.2 ⟨link49 hst hcert, List.forall_mem_cons.2 ⟨link50 hst hcert, List.forall_mem_cons.2 ⟨link51 hst hcert, List.forall_mem_cons.2 ⟨link52 hst hcert, List.forall_mem_cons.2 ⟨link53 hst hcert, List.forall_mem_cons.2 ⟨link54 hst hcert, List.forall_mem_cons.2 ⟨link55 hst hcert, List.forall_mem_cons.2 ⟨link56 hst hcert, List.forall_mem_cons.2 ⟨link57 hst hcert, List.forall_mem_cons.2 ⟨link58 hst hcert, List.forall_mem_cons.2 ⟨link59 hst hcert, List.forall_mem_cons.2 ⟨link60 hst hcert, List.forall_mem_cons.2 ⟨link61 hst hcert, List.forall_mem_cons.2 ⟨link62 hst hcert, List.forall_mem_cons.2 ⟨link63 hst hcert, List.forall_mem_cons.2 ⟨link64 hst hcert, List.forall_mem_cons.2 ⟨link65 hst hcert, List.forall_mem_cons.2 ⟨link66 hst hcert, List.forall_mem_cons.2 ⟨link67 hst hcert, List.forall_mem_cons.2 ⟨link68 hst hcert, List.forall_mem_cons.2 ⟨link69 hst hcert, List.forall_mem_cons.2 ⟨link70 hst hcert, List.forall_mem_cons.2 ⟨link71 hst hcert, List.forall_mem_cons.2 ⟨link72 hst hcert, List.forall_mem_cons.2 ⟨link74 hst hcert, List.forall_mem_cons.2 ⟨link73 hst hcert, List.forall_mem_cons.2 ⟨link75 hst hcert, List.forall_mem_cons.2 ⟨link76 hst hcert, List.forall_mem_cons.2 ⟨link77 hst hcert, List.forall_mem_cons.2 ⟨link78 hst hcert, List.forall_mem_cons.2 ⟨link79 hst hcert, List.forall_mem_cons.2 ⟨link80 hst hcert, List.forall_mem_cons.2 ⟨link81 hst hcert, List.forall_mem_cons.2 ⟨link82 hst hcert, List.forall_mem_cons.2 ⟨link83 hst hcert, List.forall_mem_cons.2 ⟨link84 hst hcert, List.forall_mem_cons.2 ⟨link85 hst hcert, List.forall_mem_cons.2 ⟨link86 hst hcert, List.forall_mem_cons.2 ⟨link87 hst hcert, List.forall_mem_cons.2 ⟨link89 hst hcert, List.forall_mem_cons.2 ⟨link88 hst hcert, List.forall_mem_cons.2 ⟨link90 hst hcert, List.forall_mem_cons.2 ⟨link91 hst hcert, List.forall_mem_cons.2 ⟨link92 hst hcert, List.forall_mem_cons.2 ⟨link93 hst hcert, List.forall_mem_cons.2 ⟨link94 hst hcert, List.forall_mem_cons.2 ⟨link95 hst hcert, List.forall_mem_cons.2 ⟨link96 hst hcert, List.forall_mem_cons.2 ⟨link97 hst hcert, List.forall_mem_cons.2 ⟨link98 hst hcert, List.forall_mem_cons.2 ⟨link99 hst hcert, List.forall_mem_cons.2 ⟨link100 hst hcert, List.forall_mem_cons.2 ⟨link101 hst hcert, List.forall_mem_cons.2 ⟨link102 hst hcert, List.forall_mem_cons.2 ⟨link103 hst hcert, List.forall_mem_cons.2 ⟨link104 hst hcert, List.forall_mem_cons.2 ⟨link105 hst hcert, List.forall_mem_cons.2 ⟨link106 hst hcert, List.forall_mem_cons.2 ⟨link107 hst hcert, List.forall_mem_cons.2 ⟨link108 hst hcert, List.forall_mem_cons.2 ⟨link109 hst hcert, List.forall_mem_cons.2 ⟨link110 hst hcert, List.forall_mem_cons.2 ⟨link111 hst hcert, List.forall_mem_cons.2 ⟨link112 hst hcert, List.forall_mem_cons.2 ⟨link113 hst hcert, List.forall_mem_cons.2 ⟨link114 hst hcert, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)

end G2Num.FinalSJ3Y

#print axioms G2Num.FinalSJ3Y.link0
#print axioms G2Num.FinalSJ3Y.link73
#print axioms G2Num.FinalSJ3Y.link114
#print axioms G2Num.FinalSJ3Y.hsj3_of
