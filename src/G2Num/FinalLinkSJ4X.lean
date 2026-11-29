/-
G2Num.FinalLinkSJ4X (generated
): the per-interval small-J links at N = 4 (116 intervals of r4x run on
the extended rerun core RC.checkIntervalCX) and hsj4_of, the hypothesis hsj4 of T3_N4_final from the cover sjCov4. Native: only each
interval's run theorem G2Num.R4X.ok<K>; the data hypothesis is kernel-only (G2Num.PKS4.p<K> with pairsOkBS4_spec). The
cover is a permutation of the interval rows (moved, cover -> interval: 80 -> 81, 81 -> 80, 93 -> 94, 94 -> 93, 108 -> 109, 109 -> 110, 110 -> 108); each entry meets its
interval's link by definitional equality of the dyadic numerals.
-/
import G2Num.LinkSJ4X
import G2NumX.PairsB
import G2Num.CoverAsmN4
import G2Num.R4X.Nat0
import G2Num.R4X.Nat1
import G2Num.R4X.Nat2
import G2Num.R4X.Nat3
import G2Num.R4X.Nat4
import G2Num.R4X.Nat5
import G2Num.R4X.Nat6
import G2Num.R4X.Nat7
import G2Num.R4X.Nat8
import G2Num.R4X.Nat9
import G2Num.R4X.Nat10
import G2Num.R4X.Nat11
import G2Num.R4X.Nat12
import G2Num.R4X.Nat13
import G2Num.R4X.Nat14
import G2Num.R4X.Nat15
import G2Num.R4X.Nat16
import G2Num.R4X.Nat17
import G2Num.R4X.Nat18
import G2Num.R4X.Nat19
import G2Num.R4X.Nat20
import G2Num.R4X.Nat21
import G2Num.R4X.Nat22
import G2Num.R4X.Nat23
import G2Num.R4X.Nat24
import G2Num.R4X.Nat25
import G2Num.R4X.Nat26
import G2Num.R4X.Nat27
import G2Num.R4X.Nat28
import G2Num.R4X.Nat29
import G2Num.R4X.Nat30
import G2Num.R4X.Nat31
import G2Num.R4X.Nat32
import G2Num.R4X.Nat33
import G2Num.R4X.Nat34
import G2Num.R4X.Nat35
import G2Num.R4X.Nat36
import G2Num.R4X.Nat37
import G2Num.R4X.Nat38
import G2Num.R4X.Nat39
import G2Num.R4X.Nat40
import G2Num.R4X.Nat41
import G2Num.R4X.Nat42
import G2Num.R4X.Nat43
import G2Num.R4X.Nat44
import G2Num.R4X.Nat45
import G2Num.R4X.Nat46
import G2Num.R4X.Nat47
import G2Num.R4X.Nat48
import G2Num.R4X.Nat49
import G2Num.R4X.Nat50
import G2Num.R4X.Nat51
import G2Num.R4X.Nat52
import G2Num.R4X.Nat53
import G2Num.R4X.Nat54
import G2Num.R4X.Nat55
import G2Num.R4X.Nat56
import G2Num.R4X.Nat57
import G2Num.R4X.Nat58
import G2Num.R4X.Nat59
import G2Num.R4X.Nat60
import G2Num.R4X.Nat61
import G2Num.R4X.Nat62
import G2Num.R4X.Nat63
import G2Num.R4X.Nat64
import G2Num.R4X.Nat65
import G2Num.R4X.Nat66
import G2Num.R4X.Nat67
import G2Num.R4X.Nat68
import G2Num.R4X.Nat69
import G2Num.R4X.Nat70
import G2Num.R4X.Nat71
import G2Num.R4X.Nat72
import G2Num.R4X.Nat73
import G2Num.R4X.Nat74
import G2Num.R4X.Nat75
import G2Num.R4X.Nat76
import G2Num.R4X.Nat77
import G2Num.R4X.Nat78
import G2Num.R4X.Nat79
import G2Num.R4X.Nat80
import G2Num.R4X.Nat81
import G2Num.R4X.Nat82
import G2Num.R4X.Nat83
import G2Num.R4X.Nat84
import G2Num.R4X.Nat85
import G2Num.R4X.Nat86
import G2Num.R4X.Nat87
import G2Num.R4X.Nat88
import G2Num.R4X.Nat89
import G2Num.R4X.Nat90
import G2Num.R4X.Nat91
import G2Num.R4X.Nat92
import G2Num.R4X.Nat93
import G2Num.R4X.Nat94
import G2Num.R4X.Nat95
import G2Num.R4X.Nat96
import G2Num.R4X.Nat97
import G2Num.R4X.Nat98
import G2Num.R4X.Nat99
import G2Num.R4X.Nat100
import G2Num.R4X.Nat101
import G2Num.R4X.Nat102
import G2Num.R4X.Nat103
import G2Num.R4X.Nat104
import G2Num.R4X.Nat105
import G2Num.R4X.Nat106
import G2Num.R4X.Nat107
import G2Num.R4X.Nat108
import G2Num.R4X.Nat109
import G2Num.R4X.Nat110
import G2Num.R4X.Nat111
import G2Num.R4X.Nat112
import G2Num.R4X.Nat113
import G2Num.R4X.Nat114
import G2Num.R4X.Nat115
import G2Num.PKS4.P0
import G2Num.PKS4.P1
import G2Num.PKS4.P2
import G2Num.PKS4.P3
import G2Num.PKS4.P4
import G2Num.PKS4.P5
import G2Num.PKS4.P6
import G2Num.PKS4.P7
import G2Num.PKS4.P8
import G2Num.PKS4.P9
import G2Num.PKS4.P10
import G2Num.PKS4.P11
import G2Num.PKS4.P12
import G2Num.PKS4.P13
import G2Num.PKS4.P14
import G2Num.PKS4.P15
import G2Num.PKS4.P16
import G2Num.PKS4.P17
import G2Num.PKS4.P18
import G2Num.PKS4.P19
import G2Num.PKS4.P20
import G2Num.PKS4.P21
import G2Num.PKS4.P22
import G2Num.PKS4.P23
import G2Num.PKS4.P24
import G2Num.PKS4.P25
import G2Num.PKS4.P26
import G2Num.PKS4.P27
import G2Num.PKS4.P28
import G2Num.PKS4.P29
import G2Num.PKS4.P30
import G2Num.PKS4.P31
import G2Num.PKS4.P32
import G2Num.PKS4.P33
import G2Num.PKS4.P34
import G2Num.PKS4.P35
import G2Num.PKS4.P36
import G2Num.PKS4.P37
import G2Num.PKS4.P38
import G2Num.PKS4.P39
import G2Num.PKS4.P40
import G2Num.PKS4.P41
import G2Num.PKS4.P42
import G2Num.PKS4.P43
import G2Num.PKS4.P44
import G2Num.PKS4.P45
import G2Num.PKS4.P46
import G2Num.PKS4.P47
import G2Num.PKS4.P48
import G2Num.PKS4.P49
import G2Num.PKS4.P50
import G2Num.PKS4.P51
import G2Num.PKS4.P52
import G2Num.PKS4.P53
import G2Num.PKS4.P54
import G2Num.PKS4.P55
import G2Num.PKS4.P56
import G2Num.PKS4.P57
import G2Num.PKS4.P58
import G2Num.PKS4.P59
import G2Num.PKS4.P60
import G2Num.PKS4.P61
import G2Num.PKS4.P62
import G2Num.PKS4.P63
import G2Num.PKS4.P64
import G2Num.PKS4.P65
import G2Num.PKS4.P66
import G2Num.PKS4.P67
import G2Num.PKS4.P68
import G2Num.PKS4.P69
import G2Num.PKS4.P70
import G2Num.PKS4.P71
import G2Num.PKS4.P72
import G2Num.PKS4.P73
import G2Num.PKS4.P74
import G2Num.PKS4.P75
import G2Num.PKS4.P76
import G2Num.PKS4.P77
import G2Num.PKS4.P78
import G2Num.PKS4.P79
import G2Num.PKS4.P80
import G2Num.PKS4.P81
import G2Num.PKS4.P82
import G2Num.PKS4.P83
import G2Num.PKS4.P84
import G2Num.PKS4.P85
import G2Num.PKS4.P86
import G2Num.PKS4.P87
import G2Num.PKS4.P88
import G2Num.PKS4.P89
import G2Num.PKS4.P90
import G2Num.PKS4.P91
import G2Num.PKS4.P92
import G2Num.PKS4.P93
import G2Num.PKS4.P94
import G2Num.PKS4.P95
import G2Num.PKS4.P96
import G2Num.PKS4.P97
import G2Num.PKS4.P98
import G2Num.PKS4.P99
import G2Num.PKS4.P100
import G2Num.PKS4.P101
import G2Num.PKS4.P102
import G2Num.PKS4.P103
import G2Num.PKS4.P104
import G2Num.PKS4.P105
import G2Num.PKS4.P106
import G2Num.PKS4.P107
import G2Num.PKS4.P108
import G2Num.PKS4.P109
import G2Num.PKS4.P110
import G2Num.PKS4.P111
import G2Num.PKS4.P112
import G2Num.PKS4.P113
import G2Num.PKS4.P114
import G2Num.PKS4.P115

set_option autoImplicit false

noncomputable section

namespace G2Num.FinalSJ4X

theorem link0 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv0 - G2Num.Link5c.hS G2Num.PilotS4c.iv0) (G2Num.Link5c.J0S G2Num.PilotS4c.iv0 + G2Num.Link5c.hS G2Num.PilotS4c.iv0),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv0 G2Num.R4X.ok0 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv0 G2Num.PKS4.p0)

theorem link1 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv1 - G2Num.Link5c.hS G2Num.PilotS4c.iv1) (G2Num.Link5c.J0S G2Num.PilotS4c.iv1 + G2Num.Link5c.hS G2Num.PilotS4c.iv1),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv1 G2Num.R4X.ok1 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv1 G2Num.PKS4.p1)

theorem link2 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv2 - G2Num.Link5c.hS G2Num.PilotS4c.iv2) (G2Num.Link5c.J0S G2Num.PilotS4c.iv2 + G2Num.Link5c.hS G2Num.PilotS4c.iv2),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv2 G2Num.R4X.ok2 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv2 G2Num.PKS4.p2)

theorem link3 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv3 - G2Num.Link5c.hS G2Num.PilotS4c.iv3) (G2Num.Link5c.J0S G2Num.PilotS4c.iv3 + G2Num.Link5c.hS G2Num.PilotS4c.iv3),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv3 G2Num.R4X.ok3 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv3 G2Num.PKS4.p3)

theorem link4 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv4 - G2Num.Link5c.hS G2Num.PilotS4c.iv4) (G2Num.Link5c.J0S G2Num.PilotS4c.iv4 + G2Num.Link5c.hS G2Num.PilotS4c.iv4),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv4 G2Num.R4X.ok4 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv4 G2Num.PKS4.p4)

theorem link5 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv5 - G2Num.Link5c.hS G2Num.PilotS4c.iv5) (G2Num.Link5c.J0S G2Num.PilotS4c.iv5 + G2Num.Link5c.hS G2Num.PilotS4c.iv5),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv5 G2Num.R4X.ok5 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv5 G2Num.PKS4.p5)

theorem link6 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv6 - G2Num.Link5c.hS G2Num.PilotS4c.iv6) (G2Num.Link5c.J0S G2Num.PilotS4c.iv6 + G2Num.Link5c.hS G2Num.PilotS4c.iv6),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv6 G2Num.R4X.ok6 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv6 G2Num.PKS4.p6)

theorem link7 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv7 - G2Num.Link5c.hS G2Num.PilotS4c.iv7) (G2Num.Link5c.J0S G2Num.PilotS4c.iv7 + G2Num.Link5c.hS G2Num.PilotS4c.iv7),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv7 G2Num.R4X.ok7 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv7 G2Num.PKS4.p7)

theorem link8 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv8 - G2Num.Link5c.hS G2Num.PilotS4c.iv8) (G2Num.Link5c.J0S G2Num.PilotS4c.iv8 + G2Num.Link5c.hS G2Num.PilotS4c.iv8),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv8 G2Num.R4X.ok8 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv8 G2Num.PKS4.p8)

theorem link9 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv9 - G2Num.Link5c.hS G2Num.PilotS4c.iv9) (G2Num.Link5c.J0S G2Num.PilotS4c.iv9 + G2Num.Link5c.hS G2Num.PilotS4c.iv9),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv9 G2Num.R4X.ok9 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv9 G2Num.PKS4.p9)

theorem link10 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv10 - G2Num.Link5c.hS G2Num.PilotS4c.iv10) (G2Num.Link5c.J0S G2Num.PilotS4c.iv10 + G2Num.Link5c.hS G2Num.PilotS4c.iv10),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv10 G2Num.R4X.ok10 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv10 G2Num.PKS4.p10)

theorem link11 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv11 - G2Num.Link5c.hS G2Num.PilotS4c.iv11) (G2Num.Link5c.J0S G2Num.PilotS4c.iv11 + G2Num.Link5c.hS G2Num.PilotS4c.iv11),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv11 G2Num.R4X.ok11 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv11 G2Num.PKS4.p11)

theorem link12 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv12 - G2Num.Link5c.hS G2Num.PilotS4c.iv12) (G2Num.Link5c.J0S G2Num.PilotS4c.iv12 + G2Num.Link5c.hS G2Num.PilotS4c.iv12),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv12 G2Num.R4X.ok12 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv12 G2Num.PKS4.p12)

theorem link13 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv13 - G2Num.Link5c.hS G2Num.PilotS4c.iv13) (G2Num.Link5c.J0S G2Num.PilotS4c.iv13 + G2Num.Link5c.hS G2Num.PilotS4c.iv13),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv13 G2Num.R4X.ok13 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv13 G2Num.PKS4.p13)

theorem link14 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv14 - G2Num.Link5c.hS G2Num.PilotS4c.iv14) (G2Num.Link5c.J0S G2Num.PilotS4c.iv14 + G2Num.Link5c.hS G2Num.PilotS4c.iv14),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv14 G2Num.R4X.ok14 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv14 G2Num.PKS4.p14)

theorem link15 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv15 - G2Num.Link5c.hS G2Num.PilotS4c.iv15) (G2Num.Link5c.J0S G2Num.PilotS4c.iv15 + G2Num.Link5c.hS G2Num.PilotS4c.iv15),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv15 G2Num.R4X.ok15 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv15 G2Num.PKS4.p15)

theorem link16 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv16 - G2Num.Link5c.hS G2Num.PilotS4c.iv16) (G2Num.Link5c.J0S G2Num.PilotS4c.iv16 + G2Num.Link5c.hS G2Num.PilotS4c.iv16),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv16 G2Num.R4X.ok16 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv16 G2Num.PKS4.p16)

theorem link17 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv17 - G2Num.Link5c.hS G2Num.PilotS4c.iv17) (G2Num.Link5c.J0S G2Num.PilotS4c.iv17 + G2Num.Link5c.hS G2Num.PilotS4c.iv17),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv17 G2Num.R4X.ok17 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv17 G2Num.PKS4.p17)

theorem link18 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv18 - G2Num.Link5c.hS G2Num.PilotS4c.iv18) (G2Num.Link5c.J0S G2Num.PilotS4c.iv18 + G2Num.Link5c.hS G2Num.PilotS4c.iv18),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv18 G2Num.R4X.ok18 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv18 G2Num.PKS4.p18)

theorem link19 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv19 - G2Num.Link5c.hS G2Num.PilotS4c.iv19) (G2Num.Link5c.J0S G2Num.PilotS4c.iv19 + G2Num.Link5c.hS G2Num.PilotS4c.iv19),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv19 G2Num.R4X.ok19 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv19 G2Num.PKS4.p19)

theorem link20 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv20 - G2Num.Link5c.hS G2Num.PilotS4c.iv20) (G2Num.Link5c.J0S G2Num.PilotS4c.iv20 + G2Num.Link5c.hS G2Num.PilotS4c.iv20),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv20 G2Num.R4X.ok20 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv20 G2Num.PKS4.p20)

theorem link21 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv21 - G2Num.Link5c.hS G2Num.PilotS4c.iv21) (G2Num.Link5c.J0S G2Num.PilotS4c.iv21 + G2Num.Link5c.hS G2Num.PilotS4c.iv21),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv21 G2Num.R4X.ok21 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv21 G2Num.PKS4.p21)

theorem link22 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv22 - G2Num.Link5c.hS G2Num.PilotS4c.iv22) (G2Num.Link5c.J0S G2Num.PilotS4c.iv22 + G2Num.Link5c.hS G2Num.PilotS4c.iv22),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv22 G2Num.R4X.ok22 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv22 G2Num.PKS4.p22)

theorem link23 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv23 - G2Num.Link5c.hS G2Num.PilotS4c.iv23) (G2Num.Link5c.J0S G2Num.PilotS4c.iv23 + G2Num.Link5c.hS G2Num.PilotS4c.iv23),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv23 G2Num.R4X.ok23 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv23 G2Num.PKS4.p23)

theorem link24 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv24 - G2Num.Link5c.hS G2Num.PilotS4c.iv24) (G2Num.Link5c.J0S G2Num.PilotS4c.iv24 + G2Num.Link5c.hS G2Num.PilotS4c.iv24),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv24 G2Num.R4X.ok24 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv24 G2Num.PKS4.p24)

theorem link25 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv25 - G2Num.Link5c.hS G2Num.PilotS4c.iv25) (G2Num.Link5c.J0S G2Num.PilotS4c.iv25 + G2Num.Link5c.hS G2Num.PilotS4c.iv25),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv25 G2Num.R4X.ok25 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv25 G2Num.PKS4.p25)

theorem link26 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv26 - G2Num.Link5c.hS G2Num.PilotS4c.iv26) (G2Num.Link5c.J0S G2Num.PilotS4c.iv26 + G2Num.Link5c.hS G2Num.PilotS4c.iv26),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv26 G2Num.R4X.ok26 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv26 G2Num.PKS4.p26)

theorem link27 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv27 - G2Num.Link5c.hS G2Num.PilotS4c.iv27) (G2Num.Link5c.J0S G2Num.PilotS4c.iv27 + G2Num.Link5c.hS G2Num.PilotS4c.iv27),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv27 G2Num.R4X.ok27 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv27 G2Num.PKS4.p27)

theorem link28 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv28 - G2Num.Link5c.hS G2Num.PilotS4c.iv28) (G2Num.Link5c.J0S G2Num.PilotS4c.iv28 + G2Num.Link5c.hS G2Num.PilotS4c.iv28),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv28 G2Num.R4X.ok28 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv28 G2Num.PKS4.p28)

theorem link29 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv29 - G2Num.Link5c.hS G2Num.PilotS4c.iv29) (G2Num.Link5c.J0S G2Num.PilotS4c.iv29 + G2Num.Link5c.hS G2Num.PilotS4c.iv29),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv29 G2Num.R4X.ok29 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv29 G2Num.PKS4.p29)

theorem link30 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv30 - G2Num.Link5c.hS G2Num.PilotS4c.iv30) (G2Num.Link5c.J0S G2Num.PilotS4c.iv30 + G2Num.Link5c.hS G2Num.PilotS4c.iv30),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv30 G2Num.R4X.ok30 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv30 G2Num.PKS4.p30)

theorem link31 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv31 - G2Num.Link5c.hS G2Num.PilotS4c.iv31) (G2Num.Link5c.J0S G2Num.PilotS4c.iv31 + G2Num.Link5c.hS G2Num.PilotS4c.iv31),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv31 G2Num.R4X.ok31 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv31 G2Num.PKS4.p31)

theorem link32 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv32 - G2Num.Link5c.hS G2Num.PilotS4c.iv32) (G2Num.Link5c.J0S G2Num.PilotS4c.iv32 + G2Num.Link5c.hS G2Num.PilotS4c.iv32),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv32 G2Num.R4X.ok32 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv32 G2Num.PKS4.p32)

theorem link33 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv33 - G2Num.Link5c.hS G2Num.PilotS4c.iv33) (G2Num.Link5c.J0S G2Num.PilotS4c.iv33 + G2Num.Link5c.hS G2Num.PilotS4c.iv33),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv33 G2Num.R4X.ok33 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv33 G2Num.PKS4.p33)

theorem link34 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv34 - G2Num.Link5c.hS G2Num.PilotS4c.iv34) (G2Num.Link5c.J0S G2Num.PilotS4c.iv34 + G2Num.Link5c.hS G2Num.PilotS4c.iv34),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv34 G2Num.R4X.ok34 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv34 G2Num.PKS4.p34)

theorem link35 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv35 - G2Num.Link5c.hS G2Num.PilotS4c.iv35) (G2Num.Link5c.J0S G2Num.PilotS4c.iv35 + G2Num.Link5c.hS G2Num.PilotS4c.iv35),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv35 G2Num.R4X.ok35 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv35 G2Num.PKS4.p35)

theorem link36 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv36 - G2Num.Link5c.hS G2Num.PilotS4c.iv36) (G2Num.Link5c.J0S G2Num.PilotS4c.iv36 + G2Num.Link5c.hS G2Num.PilotS4c.iv36),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv36 G2Num.R4X.ok36 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv36 G2Num.PKS4.p36)

theorem link37 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv37 - G2Num.Link5c.hS G2Num.PilotS4c.iv37) (G2Num.Link5c.J0S G2Num.PilotS4c.iv37 + G2Num.Link5c.hS G2Num.PilotS4c.iv37),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv37 G2Num.R4X.ok37 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv37 G2Num.PKS4.p37)

theorem link38 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv38 - G2Num.Link5c.hS G2Num.PilotS4c.iv38) (G2Num.Link5c.J0S G2Num.PilotS4c.iv38 + G2Num.Link5c.hS G2Num.PilotS4c.iv38),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv38 G2Num.R4X.ok38 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv38 G2Num.PKS4.p38)

theorem link39 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv39 - G2Num.Link5c.hS G2Num.PilotS4c.iv39) (G2Num.Link5c.J0S G2Num.PilotS4c.iv39 + G2Num.Link5c.hS G2Num.PilotS4c.iv39),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv39 G2Num.R4X.ok39 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv39 G2Num.PKS4.p39)

theorem link40 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv40 - G2Num.Link5c.hS G2Num.PilotS4c.iv40) (G2Num.Link5c.J0S G2Num.PilotS4c.iv40 + G2Num.Link5c.hS G2Num.PilotS4c.iv40),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv40 G2Num.R4X.ok40 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv40 G2Num.PKS4.p40)

theorem link41 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv41 - G2Num.Link5c.hS G2Num.PilotS4c.iv41) (G2Num.Link5c.J0S G2Num.PilotS4c.iv41 + G2Num.Link5c.hS G2Num.PilotS4c.iv41),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv41 G2Num.R4X.ok41 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv41 G2Num.PKS4.p41)

theorem link42 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv42 - G2Num.Link5c.hS G2Num.PilotS4c.iv42) (G2Num.Link5c.J0S G2Num.PilotS4c.iv42 + G2Num.Link5c.hS G2Num.PilotS4c.iv42),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv42 G2Num.R4X.ok42 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv42 G2Num.PKS4.p42)

theorem link43 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv43 - G2Num.Link5c.hS G2Num.PilotS4c.iv43) (G2Num.Link5c.J0S G2Num.PilotS4c.iv43 + G2Num.Link5c.hS G2Num.PilotS4c.iv43),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv43 G2Num.R4X.ok43 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv43 G2Num.PKS4.p43)

theorem link44 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv44 - G2Num.Link5c.hS G2Num.PilotS4c.iv44) (G2Num.Link5c.J0S G2Num.PilotS4c.iv44 + G2Num.Link5c.hS G2Num.PilotS4c.iv44),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv44 G2Num.R4X.ok44 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv44 G2Num.PKS4.p44)

theorem link45 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv45 - G2Num.Link5c.hS G2Num.PilotS4c.iv45) (G2Num.Link5c.J0S G2Num.PilotS4c.iv45 + G2Num.Link5c.hS G2Num.PilotS4c.iv45),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv45 G2Num.R4X.ok45 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv45 G2Num.PKS4.p45)

theorem link46 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv46 - G2Num.Link5c.hS G2Num.PilotS4c.iv46) (G2Num.Link5c.J0S G2Num.PilotS4c.iv46 + G2Num.Link5c.hS G2Num.PilotS4c.iv46),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv46 G2Num.R4X.ok46 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv46 G2Num.PKS4.p46)

theorem link47 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv47 - G2Num.Link5c.hS G2Num.PilotS4c.iv47) (G2Num.Link5c.J0S G2Num.PilotS4c.iv47 + G2Num.Link5c.hS G2Num.PilotS4c.iv47),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv47 G2Num.R4X.ok47 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv47 G2Num.PKS4.p47)

theorem link48 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv48 - G2Num.Link5c.hS G2Num.PilotS4c.iv48) (G2Num.Link5c.J0S G2Num.PilotS4c.iv48 + G2Num.Link5c.hS G2Num.PilotS4c.iv48),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv48 G2Num.R4X.ok48 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv48 G2Num.PKS4.p48)

theorem link49 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv49 - G2Num.Link5c.hS G2Num.PilotS4c.iv49) (G2Num.Link5c.J0S G2Num.PilotS4c.iv49 + G2Num.Link5c.hS G2Num.PilotS4c.iv49),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv49 G2Num.R4X.ok49 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv49 G2Num.PKS4.p49)

theorem link50 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv50 - G2Num.Link5c.hS G2Num.PilotS4c.iv50) (G2Num.Link5c.J0S G2Num.PilotS4c.iv50 + G2Num.Link5c.hS G2Num.PilotS4c.iv50),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv50 G2Num.R4X.ok50 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv50 G2Num.PKS4.p50)

theorem link51 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv51 - G2Num.Link5c.hS G2Num.PilotS4c.iv51) (G2Num.Link5c.J0S G2Num.PilotS4c.iv51 + G2Num.Link5c.hS G2Num.PilotS4c.iv51),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv51 G2Num.R4X.ok51 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv51 G2Num.PKS4.p51)

theorem link52 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv52 - G2Num.Link5c.hS G2Num.PilotS4c.iv52) (G2Num.Link5c.J0S G2Num.PilotS4c.iv52 + G2Num.Link5c.hS G2Num.PilotS4c.iv52),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv52 G2Num.R4X.ok52 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv52 G2Num.PKS4.p52)

theorem link53 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv53 - G2Num.Link5c.hS G2Num.PilotS4c.iv53) (G2Num.Link5c.J0S G2Num.PilotS4c.iv53 + G2Num.Link5c.hS G2Num.PilotS4c.iv53),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv53 G2Num.R4X.ok53 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv53 G2Num.PKS4.p53)

theorem link54 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv54 - G2Num.Link5c.hS G2Num.PilotS4c.iv54) (G2Num.Link5c.J0S G2Num.PilotS4c.iv54 + G2Num.Link5c.hS G2Num.PilotS4c.iv54),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv54 G2Num.R4X.ok54 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv54 G2Num.PKS4.p54)

theorem link55 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv55 - G2Num.Link5c.hS G2Num.PilotS4c.iv55) (G2Num.Link5c.J0S G2Num.PilotS4c.iv55 + G2Num.Link5c.hS G2Num.PilotS4c.iv55),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv55 G2Num.R4X.ok55 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv55 G2Num.PKS4.p55)

theorem link56 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv56 - G2Num.Link5c.hS G2Num.PilotS4c.iv56) (G2Num.Link5c.J0S G2Num.PilotS4c.iv56 + G2Num.Link5c.hS G2Num.PilotS4c.iv56),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv56 G2Num.R4X.ok56 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv56 G2Num.PKS4.p56)

theorem link57 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv57 - G2Num.Link5c.hS G2Num.PilotS4c.iv57) (G2Num.Link5c.J0S G2Num.PilotS4c.iv57 + G2Num.Link5c.hS G2Num.PilotS4c.iv57),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv57 G2Num.R4X.ok57 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv57 G2Num.PKS4.p57)

theorem link58 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv58 - G2Num.Link5c.hS G2Num.PilotS4c.iv58) (G2Num.Link5c.J0S G2Num.PilotS4c.iv58 + G2Num.Link5c.hS G2Num.PilotS4c.iv58),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv58 G2Num.R4X.ok58 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv58 G2Num.PKS4.p58)

theorem link59 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv59 - G2Num.Link5c.hS G2Num.PilotS4c.iv59) (G2Num.Link5c.J0S G2Num.PilotS4c.iv59 + G2Num.Link5c.hS G2Num.PilotS4c.iv59),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv59 G2Num.R4X.ok59 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv59 G2Num.PKS4.p59)

theorem link60 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv60 - G2Num.Link5c.hS G2Num.PilotS4c.iv60) (G2Num.Link5c.J0S G2Num.PilotS4c.iv60 + G2Num.Link5c.hS G2Num.PilotS4c.iv60),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv60 G2Num.R4X.ok60 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv60 G2Num.PKS4.p60)

theorem link61 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv61 - G2Num.Link5c.hS G2Num.PilotS4c.iv61) (G2Num.Link5c.J0S G2Num.PilotS4c.iv61 + G2Num.Link5c.hS G2Num.PilotS4c.iv61),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv61 G2Num.R4X.ok61 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv61 G2Num.PKS4.p61)

theorem link62 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv62 - G2Num.Link5c.hS G2Num.PilotS4c.iv62) (G2Num.Link5c.J0S G2Num.PilotS4c.iv62 + G2Num.Link5c.hS G2Num.PilotS4c.iv62),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv62 G2Num.R4X.ok62 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv62 G2Num.PKS4.p62)

theorem link63 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv63 - G2Num.Link5c.hS G2Num.PilotS4c.iv63) (G2Num.Link5c.J0S G2Num.PilotS4c.iv63 + G2Num.Link5c.hS G2Num.PilotS4c.iv63),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv63 G2Num.R4X.ok63 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv63 G2Num.PKS4.p63)

theorem link64 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv64 - G2Num.Link5c.hS G2Num.PilotS4c.iv64) (G2Num.Link5c.J0S G2Num.PilotS4c.iv64 + G2Num.Link5c.hS G2Num.PilotS4c.iv64),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv64 G2Num.R4X.ok64 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv64 G2Num.PKS4.p64)

theorem link65 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv65 - G2Num.Link5c.hS G2Num.PilotS4c.iv65) (G2Num.Link5c.J0S G2Num.PilotS4c.iv65 + G2Num.Link5c.hS G2Num.PilotS4c.iv65),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv65 G2Num.R4X.ok65 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv65 G2Num.PKS4.p65)

theorem link66 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv66 - G2Num.Link5c.hS G2Num.PilotS4c.iv66) (G2Num.Link5c.J0S G2Num.PilotS4c.iv66 + G2Num.Link5c.hS G2Num.PilotS4c.iv66),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv66 G2Num.R4X.ok66 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv66 G2Num.PKS4.p66)

theorem link67 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv67 - G2Num.Link5c.hS G2Num.PilotS4c.iv67) (G2Num.Link5c.J0S G2Num.PilotS4c.iv67 + G2Num.Link5c.hS G2Num.PilotS4c.iv67),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv67 G2Num.R4X.ok67 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv67 G2Num.PKS4.p67)

theorem link68 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv68 - G2Num.Link5c.hS G2Num.PilotS4c.iv68) (G2Num.Link5c.J0S G2Num.PilotS4c.iv68 + G2Num.Link5c.hS G2Num.PilotS4c.iv68),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv68 G2Num.R4X.ok68 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv68 G2Num.PKS4.p68)

theorem link69 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv69 - G2Num.Link5c.hS G2Num.PilotS4c.iv69) (G2Num.Link5c.J0S G2Num.PilotS4c.iv69 + G2Num.Link5c.hS G2Num.PilotS4c.iv69),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv69 G2Num.R4X.ok69 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv69 G2Num.PKS4.p69)

theorem link70 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv70 - G2Num.Link5c.hS G2Num.PilotS4c.iv70) (G2Num.Link5c.J0S G2Num.PilotS4c.iv70 + G2Num.Link5c.hS G2Num.PilotS4c.iv70),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv70 G2Num.R4X.ok70 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv70 G2Num.PKS4.p70)

theorem link71 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv71 - G2Num.Link5c.hS G2Num.PilotS4c.iv71) (G2Num.Link5c.J0S G2Num.PilotS4c.iv71 + G2Num.Link5c.hS G2Num.PilotS4c.iv71),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv71 G2Num.R4X.ok71 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv71 G2Num.PKS4.p71)

theorem link72 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv72 - G2Num.Link5c.hS G2Num.PilotS4c.iv72) (G2Num.Link5c.J0S G2Num.PilotS4c.iv72 + G2Num.Link5c.hS G2Num.PilotS4c.iv72),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv72 G2Num.R4X.ok72 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv72 G2Num.PKS4.p72)

theorem link73 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv73 - G2Num.Link5c.hS G2Num.PilotS4c.iv73) (G2Num.Link5c.J0S G2Num.PilotS4c.iv73 + G2Num.Link5c.hS G2Num.PilotS4c.iv73),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv73 G2Num.R4X.ok73 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv73 G2Num.PKS4.p73)

theorem link74 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv74 - G2Num.Link5c.hS G2Num.PilotS4c.iv74) (G2Num.Link5c.J0S G2Num.PilotS4c.iv74 + G2Num.Link5c.hS G2Num.PilotS4c.iv74),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv74 G2Num.R4X.ok74 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv74 G2Num.PKS4.p74)

theorem link75 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv75 - G2Num.Link5c.hS G2Num.PilotS4c.iv75) (G2Num.Link5c.J0S G2Num.PilotS4c.iv75 + G2Num.Link5c.hS G2Num.PilotS4c.iv75),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv75 G2Num.R4X.ok75 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv75 G2Num.PKS4.p75)

theorem link76 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv76 - G2Num.Link5c.hS G2Num.PilotS4c.iv76) (G2Num.Link5c.J0S G2Num.PilotS4c.iv76 + G2Num.Link5c.hS G2Num.PilotS4c.iv76),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv76 G2Num.R4X.ok76 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv76 G2Num.PKS4.p76)

theorem link77 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv77 - G2Num.Link5c.hS G2Num.PilotS4c.iv77) (G2Num.Link5c.J0S G2Num.PilotS4c.iv77 + G2Num.Link5c.hS G2Num.PilotS4c.iv77),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv77 G2Num.R4X.ok77 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv77 G2Num.PKS4.p77)

theorem link78 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv78 - G2Num.Link5c.hS G2Num.PilotS4c.iv78) (G2Num.Link5c.J0S G2Num.PilotS4c.iv78 + G2Num.Link5c.hS G2Num.PilotS4c.iv78),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv78 G2Num.R4X.ok78 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv78 G2Num.PKS4.p78)

theorem link79 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv79 - G2Num.Link5c.hS G2Num.PilotS4c.iv79) (G2Num.Link5c.J0S G2Num.PilotS4c.iv79 + G2Num.Link5c.hS G2Num.PilotS4c.iv79),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv79 G2Num.R4X.ok79 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv79 G2Num.PKS4.p79)

theorem link80 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv80 - G2Num.Link5c.hS G2Num.PilotS4c.iv80) (G2Num.Link5c.J0S G2Num.PilotS4c.iv80 + G2Num.Link5c.hS G2Num.PilotS4c.iv80),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv80 G2Num.R4X.ok80 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv80 G2Num.PKS4.p80)

theorem link81 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv81 - G2Num.Link5c.hS G2Num.PilotS4c.iv81) (G2Num.Link5c.J0S G2Num.PilotS4c.iv81 + G2Num.Link5c.hS G2Num.PilotS4c.iv81),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv81 G2Num.R4X.ok81 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv81 G2Num.PKS4.p81)

theorem link82 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv82 - G2Num.Link5c.hS G2Num.PilotS4c.iv82) (G2Num.Link5c.J0S G2Num.PilotS4c.iv82 + G2Num.Link5c.hS G2Num.PilotS4c.iv82),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv82 G2Num.R4X.ok82 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv82 G2Num.PKS4.p82)

theorem link83 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv83 - G2Num.Link5c.hS G2Num.PilotS4c.iv83) (G2Num.Link5c.J0S G2Num.PilotS4c.iv83 + G2Num.Link5c.hS G2Num.PilotS4c.iv83),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv83 G2Num.R4X.ok83 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv83 G2Num.PKS4.p83)

theorem link84 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv84 - G2Num.Link5c.hS G2Num.PilotS4c.iv84) (G2Num.Link5c.J0S G2Num.PilotS4c.iv84 + G2Num.Link5c.hS G2Num.PilotS4c.iv84),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv84 G2Num.R4X.ok84 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv84 G2Num.PKS4.p84)

theorem link85 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv85 - G2Num.Link5c.hS G2Num.PilotS4c.iv85) (G2Num.Link5c.J0S G2Num.PilotS4c.iv85 + G2Num.Link5c.hS G2Num.PilotS4c.iv85),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv85 G2Num.R4X.ok85 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv85 G2Num.PKS4.p85)

theorem link86 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv86 - G2Num.Link5c.hS G2Num.PilotS4c.iv86) (G2Num.Link5c.J0S G2Num.PilotS4c.iv86 + G2Num.Link5c.hS G2Num.PilotS4c.iv86),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv86 G2Num.R4X.ok86 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv86 G2Num.PKS4.p86)

theorem link87 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv87 - G2Num.Link5c.hS G2Num.PilotS4c.iv87) (G2Num.Link5c.J0S G2Num.PilotS4c.iv87 + G2Num.Link5c.hS G2Num.PilotS4c.iv87),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv87 G2Num.R4X.ok87 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv87 G2Num.PKS4.p87)

theorem link88 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv88 - G2Num.Link5c.hS G2Num.PilotS4c.iv88) (G2Num.Link5c.J0S G2Num.PilotS4c.iv88 + G2Num.Link5c.hS G2Num.PilotS4c.iv88),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv88 G2Num.R4X.ok88 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv88 G2Num.PKS4.p88)

theorem link89 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv89 - G2Num.Link5c.hS G2Num.PilotS4c.iv89) (G2Num.Link5c.J0S G2Num.PilotS4c.iv89 + G2Num.Link5c.hS G2Num.PilotS4c.iv89),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv89 G2Num.R4X.ok89 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv89 G2Num.PKS4.p89)

theorem link90 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv90 - G2Num.Link5c.hS G2Num.PilotS4c.iv90) (G2Num.Link5c.J0S G2Num.PilotS4c.iv90 + G2Num.Link5c.hS G2Num.PilotS4c.iv90),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv90 G2Num.R4X.ok90 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv90 G2Num.PKS4.p90)

theorem link91 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv91 - G2Num.Link5c.hS G2Num.PilotS4c.iv91) (G2Num.Link5c.J0S G2Num.PilotS4c.iv91 + G2Num.Link5c.hS G2Num.PilotS4c.iv91),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv91 G2Num.R4X.ok91 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv91 G2Num.PKS4.p91)

theorem link92 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv92 - G2Num.Link5c.hS G2Num.PilotS4c.iv92) (G2Num.Link5c.J0S G2Num.PilotS4c.iv92 + G2Num.Link5c.hS G2Num.PilotS4c.iv92),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv92 G2Num.R4X.ok92 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv92 G2Num.PKS4.p92)

theorem link93 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv93 - G2Num.Link5c.hS G2Num.PilotS4c.iv93) (G2Num.Link5c.J0S G2Num.PilotS4c.iv93 + G2Num.Link5c.hS G2Num.PilotS4c.iv93),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv93 G2Num.R4X.ok93 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv93 G2Num.PKS4.p93)

theorem link94 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv94 - G2Num.Link5c.hS G2Num.PilotS4c.iv94) (G2Num.Link5c.J0S G2Num.PilotS4c.iv94 + G2Num.Link5c.hS G2Num.PilotS4c.iv94),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv94 G2Num.R4X.ok94 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv94 G2Num.PKS4.p94)

theorem link95 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv95 - G2Num.Link5c.hS G2Num.PilotS4c.iv95) (G2Num.Link5c.J0S G2Num.PilotS4c.iv95 + G2Num.Link5c.hS G2Num.PilotS4c.iv95),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv95 G2Num.R4X.ok95 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv95 G2Num.PKS4.p95)

theorem link96 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv96 - G2Num.Link5c.hS G2Num.PilotS4c.iv96) (G2Num.Link5c.J0S G2Num.PilotS4c.iv96 + G2Num.Link5c.hS G2Num.PilotS4c.iv96),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv96 G2Num.R4X.ok96 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv96 G2Num.PKS4.p96)

theorem link97 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv97 - G2Num.Link5c.hS G2Num.PilotS4c.iv97) (G2Num.Link5c.J0S G2Num.PilotS4c.iv97 + G2Num.Link5c.hS G2Num.PilotS4c.iv97),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv97 G2Num.R4X.ok97 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv97 G2Num.PKS4.p97)

theorem link98 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv98 - G2Num.Link5c.hS G2Num.PilotS4c.iv98) (G2Num.Link5c.J0S G2Num.PilotS4c.iv98 + G2Num.Link5c.hS G2Num.PilotS4c.iv98),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv98 G2Num.R4X.ok98 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv98 G2Num.PKS4.p98)

theorem link99 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv99 - G2Num.Link5c.hS G2Num.PilotS4c.iv99) (G2Num.Link5c.J0S G2Num.PilotS4c.iv99 + G2Num.Link5c.hS G2Num.PilotS4c.iv99),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv99 G2Num.R4X.ok99 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv99 G2Num.PKS4.p99)

theorem link100 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv100 - G2Num.Link5c.hS G2Num.PilotS4c.iv100) (G2Num.Link5c.J0S G2Num.PilotS4c.iv100 + G2Num.Link5c.hS G2Num.PilotS4c.iv100),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv100 G2Num.R4X.ok100 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv100 G2Num.PKS4.p100)

theorem link101 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv101 - G2Num.Link5c.hS G2Num.PilotS4c.iv101) (G2Num.Link5c.J0S G2Num.PilotS4c.iv101 + G2Num.Link5c.hS G2Num.PilotS4c.iv101),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv101 G2Num.R4X.ok101 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv101 G2Num.PKS4.p101)

theorem link102 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv102 - G2Num.Link5c.hS G2Num.PilotS4c.iv102) (G2Num.Link5c.J0S G2Num.PilotS4c.iv102 + G2Num.Link5c.hS G2Num.PilotS4c.iv102),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv102 G2Num.R4X.ok102 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv102 G2Num.PKS4.p102)

theorem link103 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv103 - G2Num.Link5c.hS G2Num.PilotS4c.iv103) (G2Num.Link5c.J0S G2Num.PilotS4c.iv103 + G2Num.Link5c.hS G2Num.PilotS4c.iv103),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv103 G2Num.R4X.ok103 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv103 G2Num.PKS4.p103)

theorem link104 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv104 - G2Num.Link5c.hS G2Num.PilotS4c.iv104) (G2Num.Link5c.J0S G2Num.PilotS4c.iv104 + G2Num.Link5c.hS G2Num.PilotS4c.iv104),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv104 G2Num.R4X.ok104 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv104 G2Num.PKS4.p104)

theorem link105 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv105 - G2Num.Link5c.hS G2Num.PilotS4c.iv105) (G2Num.Link5c.J0S G2Num.PilotS4c.iv105 + G2Num.Link5c.hS G2Num.PilotS4c.iv105),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv105 G2Num.R4X.ok105 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv105 G2Num.PKS4.p105)

theorem link106 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv106 - G2Num.Link5c.hS G2Num.PilotS4c.iv106) (G2Num.Link5c.J0S G2Num.PilotS4c.iv106 + G2Num.Link5c.hS G2Num.PilotS4c.iv106),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv106 G2Num.R4X.ok106 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv106 G2Num.PKS4.p106)

theorem link107 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv107 - G2Num.Link5c.hS G2Num.PilotS4c.iv107) (G2Num.Link5c.J0S G2Num.PilotS4c.iv107 + G2Num.Link5c.hS G2Num.PilotS4c.iv107),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv107 G2Num.R4X.ok107 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv107 G2Num.PKS4.p107)

theorem link108 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv108 - G2Num.Link5c.hS G2Num.PilotS4c.iv108) (G2Num.Link5c.J0S G2Num.PilotS4c.iv108 + G2Num.Link5c.hS G2Num.PilotS4c.iv108),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv108 G2Num.R4X.ok108 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv108 G2Num.PKS4.p108)

theorem link109 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv109 - G2Num.Link5c.hS G2Num.PilotS4c.iv109) (G2Num.Link5c.J0S G2Num.PilotS4c.iv109 + G2Num.Link5c.hS G2Num.PilotS4c.iv109),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv109 G2Num.R4X.ok109 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv109 G2Num.PKS4.p109)

theorem link110 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv110 - G2Num.Link5c.hS G2Num.PilotS4c.iv110) (G2Num.Link5c.J0S G2Num.PilotS4c.iv110 + G2Num.Link5c.hS G2Num.PilotS4c.iv110),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv110 G2Num.R4X.ok110 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv110 G2Num.PKS4.p110)

theorem link111 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv111 - G2Num.Link5c.hS G2Num.PilotS4c.iv111) (G2Num.Link5c.J0S G2Num.PilotS4c.iv111 + G2Num.Link5c.hS G2Num.PilotS4c.iv111),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv111 G2Num.R4X.ok111 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv111 G2Num.PKS4.p111)

theorem link112 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv112 - G2Num.Link5c.hS G2Num.PilotS4c.iv112) (G2Num.Link5c.J0S G2Num.PilotS4c.iv112 + G2Num.Link5c.hS G2Num.PilotS4c.iv112),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv112 G2Num.R4X.ok112 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv112 G2Num.PKS4.p112)

theorem link113 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv113 - G2Num.Link5c.hS G2Num.PilotS4c.iv113) (G2Num.Link5c.J0S G2Num.PilotS4c.iv113 + G2Num.Link5c.hS G2Num.PilotS4c.iv113),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv113 G2Num.R4X.ok113 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv113 G2Num.PKS4.p113)

theorem link114 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv114 - G2Num.Link5c.hS G2Num.PilotS4c.iv114) (G2Num.Link5c.J0S G2Num.PilotS4c.iv114 + G2Num.Link5c.hS G2Num.PilotS4c.iv114),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv114 G2Num.R4X.ok114 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv114 G2Num.PKS4.p114)

theorem link115 (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ J ∈ Set.Icc (G2Num.Link5c.J0S G2Num.PilotS4c.iv115 - G2Num.Link5c.hS G2Num.PilotS4c.iv115) (G2Num.Link5c.J0S G2Num.PilotS4c.iv115 + G2Num.Link5c.hS G2Num.PilotS4c.iv115),
      ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  G2Num.LinkSJ4X.link_SJ4X_of_parts hst hcert G2Num.PilotS4c.iv115 G2Num.R4X.ok115 (G2Num.PairsB.pairsOkBS4_spec G2Num.PilotS4c.iv115 G2Num.PKS4.p115)

set_option maxRecDepth 100000 in
/-- **the small-J side of Theorem 6.6 at N = 4**: every entry of sjCov4, in cover order (the hypothesis hsj4 of T3_N4_final) -/
theorem hsj4_of (hst : G2Num.Link5c.stmt_structural) (hcert : G2Num.CertSJ4.stmt_cert_SJ4) :
    ∀ p ∈ G2Num.CoverAsm.sjCov4.map G2Num.Cover.IvB.toRC, ∀ J ∈ Set.Icc (p.1 - p.2) (p.1 + p.2), ∃ m0 : ℕ, m0 ≤ 1 ∧ G2S4a.Crit 4 J m0 :=
  List.forall_mem_map.2 (List.forall_mem_cons.2 ⟨link0 hst hcert, List.forall_mem_cons.2 ⟨link1 hst hcert, List.forall_mem_cons.2 ⟨link2 hst hcert, List.forall_mem_cons.2 ⟨link3 hst hcert, List.forall_mem_cons.2 ⟨link4 hst hcert, List.forall_mem_cons.2 ⟨link5 hst hcert, List.forall_mem_cons.2 ⟨link6 hst hcert, List.forall_mem_cons.2 ⟨link7 hst hcert, List.forall_mem_cons.2 ⟨link8 hst hcert, List.forall_mem_cons.2 ⟨link9 hst hcert, List.forall_mem_cons.2 ⟨link10 hst hcert, List.forall_mem_cons.2 ⟨link11 hst hcert, List.forall_mem_cons.2 ⟨link12 hst hcert, List.forall_mem_cons.2 ⟨link13 hst hcert, List.forall_mem_cons.2 ⟨link14 hst hcert, List.forall_mem_cons.2 ⟨link15 hst hcert, List.forall_mem_cons.2 ⟨link16 hst hcert, List.forall_mem_cons.2 ⟨link17 hst hcert, List.forall_mem_cons.2 ⟨link18 hst hcert, List.forall_mem_cons.2 ⟨link19 hst hcert, List.forall_mem_cons.2 ⟨link20 hst hcert, List.forall_mem_cons.2 ⟨link21 hst hcert, List.forall_mem_cons.2 ⟨link22 hst hcert, List.forall_mem_cons.2 ⟨link23 hst hcert, List.forall_mem_cons.2 ⟨link24 hst hcert, List.forall_mem_cons.2 ⟨link25 hst hcert, List.forall_mem_cons.2 ⟨link26 hst hcert, List.forall_mem_cons.2 ⟨link27 hst hcert, List.forall_mem_cons.2 ⟨link28 hst hcert, List.forall_mem_cons.2 ⟨link29 hst hcert, List.forall_mem_cons.2 ⟨link30 hst hcert, List.forall_mem_cons.2 ⟨link31 hst hcert, List.forall_mem_cons.2 ⟨link32 hst hcert, List.forall_mem_cons.2 ⟨link33 hst hcert, List.forall_mem_cons.2 ⟨link34 hst hcert, List.forall_mem_cons.2 ⟨link35 hst hcert, List.forall_mem_cons.2 ⟨link36 hst hcert, List.forall_mem_cons.2 ⟨link37 hst hcert, List.forall_mem_cons.2 ⟨link38 hst hcert, List.forall_mem_cons.2 ⟨link39 hst hcert, List.forall_mem_cons.2 ⟨link40 hst hcert, List.forall_mem_cons.2 ⟨link41 hst hcert, List.forall_mem_cons.2 ⟨link42 hst hcert, List.forall_mem_cons.2 ⟨link43 hst hcert, List.forall_mem_cons.2 ⟨link44 hst hcert, List.forall_mem_cons.2 ⟨link45 hst hcert, List.forall_mem_cons.2 ⟨link46 hst hcert, List.forall_mem_cons.2 ⟨link47 hst hcert, List.forall_mem_cons.2 ⟨link48 hst hcert, List.forall_mem_cons.2 ⟨link49 hst hcert, List.forall_mem_cons.2 ⟨link50 hst hcert, List.forall_mem_cons.2 ⟨link51 hst hcert, List.forall_mem_cons.2 ⟨link52 hst hcert, List.forall_mem_cons.2 ⟨link53 hst hcert, List.forall_mem_cons.2 ⟨link54 hst hcert, List.forall_mem_cons.2 ⟨link55 hst hcert, List.forall_mem_cons.2 ⟨link56 hst hcert, List.forall_mem_cons.2 ⟨link57 hst hcert, List.forall_mem_cons.2 ⟨link58 hst hcert, List.forall_mem_cons.2 ⟨link59 hst hcert, List.forall_mem_cons.2 ⟨link60 hst hcert, List.forall_mem_cons.2 ⟨link61 hst hcert, List.forall_mem_cons.2 ⟨link62 hst hcert, List.forall_mem_cons.2 ⟨link63 hst hcert, List.forall_mem_cons.2 ⟨link64 hst hcert, List.forall_mem_cons.2 ⟨link65 hst hcert, List.forall_mem_cons.2 ⟨link66 hst hcert, List.forall_mem_cons.2 ⟨link67 hst hcert, List.forall_mem_cons.2 ⟨link68 hst hcert, List.forall_mem_cons.2 ⟨link69 hst hcert, List.forall_mem_cons.2 ⟨link70 hst hcert, List.forall_mem_cons.2 ⟨link71 hst hcert, List.forall_mem_cons.2 ⟨link72 hst hcert, List.forall_mem_cons.2 ⟨link73 hst hcert, List.forall_mem_cons.2 ⟨link74 hst hcert, List.forall_mem_cons.2 ⟨link75 hst hcert, List.forall_mem_cons.2 ⟨link76 hst hcert, List.forall_mem_cons.2 ⟨link77 hst hcert, List.forall_mem_cons.2 ⟨link78 hst hcert, List.forall_mem_cons.2 ⟨link79 hst hcert, List.forall_mem_cons.2 ⟨link81 hst hcert, List.forall_mem_cons.2 ⟨link80 hst hcert, List.forall_mem_cons.2 ⟨link82 hst hcert, List.forall_mem_cons.2 ⟨link83 hst hcert, List.forall_mem_cons.2 ⟨link84 hst hcert, List.forall_mem_cons.2 ⟨link85 hst hcert, List.forall_mem_cons.2 ⟨link86 hst hcert, List.forall_mem_cons.2 ⟨link87 hst hcert, List.forall_mem_cons.2 ⟨link88 hst hcert, List.forall_mem_cons.2 ⟨link89 hst hcert, List.forall_mem_cons.2 ⟨link90 hst hcert, List.forall_mem_cons.2 ⟨link91 hst hcert, List.forall_mem_cons.2 ⟨link92 hst hcert, List.forall_mem_cons.2 ⟨link94 hst hcert, List.forall_mem_cons.2 ⟨link93 hst hcert, List.forall_mem_cons.2 ⟨link95 hst hcert, List.forall_mem_cons.2 ⟨link96 hst hcert, List.forall_mem_cons.2 ⟨link97 hst hcert, List.forall_mem_cons.2 ⟨link98 hst hcert, List.forall_mem_cons.2 ⟨link99 hst hcert, List.forall_mem_cons.2 ⟨link100 hst hcert, List.forall_mem_cons.2 ⟨link101 hst hcert, List.forall_mem_cons.2 ⟨link102 hst hcert, List.forall_mem_cons.2 ⟨link103 hst hcert, List.forall_mem_cons.2 ⟨link104 hst hcert, List.forall_mem_cons.2 ⟨link105 hst hcert, List.forall_mem_cons.2 ⟨link106 hst hcert, List.forall_mem_cons.2 ⟨link107 hst hcert, List.forall_mem_cons.2 ⟨link109 hst hcert, List.forall_mem_cons.2 ⟨link110 hst hcert, List.forall_mem_cons.2 ⟨link108 hst hcert, List.forall_mem_cons.2 ⟨link111 hst hcert, List.forall_mem_cons.2 ⟨link112 hst hcert, List.forall_mem_cons.2 ⟨link113 hst hcert, List.forall_mem_cons.2 ⟨link114 hst hcert, List.forall_mem_cons.2 ⟨link115 hst hcert, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩)

end G2Num.FinalSJ4X

#print axioms G2Num.FinalSJ4X.link0
#print axioms G2Num.FinalSJ4X.link80
#print axioms G2Num.FinalSJ4X.link115
#print axioms G2Num.FinalSJ4X.hsj4_of
