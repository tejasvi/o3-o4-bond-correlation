/-
G2Num.CoverStmtsL (statements; N1 rows in: the two concrete covers. stmt_cover4: the 116 small-J intervals at
N = 4 and the 177 strip intervals of core 5c at N = 4 (G2Num.CoverListN4) cover [99/10000, stripTop 4]; stmt_cover3: the 115 small-J
intervals at N = 3 and the 191 strip intervals of core 5c at N = 3 (G2Num.CoverListN3) cover [99/10000, stripTop 3].
-/
import G2Num.CoverListN4
import G2Num.CoverListN3

set_option autoImplicit false

namespace G2Num.Cover

open G2S4a G2Kernel G2Num.Link

def stmt_cover4 : Prop := CoverOK (coverN4.map IvB.toRC) (99 / 10000) (stripTop 4)

def stmt_cover3 : Prop := CoverOK (coverN3.map IvB.toRC) (99 / 10000) (stripTop 3)

end G2Num.Cover
