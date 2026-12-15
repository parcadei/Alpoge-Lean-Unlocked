import P.FrobeniusOnRootsOfUnity_M06185
import P.ExistsApproxOfDecompositionInvariant_M84302

namespace PairedCoreHypotheses.double_block_equiv

open NumberField int_106
variable {K : Equ_100} [NumberField K] {w : Pad_200 K}

theorem fixes_root_of_unity (E : TaggedMatrixPreservation w) {N : ℕ} (hw : ¬ Isr_100 w N) {g : compatible_group_actions K} (hg : E.preserves_tagged_data g) {z : Alg_100}
    (hz : z ^ N = 1) : g.1 z = z := by
  simpa using frobenius_on_roots_of_unity E hw hg hz

end PairedCoreHypotheses.double_block_equiv
