module
public import P.WeierstrassLevelStructure_M66912

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField

theorem prime_ideal_index_pos {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) :
    0 < prime_ideal_index_1 (F := ℚ) w := by
  exact Ideal.ramificationIdx_pos w.asIdeal (𝓞 ℚ)

end Corollaries_1.SubspaceDegree
