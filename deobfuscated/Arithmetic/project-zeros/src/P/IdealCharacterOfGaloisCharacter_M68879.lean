import Mathlib
import P.CubicSplittingHeightData_M33870
import P.IdealCharacterValueTop_M15580

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace valuation_matches_extension

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}

noncomputable def ideal_character_of_galois_character_1 (hm : m ≠ ⊥) [Finite (galois_index_type K M m)] (χ : galois_index_type K M m →* ℂˣ) :
    IdealCharacterData K where
  toFun := ideal_character_value χ
  modulus := m
  real_places := real_character_support χ
  modulus_ne_bot := hm
  map_top := ideal_character_value_top χ
  map_mul := ideal_character_value_mul χ
  norm_le_one := norm_ideal_character_le_one χ
  eq_zero_iff := ideal_character_value_eq_zero_iff χ
  map_span := real_place_character_phase χ

end valuation_matches_extension

end two_operator_vanishing_principle

end Deduction_1
