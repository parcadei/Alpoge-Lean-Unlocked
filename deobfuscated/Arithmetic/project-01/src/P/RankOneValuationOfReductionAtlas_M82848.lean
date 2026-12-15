import P.ReductionAndAtlasHypotheses_M18148
import P.LieWordBoundOfInjectiveSumElim_M75064

set_option autoImplicit false

theorem ProjectiveVarieties_1.rank_one_valuation_of_reduction_atlas : ProjectiveVarieties_1.ReductionAndAtlasHypotheses → ProjectiveVarieties_1.rank_one_valuation_condition := fun _ _ _ _ D u V m h hm => ProjectiveVarieties_1.CountableMeasure.exists_injective_partition_area_formula D u V m h hm
