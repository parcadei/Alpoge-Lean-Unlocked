import P.ExplicitBounds_M11770
import P.GoodReduction_M43055
import P.ValuationGrowthCondition_M74486

namespace SmoothHypersurfaces_1

theorem shafarevich_finiteness_of_radical_derivation (hm : rational_matrix_bound) (l : DedekindValuationImplications) (g : ValuationReductionLaws) (x : AtlasReductionPrinciple) : polynomial_degree_condition_1 ∧ shafarevich_finiteness_condition_2 ∧ shafarevich_finiteness_2 ∧
    Quantitative_1.Szpiro_1 ∧ Quantitative_1.shafarevich_finiteness_3 ∧ Quantitative_1.shafarevich_finiteness_1 ∧ Quantitative_1.valuation_growth_condition_1 :=
  have h := valuation_reduction_of_local_conditions hm l g x explicit_bounds
  ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1, h.1.2.2.2.2, h.2.2, h.2.1⟩

end SmoothHypersurfaces_1
