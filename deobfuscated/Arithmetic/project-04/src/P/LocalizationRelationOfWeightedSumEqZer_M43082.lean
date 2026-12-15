module
public import P.ExistsChartForParameterFiber_M91011

@[expose] public section

namespace AbcStatement_1.Pair

open MvPolynomial

variable (P : Pair)

def localization_relation_of_weighted_sum_eq_zero (g : MvPolynomial (Fin (P.M + 1)) ℚ) : Subalgebra ℚ P.K :=
  Algebra.adjoin ℚ (insert (aeval P.x g)⁻¹ (Set.range P.x))

theorem coordinate_mem_localization (g : MvPolynomial (Fin (P.M + 1)) ℚ) (i : Fin (P.M + 1)) : P.x i ∈ P.localization_relation_of_weighted_sum_eq_zero g :=
  Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩)

theorem inv_mem_localization_of_dvd (g : MvPolynomial (Fin (P.M + 1)) ℚ) : (aeval P.x g)⁻¹ ∈ P.localization_relation_of_weighted_sum_eq_zero g :=
  Algebra.subset_adjoin (Set.mem_insert _ _)

theorem localized_ideal_fg (g : MvPolynomial (Fin (P.M + 1)) ℚ) : (P.localization_relation_of_weighted_sum_eq_zero g).FG := by
  classical
  refine ⟨insert (aeval P.x g)⁻¹ (Finset.univ.image P.x), ?_⟩
  simp [localization_relation_of_weighted_sum_eq_zero]

def CoordinateSubalgebra.coordinate_subalgebra_of_mem {N : ℕ} {f : Fin N → P.K} (g : MvPolynomial (Fin (P.M + 1)) ℚ)
    (hf : ∀ i, f i ∈ P.localization_relation_of_weighted_sum_eq_zero g) : P.CoordinateSubalgebra f where
  A := P.localization_relation_of_weighted_sum_eq_zero g
  fg := P.localized_ideal_fg g
  coordinate_mem_linear_filtration := P.coordinate_mem_localization g
  coeff_mem_ring := hf

end AbcStatement_1.Pair
