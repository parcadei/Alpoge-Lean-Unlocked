module
public import P.ChartDenPowMemSpanMinors_M19866

public section

namespace w_arith.AbelianHeights_1.PolynomialAlgebra_1

open w_arith.number_field_valuation_condition_1

variable {R K : Type} [CommRing R] [Field K] [Algebra R K]

private theorem subalgebra_of_localization_away {A : Subalgebra R K} {h : R}
    [IsLocalization.Away h (localization_relation_of_weighted_sum_eq_zero K h)] (hle : A ≤ localization_relation_of_weighted_sum_eq_zero K h) :
    letI := (Subalgebra.inclusion hle).toAlgebra
    IsLocalization.Away (algebraMap R A h) (localization_relation_of_weighted_sum_eq_zero K h) := by
  let := (Subalgebra.inclusion hle).toAlgebra
  have is_unit_of_matrix_base_change : ∀ r : R, algebraMap A (localization_relation_of_weighted_sum_eq_zero K h) (algebraMap R A r) = algebraMap R (localization_relation_of_weighted_sum_eq_zero K h) r :=
    fun _ ↦ rfl
  refine IsLocalization.Away.mk _ ?_ (fun z ↦ ?_) (fun a b hab ↦ ⟨0, ?_⟩)
  · rw [is_unit_of_matrix_base_change]
    exact IsLocalization.Away.algebraMap_isUnit h
  · obtain ⟨⟨a, -, n, rfl⟩, hz⟩ := IsLocalization.surj (Submonoid.powers h) z
    exact ⟨n, algebraMap R A a, by simpa [is_unit_of_matrix_base_change] using hz⟩
  · simpa using (Subalgebra.inclusion_injective hle) hab

theorem field_polynomial_identity : polynomial_degree_condition_70 := by
  intro hloc h_loc_23921 R K _ _ _ g F k _ ρ i h L _ _ _ _ hh hd hL
  obtain ⟨_, hmono⟩ := hloc R K F.injective h hh
  have hle : localization_relation_of_weighted_sum_eq_zero K (F.den i) ≤ localization_relation_of_weighted_sum_eq_zero K h := hmono _ hd
  let : Algebra (localization_relation_of_weighted_sum_eq_zero K (F.den i)) (localization_relation_of_weighted_sum_eq_zero K h) := (Subalgebra.inclusion hle).toAlgebra
  have : IsScalarTower (localization_relation_of_weighted_sum_eq_zero K (F.den i)) (localization_relation_of_weighted_sum_eq_zero K h) K :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : Algebra (localization_relation_of_weighted_sum_eq_zero K (F.den i)) L :=
    ((algebraMap (localization_relation_of_weighted_sum_eq_zero K h) L).comp (algebraMap (localization_relation_of_weighted_sum_eq_zero K (F.den i)) (localization_relation_of_weighted_sum_eq_zero K h))).toAlgebra
  have : IsScalarTower (localization_relation_of_weighted_sum_eq_zero K (F.den i)) (localization_relation_of_weighted_sum_eq_zero K h) L :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have := subalgebra_of_localization_away hle
  exact (h_loc_23921 _ _ K _ (Submonoid.powers (algebraMap R _ h)) F.coord).2.1 L
    (ρ.regular i L hL)

end w_arith.AbelianHeights_1.PolynomialAlgebra_1
