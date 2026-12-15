module
public import P.FiniteFieldConditionOfPolynomialData_M50270
public import P.PolynomialBoundCondition_M10082
public import P.LocalDivisorSpaces_M06901

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.PolynomialAlgebra_1

open MvPolynomial w_arith.number_field_valuation_condition_1 TensorProduct valuation_level_condition

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ}

structure CompatibleCoordinateModel (F : ProjectiveChartData R K g) (B : Type) [CommRing B] [Algebra R B] [Algebra B K] where
  base : Fin g → F.rank_condition_eq
  polynomial_eq_1 : GeneratingPointData B F.rank_condition_eq g F.coord
  deriv_eq : ∀ j f, polynomial_eq_1.deriv j f = F.deriv j f
  eq_trans_2 : polynomial_eq_1.index_eq = F.index_eq
  residue_value_eq : polynomial_eq_1.volume = F.volume
  scaled_minor_formula : ∀ E, polynomial_eq_1.minor E = algebraMap R B (F.minor E)
  polynomial_compatibility_7 : IsUnit (polynomial_eq_1.minor base)
  injective : Function.Injective (algebraMap B K)
  smooth : ∀ c, Algebra.Smooth B (exists_chart_for_parameter_fiber B F.coord c)
  faithful : ∀ c, polynomial_eq_1.is_admissible_coordinate c
  eventually_filtration_succ_eq : coordinate_tuple_condition_2 B F.coord
  frobenius_lift_approximation : ∀ (T : Type) [CommRing T] [Algebra B T] (q m : ℕ), F.order ≤ m →
    quotient_homogeneous_piece_growth (evaluation_ideal B T F.coord) q m
  rank_le : Module.rank B (local_sq_error_cutoff_estimate B F.coord F.order) ≤ (F.rank + 1 : ℕ)
  form : F.CommonFormallyEtaleHypersurfaceChart → local_sq_error_cutoff_estimate B F.coord (F.order + 2) →ₗ[B] B
  coefficient_bound_5 : ∀ l γ, form l ⟨relation_term_combination F.coord γ, monomial_mem_span_1 _ _ _⟩ =
    algebraMap R B (F.padic_coordinate_eval l γ)
  local_polynomial_condition_3 : ∃ s : F.CommonFormallyEtaleHypersurfaceChart → local_sq_error_cutoff_estimate B F.coord (F.order + 2), ∀ t, t = ∑ l, form l t • s l
  independent : ∀ (A : Type) [Field A] (x : B →+* A), (F.reduction_of_canonical_height_hypotheses : A) ≠ 0 →
    ∃ β : Fin F.rank → Fin F.order → F.index_type,
      LinearIndependent A fun b (l : (Fin g → F.rank_condition_eq) × Fin g × F.CommonFormallyEtaleHypersurfaceChart) => x (form l.2.2
        ⟨_, polynomial_eq_1.mem_error_cutoff_succ F.selected_coordinate_ne_zero_of_minor_ne_zero l.1 l.2.1 F.origin
          (monomial_mem_span_1 _ F.coord (β b))⟩)
  exists_point : ∀ (A : Type) [Field A] (x : B →+* A),
    ∃ e : exists_chart_for_parameter_fiber B F.coord F.origin →+* A, ∀ b, e (algebraMap _ _ b) = x b
  localization_comp_eq : Algebra.FormallySmooth ℤ B
  polynomial_instance : Algebra.FormallySmooth R B
  univariate_coordinate_grading : ∀ f, ScaledCoordinateDerivations ℤ (fun i => algebraMap R B (F.frame f i))
    (algebraMap R B (F.jacobian f))

variable (F : ProjectiveChartData R K g) (B T : Type) [CommRing B] [Algebra R B] [Algebra B K]
  [CommRing T] [Algebra B T]

abbrev approximate_root_translation_type : Type := ApproximateRootTranslations g F.order (F.order + 2) F.index_type B (witt_transform_of_linear_independent B F.coord) T
  (T ⊗[B] witt_transform_of_linear_independent B F.coord)

abbrev filtration_condition : Prop := PointTransferHypotheses B T F.selected_coordinate_ne_zero_of_minor_ne_zero F.origin F.order

abbrev tensor_coordinate_unit : F.index_type → (T ⊗[B] witt_transform_of_linear_independent B F.coord)ˣ :=
  tensor_coordinate_unit_1 B T F.selected_coordinate_ne_zero_of_minor_ne_zero F.origin

abbrev base_change_coordinate_map (m : ℕ) : T ⊗[B] local_sq_error_cutoff_estimate B F.coord m →ₗ[T] T ⊗[B] witt_transform_of_linear_independent B F.coord :=
  (coordinate_estimate_map B F.coord F.origin m).baseChange T

variable {F B T}

abbrev polynomial_index_translation_test_family (𝒟 : approximate_root_translation_type F B T) : Type :=
  𝒟.TranslationTestFamily (Fin F.order → F.index_type) ((Fin g → F.rank_condition_eq) × Fin g × F.CommonFormallyEtaleHypersurfaceChart)

namespace CompatibleCoordinateModel

variable (π : CompatibleCoordinateModel F B)

def weighted_norm_mul_le (i : Fin g) : B := coordinate_factor_2 (π.polynomial_eq_1.minor π.base) i

def exists_nonzero_coeff_expansion (E : Fin g → F.rank_condition_eq) (j i : Fin g) : B :=
  π.polynomial_eq_1.minor (Function.update E j (π.base i)) * π.weighted_norm_mul_le i

def LargeParameterHypotheses (𝒟 : approximate_root_translation_type F B T) : Prop :=
  𝒟.base = algebraMap B T ∧ (∀ v, 𝒟.red v = (1 : T) ⊗ₜ[B] v) ∧
    𝒟.local_ideal_lift = coordinate_subalgebra B (coordinate_ratio_unit B F.selected_coordinate_ne_zero_of_minor_ne_zero F.origin) ∧
    𝒟.exists_chart_for_parameter_fiber = coordinate_subalgebra T (tensor_coordinate_unit F B T) ∧
    (∀ c, 𝒟.pole c = ((tensor_coordinate_unit F B T c)⁻¹ : (T ⊗[B] witt_transform_of_linear_independent B F.coord)ˣ)) ∧
    𝒟.origin = F.origin ∧ ∀ i (v : witt_transform_of_linear_independent B F.coord),
      algebraMap B K (π.weighted_norm_mul_le i) * (𝒟.coordinate_derivations_1 i v : K) = π.polynomial_eq_1.field π.base i v

def admissible_index_measure {𝒟 : approximate_root_translation_type F B T} (μ : polynomial_index_translation_test_family 𝒟) : Prop :=
  (∀ β, (μ.func β : T ⊗[B] witt_transform_of_linear_independent B F.coord) = ∏ i, (tensor_coordinate_unit F B T (β i) : T ⊗[B] _)) ∧
    ∀ E j l (ω : 𝒟.filtered_piece_le_homogeneous_image) (t : T ⊗[B] local_sq_error_cutoff_estimate B F.coord (F.order + 2)),
      algebraMap B T (π.polynomial_eq_1.minor π.base) • base_change_coordinate_map F B T _ t =
        ∑ i, algebraMap B T (π.exists_nonzero_coeff_expansion E j i) • (ω : Fin g → T ⊗[B] witt_transform_of_linear_independent B F.coord) i →
      μ.form (E, j, l) ω = base_change_functional B T (π.form l) t

end CompatibleCoordinateModel

def degree_family_compatible {𝒟 : approximate_root_translation_type F B T} (Γ : 𝒟.CompatibleDegreeFamilies) : Prop :=
  (∀ (d : ℤ) b, b ∈ Γ.graded_pieces d ↔ F.scale (algebraMap B K b) = 2 ^ d * algebraMap B K b) ∧
    ∀ (d : ℤ) (v : witt_transform_of_linear_independent B F.coord), v ∈ Γ.degree d ↔ F.scale v = 2 ^ d * (v : K)

variable (F) in
def relative_module_height (i : Fin g) : ℤ :=
  if (i : ℕ) = 0 then F.zero_value + (g - 1 : ℤ) * F.unit_value_1 else -F.unit_value_1

end w_arith.AbelianHeights_1.PolynomialAlgebra_1
