import P.DifferentialGeneratingSystem_M30939
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.UniformPrimeMatrixCondition_M78803
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace
open Matrix MvPowerSeries
variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p}
section
variable {L : ℕ} (a a' : integral_matrix_polynomial_bound.AnalyticLocalSection e.w 𝒞 e.s L) {A : Type} [CommRing A]
variable (r : BoundedProductRing e.toLoc)
end
variable {r : BoundedProductRing e.toLoc} {N : ℕ} (𝔞 : period_map_absolute_value_bound r N)
def bounded_product_condition (h_arg_2719 : ℕ) (Sₜ : PolynomialMethods.Y.BoundedCoefficientFamily) (Q : ∀ {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] (e : RationalMatrixAlgebraConditions D 𝒞 p), BoundedProductRing e.toLoc → ℕ → Prop) : Prop :=
  uniform_prime_matrix_condition_1 (h_arg_2719 := h_arg_2719) (Sₜ := Sₜ) fun e c => ∀ r, Q e r c
theorem bounded_product_condition.up {h_arg_6028 h_arg_2719 h_arg_4810 : ℕ} {Sₜ h_arg_9256 : PolynomialMethods.Y.BoundedCoefficientFamily} {Q} (h_arg_10291 : bounded_product_condition (h_arg_2719 := h_arg_6028) (Sₜ := h_arg_9256) Q) [h_loc_15278 : PolynomialMethods.Y.has_normalized_inverse_data Sₜ h_arg_9256 h_arg_4810]
    [PolynomialMethods.Y.Le (Nat.add h_arg_6028 h_arg_4810) h_arg_2719] : bounded_product_condition (h_arg_2719 := h_arg_2719) (Sₜ := Sₜ) Q := finite_scale_index.RankedValueSpace.uniform_prime_matrix_condition_1.up h_arg_10291
def subspace_weight_transfer : Prop := uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 9)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun e _ => universal_derivation_condition e fun {M} a O _ j φ => ∀ N, ∀ a' ∈ e.𝒜 M, ∀ c ∈ e.𝒜 M, ∀ η g κ x G (x' : c.R →+* O) Γ,
  integral_matrix_polynomial_bound.Over c a' η g 1 → transform_compatible_at e a φ x G → IsUnit (exists_open_root_multiplicity_bound e.H e.μ G) → IntegralFieldRealization e c j x' →
  subspace_weight e N a a' κ j x (x'.comp η) (g.1.map x' * Γ) → subspace_weight e N a c κ j x x' Γ
def prime_ideal_condition_7 : Prop := uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 2)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {D _ p _} e _ => ∀ L N, ∀ a ∈ e.𝒜 L, ∀ a' ∈ e.𝒜 L, ∀ κ (A : Type) [CommRing A] (j : e.W →+* A) x x' Γ,
  (∀ (B : Type) [CommRing B] (β : A →+* B), (matrix_point_compatibility e N a a' κ j x x' Γ → matrix_point_compatibility e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β)) ∧
    (Function.Injective β → matrix_point_compatibility e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β) → matrix_point_compatibility e N a a' κ j x x' Γ) ∧
    (IsSaturated_1 p β → IsRegular (p : B) → subspace_weight e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β) → subspace_weight e N a a' κ j x x' Γ)) ∧
  (subspace_weight e N a a' κ j x x' Γ → (∀ (B : Type) [CommRing B] (β : A →+* B), subspace_weight e N a a' κ (β.comp j) (β.comp x) (β.comp x') (Γ.map β)) ∧
    (comm_ring_condition p A → matrix_point_compatibility e N a a' κ j x x' Γ ∧ RingBifiltration e.H e.μ Γ) ∧ (∀ κ', matrix_congruent_at_level L κ κ' → subspace_weight e N a a' κ' j x x' Γ) ∧
    ∀ L' d, ∀ b ∈ e.𝒜 L', ∀ b' ∈ e.𝒜 L', ∀ η g α η' g' α', ∀ κ' ∈ exists_subgroup_matrix_decomposition D p 3, Nat.Coprime d p → L' * d ^ 2 ∣ L → 3 ∣ L' → κ ∈ exists_subgroup_matrix_decomposition D p 3 →
      integral_matrix_polynomial_bound.WeightedPullbackData D D d α → integral_matrix_polynomial_bound.WeightedPullbackData D D d α' → integral_matrix_polynomial_bound.Over a b η g α → integral_matrix_polynomial_bound.Over a' b' η' g' α' → κ' * skew_adjoint_of_hermitian_contraction p α = skew_adjoint_of_hermitian_contraction p α' * κ →
      subspace_weight e N b b' κ' j (x.comp η) (x'.comp η') (g'.1.map x' * Γ * g⁻¹.1.map x))
def prime_ideal_lifting_condition : Prop := uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 5)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {D _ p _} e _ => ∀ L L', ∀ a ∈ e.𝒜 L, ∀ b ∈ e.𝒜 L', ∀ η g α d, Nat.Coprime d p → integral_matrix_polynomial_bound.WeightedPullbackData D D d α →
  integral_matrix_polynomial_bound.Over a b η g α → ∀ (A : Type) [CommRing A] (x : a.R →+* A), (∀ φ G k, comm_ring_condition p A → Lift p φ →
    (matrix_endomorphism_condition a φ G x (k * g.1.map x) ↔ matrix_endomorphism_condition b φ G (x.comp η) k)) ∧ ∀ I (π : A) x' Y, BoundedMatrixComparison p I π → dist_le_of_observable_family_close (Ideal.span {π}) x x' →
    matrix_lift_condition a I x x' Y → matrix_lift_condition b I (x.comp η) (x'.comp η) (g.1.map x' * Y * g⁻¹.1.map x)
def bounded_product_prime_ideal_condition : Prop := bounded_product_condition (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 5)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {_ _ p _} e r _ => LaurentSeriesSpecialization e → ∀ M : ℕ, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M), ∀ a' ∈ e.𝒜 (3 * M),
  ∀ N κ f f' Γ k k' j d, power_series_matrix_condition a a' r N κ f f' (k'⁻¹ * Γ * k) → bounded_lattice_pairs_of_mem p e.H ⊤ (2 * N) Γ → (∀ l ∈ ({k, k'} : Set _), valuation_transform_condition e.H ⊤ l ∧ RingBifiltration e.H e.μ l) →
  r.idempotent_transform_condition ⊤ j Γ → 2 * j ≤ d → ∀ (i : BasePointFreeForms 1 e.W →+* r.A d) (u π : r.A d), (r.A d).subtype.comp i = r.ι → u.1 = p * r.τ⁻¹.1 ^ d →
  π.1 = p * r.τ⁻¹.1 ^ j → ∃ x' Y, dist_le_of_observable_family_close (Ideal.span {π}) (i.comp f') x' ∧ matrix_lift_condition a' (Ideal.span {u}) (i.comp f') x' Y ∧
    subspace_weight e N a a' κ (r.ι.comp C) (r.ι.comp f) ((r.A d).subtype.comp x') ((Y * (k'⁻¹ * Γ * k).map i).map (r.A d).subtype) ∧
    ∀ t ev, r.IntegralMatrixHypotheses d t ev → ∃ α y, IndicatorDecomposition e N a a' κ α y (ev.comp (i.comp f)) (ev.comp x') ((Y * (k'⁻¹ * Γ * k).map i).map ev)
def orbit_approximation_matrix_bounds : Prop := bounded_product_condition (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 15)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {D _ p _} e r _ => LaurentSeriesSpecialization e → ∀ N (𝔞 : period_map_absolute_value_bound r N) (P : WittCoordinateLift e), DifferentialGeneratingSystem P 𝔞.h 𝔞.b → P.a ∈ exists_subgroup_matrix_decomposition D p 3 →
  ∀ M : ℕ, M.Coprime p → ∀ a ∈ e.𝒜 (3 * M ^ 2), ∀ x E, a.power_series_evaluation_condition (e.ι.comp x) P.y E → ∃ a' x' Q, 𝔞.SiegelGeneratorStep a a' x x' P Q
def prime_level_condition : Prop := bounded_product_condition (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 17)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {D _ p _} e r _ => LaurentSeriesSpecialization e → ∀ N (𝔞 : period_map_absolute_value_bound r N) (M : ℕ) (P Q : WittCoordinateLift e), M.Coprime p → DifferentialGeneratingSystem P 𝔞.h 𝔞.b → 𝔞.EtaleSolution M P Q →
  P.a ∈ exists_subgroup_matrix_decomposition D p 3 → Q.a ∈ exists_subgroup_matrix_decomposition D p 3 → ∀ a ∈ e.𝒜 (3 * M ^ 2), ∀ a' ∈ e.𝒜 (3 * M ^ 2), ∀ x E x' E', a.power_series_evaluation_condition x P.y E → a'.power_series_evaluation_condition x' Q.y E' →
    ∃ x₀ x₀', x = e.ι.comp x₀ ∧ x' = e.ι.comp x₀' ∧ 𝔞.SiegelGeneratorStep a a' x₀ x₀' P Q
def exists_unique_rational_box_approximation : Prop := bounded_product_condition (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 21)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun e r _ => LaurentSeriesSpecialization e → ∀ N (𝔞 : period_map_absolute_value_bound r N) (P : WittCoordinateLift e), DifferentialGeneratingSystem P 𝔞.h 𝔞.b → (∃ Q, 𝔞.RationalBoxApproximation P Q) ∧
  ∀ Q Q', 𝔞.RationalBoxApproximation P Q → 𝔞.RationalBoxApproximation P Q' → Eq Q Q'
def prime_ideal_comparison_condition : Prop := uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 5)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {D _ p _} e _ => LaurentSeriesSpecialization e → universal_derivation_condition e fun {M} a O _ j φ => ∀ N, ∀ a' ∈ e.𝒜 M, ∀ κ ∈ exists_subgroup_matrix_decomposition D p 3, ∀ (B : Type) [CommRing B]
  (i : e.W →+* B) (ψ : B →+* B) (β : B →+* PowerSeries O) (φ' : PowerSeries O →+* PowerSeries O) x x' G G' Γ Z, comm_ring_condition p B → Lift p ψ →
  IsSaturated_1 p β → β.comp i = PowerSeries.C.comp j → φ' .X = .X ^ p → (∀ c, φ' (.C c) = .C (φ c)) → φ'.comp β = β.comp ψ →
  transform_compatible_at e a ψ x G → transform_compatible_at e a' ψ x' G' → IsUnit (exists_open_root_multiplicity_bound e.H e.μ G) → Pair p e.H e.μ ⊤ ψ (2 * N) G G' Γ → wit_100 e.H e.μ ⊤ Z →
  RingBifiltration e.H e.μ (ex e.H ((p : B) • Z) * Γ) → let β₀ := PowerSeries.constantCoeff.comp β
  ValuationPreservingRealization a a' N κ j (β₀.comp x) (β₀.comp x') (Γ.map β₀) → ValuationPreservingRealization a a' N κ i x x' Γ
def prime_differential_generation : Prop := bounded_product_condition (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 12)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun e r _ => LaurentSeriesSpecialization e → ∀ N (𝔞 𝔟 : period_map_absolute_value_bound r N) P Q, 𝔞.b = 𝔟.b → 𝔞.h = 𝔟.h → 𝔞.h' = 𝔟.h' → 𝔞.RationalBoxApproximation P Q → 𝔟.RationalBoxApproximation P Q
def ideal_lie_congruence_condition : Prop := bounded_product_condition (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 15)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun e r _ => LaurentSeriesSpecialization e → ∀ N (𝔞 : period_map_absolute_value_bound r N) P Q P' Q' h h' G₀', 𝔞.RationalBoxApproximation P Q → rational_matrix_point_condition P P' → rational_matrix_point_condition Q Q' → DifferentialGeneratingSystem P' h 𝔞.b →
  e.CompatibleLieCongruences ⊤ 𝔞.b h' G₀' → e.transform_relation 𝔞.h' h' → DifferentialGeneratingSystem Q' (e.twisted_mul_iterate 𝔞.b N h') 𝔞.b → ∃ 𝔟 : period_map_absolute_value_bound r N, 𝔟.b = 𝔞.b ∧ 𝔟.h = h ∧ 𝔟.h' = h' ∧ 𝔟.RationalBoxApproximation P' Q'
def exists_transformed_differential_generators : Prop := uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 15)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun e _ => ∀ (P : WittCoordinateLift e) h b, (DifferentialGeneratingSystem P h b → (∃ G, e.CompatibleLieCongruences ⊤ b h G) ∧ (∀ Q, Eq P Q → DifferentialGeneratingSystem Q h b) ∧
    (∀ η ∈ e.eventual_transform_set, DifferentialGeneratingSystem (P.exists_congruent_factor η) h b) ∧ ∀ N h' G, e.CompatibleLieCongruences ⊤ b h' G → e.CompatibleLieCongruences ⊤ b (e.twisted_mul_iterate b N h') (G.map (e.valuation_ring_endomorphism ^ N : _ →+* _))) ∧
  ∀ h' G, CompatibleLevelCorrespondences P h b → e.transform_relation h h' → e.CompatibleLieCongruences ⊤ b h' G → ∃ Q, rational_matrix_point_condition P Q ∧ DifferentialGeneratingSystem Q h' b
def prime_ideal_reduction_condition_2 : Prop := bounded_product_condition (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 19)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun e r _ => LaurentSeriesSpecialization e → ∀ N (𝔞 : period_map_absolute_value_bound r N) P Q, 𝔞.RationalBoxApproximation P Q → (∀ η ∈ e.eventual_transform_set, 𝔞.RationalBoxApproximation (P.exists_congruent_factor η) (Q.exists_congruent_factor η)) ∧
  ∀ g ∈ growth_subalgebra.G e.H ⊤ ⊤, ∃ 𝔟 : period_map_absolute_value_bound r N, 𝔟.b = g * 𝔞.b * (g.map e.σ)⁻¹ ∧ 𝔟.h' = g * 𝔞.h' ∧ 𝔟.RationalBoxApproximation (P.exists_fraction_of_adjoin_eq g) (Q.exists_fraction_of_adjoin_eq g)
def prime_ideal_hypothesis : Prop := bounded_product_condition (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 12)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun e r _ => ∀ N (𝔞 : period_map_absolute_value_bound r N) P Q P' Q', 𝔞.RationalBoxApproximation P Q → RationalAndLocalMatrixData e.v.σ P P' → RationalAndLocalMatrixData e.v.σ Q Q' →
  ∃ 𝔟 : period_map_absolute_value_bound r N, 𝔟.b = 𝔞.b.map e.σ ∧ 𝔟.h' = 𝔞.h'.map e.σ ∧ 𝔟.RationalBoxApproximation P' Q'
def prime_ideal_condition_12 : Prop := bounded_product_condition (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 20)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {_ _ p _} e r c => LaurentSeriesSpecialization e → ∀ N P h b h' Q Λ (Δ : PowerSeriesFrobeniusLift Λ P) (Δ' : PowerSeriesFrobeniusLift Λ Q), CompatibleLevelCorrespondences P h b → witt_lift_comparison r N P h' Q →
  e.SiegelGeometryCoreHypotheses Λ e.μ b Δ.h → e.SiegelGeometryCoreHypotheses Λ e.μ b h' → ∃ U U' ev eval_sum_eq_zero_map g, Δ.power_series_evaluation_condition (p ^ (-1 / (c * p ^ (N + 1)) : ℝ)) U ev 1 ∧
    Δ'.power_series_evaluation_condition (p ^ (-1 / (c * p ^ (N + 1)) : ℝ)) U' eval_sum_eq_zero_map g ∧ orbit_approximation (p ^ (2 * N)) U U' ∧
      ∀ i j, e.v.ν (g i j) ≤ p ^ (2 * N) ∧ e.v.ν (g⁻¹ i j) ≤ p ^ (2 * N)
end finite_scale_index.RankedValueSpace
