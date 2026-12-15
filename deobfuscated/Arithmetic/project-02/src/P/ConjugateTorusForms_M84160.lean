import P.DiagonalComparisonConstantSpec_M99170
import P.WeightedResidueSubobject_M74154

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.Pri_101 Ari_102.Pri_101.prime_power_bound_condition Ari_102.Pri_101.PolynomialElimination_2 w_arith.E.ConstantFamily_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform prime_measure_space_2)

section Algebra
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

def height_one_prime_extension_condition (D : ℕ) (x : RelationTerm dep → witt_vector_ring p) (y : ι → witt_vector_ring p) : Prop :=
  ∀ β : RelationTerm dep, (WittVector.frobenius)^[D + β.1.2] (x β) = (WittVector.frobenius)^[dep β.1.1 - 1] (y β.1.1)

def weighted_filtration_image_after_mul (π : ∀ N : ℝ, Pol_101 (padic_matrix_set_transform p) dep →ₗ[padic_matrix_set_transform p] height_parameter_space p dep (padic_matrix_set_transform p) N) (e : Pol_101 (padic_matrix_set_transform p) dep) (y : ι → witt_vector_ring p) : Prop :=
  MvPolynomial.constantCoeff e = 1 ∧ ∀ N : ℝ, N ≤ p → ∀ (T : Finset ι) (θ : ℝ),
    ((weighted_filtration p dep (padic_matrix_set_transform p) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) θ).map (LinearMap.mulLeft (padic_matrix_set_transform p) e)).map (π N) =
      exists_bounded_integral_polynomial p dep (padic_matrix_set_transform p) N (weight_filtration_submodule dep (padic_matrix_set_transform p) y (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) θ)

def ThetaTranslationLaw {A : Type} [Ring A] [Algebra (padic_matrix_set_transform p) A] (D : ℕ) (t : Mat_100 (PolynomialElimination_2.relation_term_degree dep) →₀ A)
    (ϱ : Pol_101 (padic_matrix_set_transform p) dep →ₐ[padic_matrix_set_transform p] A) (e : Pol_101 (padic_matrix_set_transform p) dep) (x : RelationTerm dep → witt_vector_ring p) : Prop :=
  ∃ J ∈ local_sq_error_cutoff_estimate p (padic_matrix_set_transform p) t fun w => ∀ β, w β ≤ 2 * p ^ (D + β.1.2),
    ϱ e - val t x * J ∈ local_sq_error_cutoff_estimate p (padic_matrix_set_transform p) t fun w => (p : ℝ) ≤ ∑ β, (w β : ℝ) / (p : ℝ) ^ (D + β.1.2)
end Algebra

def witt_lift_with_theta_translation : Prop := ∀ (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ),
  ∃ π e, ∃ χ : (ι → witt_vector_ring p) → Pol_101 (padic_matrix_set_transform p) dep, PolynomialQuotientPresentation p dep (padic_matrix_set_transform p) π e ∧ (∀ y, weighted_filtration_image_after_mul π (χ y) y) ∧
    ∀ (A : Type) [Ring A] [Algebra (padic_matrix_set_transform p) A] (D : ℕ) (t : Mat_100 (PolynomialElimination_2.relation_term_degree dep) →₀ A), PeriodicSubmodule p (padic_matrix_set_transform p) t →
      (∀ I (β : RelationTerm dep), p ^ (D + β.1.2 + 1) ≤ exists_ring_maps_with_nilpotent_images p I β → t I = 0) →
      ∃ ϱ ν, Lift p (padic_matrix_set_transform p) D t e ϱ ν ∧ ∀ x y, height_one_prime_extension_condition D x y → ThetaTranslationLaw D t ϱ (χ y) x

def eventual_elimination_bounds : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Type) [Fintype B] [DecidableEq B] (j : B → ℕ)
  (Ω : Fin_101.{0} (padic_matrix_set_transform p)) (κ : ℝ) (X : TranslatedThresholdFamily p Ω j κ) (P : HomogeneousEliminationData), P.AffineRelationSystem j κ → ∀ c : ℕ, ∀ᶠ D in atTop, ∀ u : WittUnitFamily X D c,
    ∃ m : dist_le_of_observable_family_close X P D, ∀ (x : B → witt_vector_ring p) (T : Finset B) (Y : ℝ → Ω.Sub Unit), T.Nonempty →
      (∀ a, (X.Y 0 (exists_bounded_eliminant_of_invariant_family T) 0 a).transform_submodule (u.U x).1 ≤ Y (a - c / (p : ℝ) ^ D)) →
      ∀ d (a : ℝ), a ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - prime_power_bound_condition.bounded_complexity_of_uniform_implication p j D d β) → (m.a.G.fg_adjoin_and_is_transcendence_basis {d}).transform_submodule (complex_coordinate_components m.a.T x) ≤ m.lift (Y a)

section PrimeDepthApproximation
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : LocalMatrixApproximation dep)
structure WittFiltrationLengthComparison (y : ι → witt_vector_ring S.p) (T : Finset ι) (Y : ℝ → S.Ω.Sub Unit) : Prop where
  len : ∀ a, Fin_101.eta_100 (S.X.M S.P ⊓ Y a ⊔ S.X.Pol_101 S.P) = Fin_101.eta_100 (S.X.M S.P ⊓ S.X.Y 0 (exists_bounded_eliminant_of_invariant_family (exists_field_extension_of_integral dep T)) 0 a ⊔ S.X.Pol_101 S.P)
  move : ∃ (x : RelationTerm dep → witt_vector_ring S.p) (e : Pol_101 (padic_matrix_set_transform S.p) dep), weighted_filtration_image_after_mul S.h.π e y ∧ ThetaTranslationLaw S.exists_continuous_polynomial_divided_difference S.m.a.T S.h.ϱ e x ∧
    ∀ d (a : ℝ), a ≤ ∑ β ∈ exists_field_extension_of_integral dep T, (S.P.A + S.P.Δ - 3 - prime_power_bound_condition.bounded_complexity_of_uniform_implication S.p (transform_germ_unique dep) S.exists_continuous_polynomial_divided_difference d β) →
      (S.m.a.G.fg_adjoin_and_is_transcendence_basis {d}).transform_submodule (complex_coordinate_components S.m.a.T x) ≤ S.m.lift (Y a)
def ConjugateTorusForms (Z : S.Ω.Sub Unit) (b : Submodule (padic_matrix_set_transform S.p) (height_parameter_space S.p dep (padic_matrix_set_transform S.p) S.P.N)) : Prop :=
  (∃ y T Y θ, (exists_field_extension_of_integral dep T).Nonempty ∧ WittFiltrationLengthComparison S y T Y ∧
    Z = S.X.M S.P ⊓ Y ((exists_field_extension_of_integral dep T).card * S.P.A - θ) ⊔ S.X.Pol_101 S.P ∧
    b = exists_bounded_integral_polynomial S.p dep (padic_matrix_set_transform S.p) S.P.N (weight_filtration_submodule dep (padic_matrix_set_transform S.p) y (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) θ)) ∨ S.Pair Z b
end PrimeDepthApproximation

def witt_filtration_controlled_product_bound : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (C₀ : ℝ),
  uniform_local_approximation_condition dep (pairing_growth_constant (o097893 dep) C₀) 1 fun S C => ∀ t, S.GeneralPosition_1 t C₀ → ∀ y T Y θ, (exists_field_extension_of_integral dep T).Nonempty → WittFiltrationLengthComparison S y T Y →
    Con_101.is_term_conditional_prod (S.exists_compact_nonvanishing_control_1 t (S.X.M S.P ⊓ Y ((exists_field_extension_of_integral dep T).card * S.P.A - θ) ⊔ S.X.Pol_101 S.P))
      (S.subobject_of_weighted_submodule t (exists_bounded_integral_polynomial S.p dep (padic_matrix_set_transform S.p) S.P.N (weight_filtration_submodule dep (padic_matrix_set_transform S.p) y (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero T) θ))) ≤ C * S.P.ε * S.X.analytic_at_of_local_condition S.P

def has_nonzero_specialization : Prop := ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ),
  uniform_local_approximation_condition dep (pairing_bound_1 (o097893 dep)) 1 fun S C => ∀ (α : Type) (Z : α → S.Ω.Sub Unit) b (x y : BoundedLatticePairs α),
    (x.box_parametrization_principle fun a => ConjugateTorusForms S (Z a) (b a)) → (y.box_parametrization_principle fun a => ConjugateTorusForms S (Z a) (b a)) →
    |Con_101.rel (x.eval Z) (y.eval Z) - S.X.analytic_at_of_local_condition S.P * (subspace_distance_3 (x.eval b) (y.eval b) /
      Module.finrank (padic_matrix_set_transform S.p) (height_parameter_space S.p dep (padic_matrix_set_transform S.p) S.P.N))| ≤ C * (matrix_list_prod_bound x + matrix_list_prod_bound y) * S.P.ε * S.X.analytic_at_of_local_condition S.P

def polynomial_family_condition_18 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : prime_measure_space_2 p) (n : ℕ) (ζ : IndependentSum W n) (ξ : local_measure_index W n)
  (κ σ : ℝ) (l : ℝ≥0) {ι A A' : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A] [Fintype A'] [DecidableEq A']
  (dep : ι → ℕ) (Z : A → characteristic_locus → ZMod (p ^ n)) (w : G.NormalizedWeightCoordinates dep → A → witt_vector_ring p) (Z' : A' → characteristic_locus → ZMod (p ^ n))
  (w' : G.NormalizedWeightCoordinates dep → A' → witt_vector_ring p) (x : BoundedLatticePairs (G.WeightedResidueData dep (ι → witt_vector_ring p))), ExactFibreBounds ζ ξ κ l → siegel_uniformization_1 (fun ω α => Z α ω) →
    IntegralDifferentialBasis (Matrix.of w) → siegel_uniformization_1 (fun ω α => Z' α ω) → IntegralDifferentialBasis (Matrix.of w') →
    Con_101.val (x.eval (weighted_residue_subobject ξ Z w σ)) = Con_101.val (x.eval (weighted_residue_subobject ξ Z' w' σ))

def polynomial_family_estimate_6 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : prime_measure_space_2 p) (n : ℕ) (ζ : IndependentSum W n) (ξ : local_measure_index W n)
  (κ : ℝ) (l : ℝ≥0) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (E : G.NormalizedWeightCoordinates dep → characteristic_locus → ZMod (p ^ n))
  (s : Finset (ι → witt_vector_ring p)), p ≠ 2 → (∀ i, dep i ≤ n) → ExactFibreBounds ζ ξ κ l → siegel_uniformization_1 (fun ω α => E α ω) →
    ∃ (d : ModularDivisibilityData ζ κ (transform_germ_unique dep) E) (c : ℕ), ∀ᶠ D in atTop, ∃ u : WittUnitFamily d.exists_iterate_stable_prime_subset D c, ∀ y ∈ s, ∀ x, height_one_prime_extension_condition D x y →
      ∀ (T : Finset (RelationTerm dep)) (a : ℝ), (d.exists_iterate_stable_prime_subset.Y 0 (exists_bounded_eliminant_of_invariant_family T) 0 a).transform_submodule (u.U x).1 ≤
        weighted_residue_subobject ξ E (fun α => Pi.single α 1) 1
          ⟨fun i => (WittVector.frobenius)^[dep i - 1] (y i), exists_bounded_eliminant_of_invariant_family T, 0, a - c / (p : ℝ) ^ D⟩

def witt_product_bound_of_measure_comparison : Prop := finite_measure_condition_33 → finite_measure_condition_25 → finite_measure_comparison_1 → witt_filtration_controlled_product_bound
def homogeneous_system_condition : Prop := finite_measure_condition_3 → witt_filtration_controlled_product_bound → pair_compatibility → fractional_transform_condition → finite_measure_condition_33 → finite_measure_condition_26 → has_nonzero_specialization
def prime_power_bound_of_measure_uniformity : Prop := witt_lift_with_theta_translation → eventual_elimination_bounds → polynomial_family_condition_18 → polynomial_family_estimate_6 → has_nonzero_specialization →
  prime_degree_bound_condition comparisonConstantDiagonal_1

end w_arith.AllDegreesForm_1
