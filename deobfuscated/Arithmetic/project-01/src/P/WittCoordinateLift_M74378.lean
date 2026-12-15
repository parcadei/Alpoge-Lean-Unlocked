import P.NumberFieldCoordinateConditions_M98204
import P.PolynomialSizeBounds_M04614
import P.IsHypersurfacePresentation_M09621
import P.BoundedLatticePairs_M22533
set_option autoImplicit false
noncomputable section
namespace estimate_le_of_index_le
open MvPolynomial Filter DynamicalSetting_1 Ana_100.A analytic_germ_over
abbrev WittCoordinateLift (N : ℕ) := Fin (N + 1) → ℂ
abbrev IsRationalIsomorphismWithDenominators (N M : ℕ) := Fin (N + 1) ⊕ Fin (M + 1) → ℂ
section differential_membership_iff
variable {ι : Type} (b : ℕ)
def BoundedProjectionData (U Z : Set (ι → ℂ)) : Prop := ∃ A : Fin b → PadicComplexValuation ι, (∀ i, (A i).totalDegree ≤ b) ∧ Z = {x ∈ U | ∀ i, eval x (A i) = 0}
def polynomial_set_condition_1 (r : ℕ) (S : Set (ι → ℂ)) : Prop := ∀ π : Fin r → PadicComplexValuation ι, (∀ i, (π i).totalDegree ≤ 1) →
  ∃ A : PadicComplexValuation (Fin r), A ≠ 0 ∧ A.totalDegree ≤ b ∧ ∀ x ∈ S, eval (ev π x) A = 0
def polynomial_locus_condition (r : ℕ) (S : Set (ι → ℂ)) : Prop := ∃ (π : Fin r → PadicComplexValuation ι) (B : PadicComplexValuation (Fin r)), (∀ i, (π i).totalDegree ≤ 1) ∧ B ≠ 0 ∧ B.totalDegree ≤ b ∧
  ∀ t, eval t B ≠ 0 → ∃ x ∈ S, ev π x = t
def root_algebra_compatibility (Z : Set (ι → ℂ)) : Prop := ∃ r ≤ b, ∃ a ≤ b, polynomial_locus_condition b r Z ∧ polynomial_set_condition_1 a (r + 1) Z ∧
  ∀ A : PadicComplexValuation ι, A.totalDegree ≤ a → (∀ x ∈ Z, eval x A = 0) ∨ polynomial_set_condition_1 b r {x ∈ Z | eval x A = 0}
variable {N M d : ℕ}
def is_projective_tensor_power (Y : Set (WittCoordinateLift N)) : Prop := BoundedProjectionData b {x | x ≠ 0} Y ∧ root_algebra_compatibility b Y ∧ ∀ x ∈ Y, ∀ c : ℂ, c ≠ 0 → c • x ∈ Y
def coordinate_scale_bound (Γ : Set (IsRationalIsomorphismWithDenominators N M)) : Prop := BoundedProjectionData b (encard_bounded_polynomial_pairs_le ℂ N M) Γ ∧ root_algebra_compatibility b Γ ∧
  ∀ p ∈ Γ, ∀ s t : ℂ, s ≠ 0 → t ≠ 0 → Sum.elim (s • (p ∘ .inl)) (t • (p ∘ .inr)) ∈ Γ
def complex_parameter_condition_1 (θ : ProjectiveEndomorphismData ℂ M d) (q : ℕ) (κ : ℂ) (R : Set (IsRationalIsomorphismWithDenominators M M)) : Prop := κ ≠ 0 ∧ (∀ x : WittCoordinateLift M, Sum.elim x (0 : WittCoordinateLift M) ∈ R → x = 0) ∧
  ∀ x y, Sum.elim x y ∈ R → (∀ c : ℂ, Sum.elim (c • x) (c ^ q • y) ∈ R) ∧ Sum.elim (θ.cont_diff_at_complex_linear_apply x) (κ • θ.cont_diff_at_complex_linear_apply y) ∈ R
def projective_set_condition (θ : ProjectiveEndomorphismData ℂ M d) (S : Set (WittCoordinateLift M)) : Prop := ∃ q ≤ b, ∃ κ R, ∃ g : PadicComplexValuation (Fin (M + 1)), 2 ≤ q ∧ BoundedProjectionData b Set.univ R ∧ complex_parameter_condition_1 θ q κ R ∧ g.totalDegree ≤ b ∧
  (∃ x ∈ S, eval x g ≠ 0) ∧ ∀ x ∈ S, eval x g ≠ 0 → ∃ y ∈ S, Sum.elim x y ∈ R
def WeightedIrreducibilityBounds (f : ProjectiveEndomorphismData ℂ N d) (Y : Set (WittCoordinateLift N)) : Prop := is_projective_tensor_power b Y ∧ ∃ n ≤ b, ∃ j ≤ b, ∃ M ≤ b, ∃ (θ : ProjectiveEndomorphismData ℂ M (d ^ j)) (S : Set (WittCoordinateLift M)) (Γ Z : Set (IsRationalIsomorphismWithDenominators N M)) (g : PadicComplexValuation _),
  1 ≤ j ∧ is_projective_tensor_power b S ∧ projective_set_condition b θ S ∧ coordinate_scale_bound b Γ ∧ coordinate_scale_bound b Z ∧ Z ⊆ Γ ∧ (∀ p ∈ Γ, Sum.elim (f.cont_diff_at_complex_linear_apply^[j] (p ∘ .inl)) (θ.cont_diff_at_complex_linear_apply (p ∘ .inr)) ∈ Γ) ∧
    (· ∘ Sum.inr) '' Z = S ∧ (· ∘ Sum.inl) '' Z = f.cont_diff_at_complex_linear_apply^[n] '' Y ∧ g.totalDegree ≤ b ∧ (∃ p ∈ Z, eval p g ≠ 0) ∧
      ∀ p ∈ Γ, p ∘ .inr ∈ S → eval p g ≠ 0 → p ∈ Z
def PeriodIsogenyData (f : ProjectiveEndomorphismData ℂ N d) (Z : Set (WittCoordinateLift N)) : Prop := ∀ x ∈ Z, ∃ V, x ∈ V ∧ V ⊆ Z ∧ WeightedIrreducibilityBounds b f V
def uniform_number_field_property_2 [Fintype ι] (Λ : ℕ) (y : ι → ℂ) : Prop := ∃ e ≤ b, ∃ q ≤ b, ∃ a a' : (Fin e → ι) → ℤ, 0 < e ∧ sum_nat_abs_coeff_le a ≤ b ∧ 0 < q ∧ 3 ^ (Λ * e) * sum_nat_abs_coeff_le a' ≤ q ∧
  q * dot_singleton_coordinate a (fun u => ∏ i, y (u i)) = dot_singleton_coordinate a' (fun u => ∏ i, y (u i)) ∧ dot_singleton_coordinate a (fun u => ∏ i, y (u i)) ≠ 0
def complex_polynomial_family_condition (f : ProjectiveEndomorphismData ℂ N d) : Prop := N ≤ b ∧ ∃ m ≤ b, ∃ G : Fin (N + 1) → Fin (N + 1) → PadicComplexValuation (Fin (N + 1)),
  (∀ i j, total_degree_and_coeff_size_bound b (G i j) ∧ (G i j).IsHomogeneous m) ∧ ∀ x i, x i ^ (m + d) = ∑ j, eval x (G i j) * f.cont_diff_at_complex_linear_apply x j
def projective_endomorphism_image_condition (f : ProjectiveEndomorphismData ℂ N d) (Y Z : Set (WittCoordinateLift N)) : Prop := Sized_1 b Z ∧ Z ⊆ Y ∧ PeriodIsogenyData b f Z ∧
  ∃ v ≤ b, complex_polynomial_family_condition v f ∧ ∀ x ∈ Y, x ∈ Z ∨ ∃ l ≤ b, uniform_number_field_property_2 b ((v + 2) ^ (v + 5) + 1) (f.cont_diff_at_complex_linear_apply^[l] x)
def section_coordinate_condition (g : PadicComplexValuation ι) : Prop := (∀ m, IsAlgebraic ℚ (g.coeff m)) ∧ ∃ e, g.IsHomogeneous e
def exists_column_choice_for_det_product (x : ι → ℂ) : Set (ι → ℂ) := {y | y ≠ 0 ∧ ∀ g, section_coordinate_condition g → eval x g = 0 → eval y g = 0}
def local_transform_compatibility (y : ι → ℂ) : Prop := ∀ i, IsAlgebraic ℚ (y i)
end differential_membership_iff
def valuation_derivation_principle (k : ℕ) (P : ∀ {N d : ℕ}, ProjectiveEndomorphismData ℂ N d → Set (WittCoordinateLift N) → Prop) : Prop := ∀ N d (f : ProjectiveEndomorphismData ℂ N d) Y, projective_endomorphism_condition_2 k f → Sized_1 k Y → P f Y
def polynomial_degree_condition_11 : Prop := ∀ (ι : Type) [Fintype ι] (p : Ideal (PadicComplexValuation ι)) r, RelationTerm p r → ∀ x ∉ period_solution_locus p, ∃ (π : Fin (r + 1) → PadicComplexValuation ι) (A₀ : PadicComplexValuation (Fin (r + 1))), (∀ i, (π i).totalDegree ≤ 1) ∧
  eval (ev π x) A₀ ≠ 0 ∧ ∀ A, bind₁ π A ∈ p ↔ A₀ ∣ A
def polynomial_substitution_condition_20 : Prop := ∀ (ι : Type) [Fintype ι] b (Z : Set (ι → ℂ)), root_algebra_compatibility b Z → Z.Nonempty ∧ ∀ A B : PadicComplexValuation ι, (∀ x ∈ Z, eval x (A * B) = 0) →
  (∀ x ∈ Z, eval x A = 0) ∨ ∀ x ∈ Z, eval x B = 0
def eventually_root_algebra_compatible : Prop := ∀ (ι : Type) [Fintype ι] (p : Ideal (PadicComplexValuation ι)) (Z : Set (ι → ℂ)), p.IsPrime → Z ⊆ period_solution_locus p → Z ∈ gen p → ∀ᶠ b in atTop, root_algebra_compatibility b Z
def arithmetic_chart_condition : Prop := ∀ N M, (∀ Y : Set (WittCoordinateLift N), (∀ b, is_projective_tensor_power b Y → ProperIntegralVariety Y) ∧ (ProperIntegralVariety Y → ∀ᶠ b in atTop, is_projective_tensor_power b Y)) ∧
  (∀ Γ : Set (IsRationalIsomorphismWithDenominators N M), (∀ b, coordinate_scale_bound b Γ → irreducible_bicone_condition Γ) ∧ (irreducible_bicone_condition Γ → ∀ᶠ b in atTop, coordinate_scale_bound b Γ)) ∧ ∀ R : Set (IsRationalIsomorphismWithDenominators N M), Closed_1 Set.univ R → ∀ᶠ b in atTop, BoundedProjectionData b Set.univ R
def modular_matrix_1 : Prop := ∀ M d (θ : ProjectiveEndomorphismData ℂ M d) q κ R, 2 ≤ d → 0 < q → Closed_1 Set.univ R → complex_parameter_condition_1 θ q κ R →
  (∀ A x y, x ≠ 0 → Sum.elim x y ∈ R → q * transfer_derivation_bounds A (common_zero_iff_of_span_eq θ) x ≤ transfer_derivation_bounds A (common_zero_iff_of_span_eq θ) y) ∧
    ∀ i, ∃ P : Polynomial (PadicComplexValuation (Fin (M + 1))), P.Monic ∧ ∀ x y, Sum.elim x y ∈ R → P.eval₂ (eval y) (x i) = 0
def polynomial_degree_hypothesis_3 : Prop := ∀ A M d (θ : ProjectiveEndomorphismData ℂ M d) S b, 2 ≤ d → ProperIntegralVariety S → projective_set_condition b θ S → projective_order_condition A θ S
def field_complexity_condition : Prop := ∀ N d (f : ProjectiveEndomorphismData ℂ N d) Y b, 2 ≤ d → WeightedIrreducibilityBounds b f Y → point_set_relation f.card_le_degree_pow Y
section hom
variable {M D : ℕ} {θ : ProjectiveEndomorphismData ℂ M D} {B : Set (WittCoordinateLift M)} (H : Homogeneous_1 θ B) (l : ℕ) (c : Ana_100.V.V H →ₗ[ℂ] ℂ)
def exists_bounded_conjugate_cocharacter (p : Ana_100.V.V H × Ana_100.V.U H) : WittCoordinateLift M := Complex.exp (c p.1) • H.Φ ((l : ℂ) • p.1, (l : ℂ) ^ 2 • p.2)
def FreeGradedGenerators : Prop := ∀ z₀ ∈ exists_kernel_vector_or_bounded_multiplier H, ∀ (a : Ana_100.V.V H →ᵃ[ℂ] Ana_100.V.U H) (b : Ana_100.V.V H →ᵃ[ℂ] ℂ), Ana_100.V.ZeroFreePolydisc H z₀ a b → ∃ χ : ℂ, ∀ z u,
  exists_bounded_conjugate_cocharacter H l c (z + z₀, u + a z) = (χ * Complex.exp (l ^ 2 * b z)) • exists_bounded_conjugate_cocharacter H l c (z, u)
def lie_word_functionals (κ : ℂ) : Prop := κ ≠ 0 ∧ ∀ p (t : ℂ), θ.cont_diff_at_complex_linear_apply (H.Φ p) = t • H.Φ (Ana_100.V.EventuallyRingHom H p) → κ • θ.cont_diff_at_complex_linear_apply (exists_bounded_conjugate_cocharacter H l c p) = t ^ l ^ 2 • exists_bounded_conjugate_cocharacter H l c (Ana_100.V.EventuallyRingHom H p)
def lie_word_functional_list : Prop := ∃ m : ℕ, 0 < m ∧ ∀ z₀ ∈ exists_kernel_vector_or_bounded_multiplier H, ∀ (a : Ana_100.V.V H →ᵃ[ℂ] Ana_100.V.U H) (b : Ana_100.V.V H →ᵃ[ℂ] ℂ), Ana_100.V.ZeroFreePolydisc H (m • z₀) a b → ∀ z u,
  exists_bounded_conjugate_cocharacter H l c (z + m • z₀, u + a z) = Complex.exp (l ^ 2 * b z) • exists_bounded_conjugate_cocharacter H l c (z, u)
def adjoint_square_mul_eq_neg : Set (IsRationalIsomorphismWithDenominators M M) := {w | ∃ p, ∃ t : ℂ, w = Sum.elim (t • H.Φ p) (t ^ l ^ 2 • exists_bounded_conjugate_cocharacter H l c p)}
end hom
def block_coordinate_linearity_and_recovery : Prop := homogeneous_family_principle fun H => ∃ n > 0, ∀ k c, FreeGradedGenerators H (1 + n * k) c
def matrix_translation_half_bound : Prop := homogeneous_family_principle fun H => ∀ l, ∃ c κ, lie_word_functionals H l c κ
def exists_action_period_matrix_bound : Prop := homogeneous_family_principle fun H => ∀ l c κ, FreeGradedGenerators H l c → lie_word_functionals H l c κ → lie_word_functional_list H l c
def upper_half_plane_action_laws : Prop := homogeneous_family_principle fun H => ∀ S p₀ L, Ana_100.V.Gal_100 H S p₀ L → ∃ n > 0, ∀ k c, ∀ v ∈ L, exists_bounded_conjugate_cocharacter H (1 + n * k) c (p₀ + v) ∈ S
def satisfies_lie_constraints : Prop := homogeneous_family_principle fun {M _ _ _} H => Std H → ∀ l c, 0 < l → lie_word_functional_list H l c → ∀ x : WittCoordinateLift M, Sum.elim x (0 : WittCoordinateLift M) ∈ Ana_100.V.IsSymplecticLatticeComparison (adjoint_square_mul_eq_neg H l c) → x = 0
def polynomial_specialization_condition_66 : Prop := homogeneous_family_principle fun {_ _ θ _} H => Std H → ∀ S, H.Torsion_1 S → ∀ᶠ b in atTop, projective_set_condition b θ S
def eventual_derivation_bound_comparison : Prop := ∀ N d (f : ProjectiveEndomorphismData ℂ N d) Y, 2 ≤ d → ProperIntegralVariety Y → point_set_relation f.card_le_degree_pow Y → ∀ᶠ b in atTop, WeightedIrreducibilityBounds b f Y
def polynomial_coefficient_hypothesis_2 : Prop := ∀ (A : AutomorphismHeightMeasure) (ι : Type) [Fintype ι] b Λ (y : ι → ℂ), uniform_number_field_property_2 b Λ y → Λ ≤ A.h y
def norm_kernel_descent_scaling : Prop := ∀ N d (f : ProjectiveEndomorphismData ℂ N d), 2 ≤ d → (∀ A b x, complex_polynomial_family_condition b f → x ≠ 0 → A.h x ≤ transfer_derivation_bounds A (common_zero_iff_of_span_eq f) x + ((b + 2) ^ (b + 5) : ℕ)) ∧ ((∀ i, section_coordinate_condition (f.F i)) → ∃ b, complex_polynomial_family_condition b f)
def multivariate_polynomial_condition_3 : Prop := ∀ n, ∃ c : ℝ, ∀ A, analytic_germ_over.PositiveTraceInvolution A → ∀ (x : Fin n → ℂ) (Λ : ℕ), x ≠ 0 → (∃ b, uniform_number_field_property_2 b Λ x) ∨
  ∀ g, section_coordinate_condition g → eval x g ≠ 0 → ∃ y ∈ exists_column_choice_for_det_product x, local_transform_compatibility y ∧ eval y g ≠ 0 ∧ A.h y ≤ c * (Λ + 1)
def polynomial_evaluation_hypothesis : Prop := ∀ N (x : WittCoordinateLift N), x ≠ 0 → ProperIntegralVariety (exists_column_choice_for_det_product x) ∧ ∀ P : Set (WittCoordinateLift N), (∀ y ∈ P, ∀ c : ℂ, c ≠ 0 → c • y ∈ P) →
  (∀ g, section_coordinate_condition g → eval x g ≠ 0 → ∃ y ∈ P ∩ exists_column_choice_for_det_product x, local_transform_compatibility y ∧ eval y g ≠ 0) → point_set_relation P (exists_column_choice_for_det_product x)
def polynomial_elimination_hypothesis_6 : Prop := ∀ A N d (f : ProjectiveEndomorphismData ℂ N d) (x : WittCoordinateLift N) Λ, analytic_germ_over.PositiveTraceInvolution A → 2 ≤ d → (∀ i, section_coordinate_condition (f.F i)) → x ≠ 0 → (∃ l b, uniform_number_field_property_2 b Λ (f.cont_diff_at_complex_linear_apply^[l] x)) ∨ projective_order_condition A f (exists_column_choice_for_det_product x)
def subst_hom_valuation_extension : Prop := ∀ n (P : ℕ → (Fin n → ℂ) → Prop), (∀ x ≠ 0, ∃ g, section_coordinate_condition g ∧ eval x g ≠ 0 ∧ ∀ᶠ b in atTop, ∀ y ∈ exists_column_choice_for_det_product x, eval y g ≠ 0 → P b y) →
  ∀ᶠ b in atTop, ∀ x ≠ 0, P b x
def polynomial_elimination_hypothesis_7 : Prop := (∀ N d (f : ProjectiveEndomorphismData ℂ N d), 2 ≤ d → (∀ i, section_coordinate_condition (f.F i)) → ∀ x ∈ f.card_le_degree_pow, ∃ y, ∃ c : ℂ, local_transform_compatibility y ∧ x = c • y) ∧
  ∀ N (T : Set (WittCoordinateLift N)), (∀ x ∈ T, (∀ c : ℂ, c ≠ 0 → c • x ∈ T) ∧ ∃ y, ∃ c : ℂ, local_transform_compatibility y ∧ x = c • y) → ∀ᶠ b in atTop, Sized_1 b (Ana_100.V.IsSymplecticLatticeComparison T \ {0})
def polynomial_degree_condition_76 : Prop := ∀ k, valuation_derivation_principle k fun f Y => ∀ᶠ b in atTop, ∃ Z, projective_endomorphism_image_condition b f Y Z
def prime_power_valuation_comparison : Prop := ∀ N d (f : ProjectiveEndomorphismData ℂ N d) (Y Z : Set (WittCoordinateLift N)) b, 2 ≤ d → (PeriodIsogenyData b f Z → point_set_relation f.card_le_degree_pow Z) ∧ (0 ∉ Y → projective_endomorphism_image_condition b f Y Z → ∀ A, ∀ x ∈ Y, d ^ b * transfer_derivation_bounds A (common_zero_iff_of_span_eq f) x < 1 → x ∈ Z)
def eventually_subset_of_iterate_locus_closure : Prop := (∀ k (P : ℕ → ∀ {N d : ℕ}, ProjectiveEndomorphismData ℂ N d → Set (WittCoordinateLift N) → Prop), (valuation_derivation_principle k fun f Y => ∀ᶠ b in atTop, P b f Y) → ∀ᶠ b in atTop, valuation_derivation_principle k (P b)) ∧
  ∀ N d (f : ProjectiveEndomorphismData ℂ N d) (Z : Set (WittCoordinateLift N)) k, 0 ∉ Z → point_set_relation f.card_le_degree_pow Z → ∀ᶠ b in atTop, Z ⊆ exists_bounded_galois_extension k (Z ∩ iterate_coordinate_locus f b)
def extend_with_witnesses : Prop := ∀ L : ConvexCoordinateChart.ArithmeticGraphSystem, L.G fun a _ => valuation_derivation_principle a.unpair.1 fun f Y => ∃ Z, projective_endomorphism_image_condition a.unpair.2 f Y Z
def weierstrass_series_ideal : Prop := ∀ L : ConvexCoordinateChart.ArithmeticGraphSystem, L.G fun a _ => valuation_derivation_principle a.unpair.1 fun f Z => (∃ b ≤ a.unpair.1, PeriodIsogenyData b f Z) → Z ⊆ exists_bounded_galois_extension a.unpair.1 (Z ∩ iterate_coordinate_locus f a.unpair.2)
def point_set_with_small_value_inclusion : Prop := ∃ G T : ℕ → ℕ, Computable G ∧ Computable T ∧ ∀ σ, σ ≤ G σ ∧ valuation_derivation_principle σ fun f Y => let Z := exists_bounded_galois_extension (G σ) (Y ∩ iterate_coordinate_locus f (T σ))
  Sized_1 (G σ) Z ∧ Z ⊆ Y ∧ point_set_relation f.card_le_degree_pow Z ∧ ∀ A, ∀ x ∈ Y, transfer_derivation_bounds A (common_zero_iff_of_span_eq f) x < 1 / (G σ + 1) → x ∈ Z
def polynomial_relation_hypothesis_8 : Prop := period_comparison_family → embedded_height_eq_normalized_log_height → ConvexCoordinateChart.polynomial_relation_condition_18 → extend_with_witnesses → weierstrass_series_ideal → polynomial_degree_condition_76 → prime_power_valuation_comparison → eventually_subset_of_iterate_locus_closure → point_set_with_small_value_inclusion
def projective_endomorphism_condition_1 : Prop := ∃ G T : ℕ → ℕ, Computable G ∧ Computable T ∧ (∀ σ, σ ≤ G σ) ∧
  ∀ (σ N d : ℕ) (f : ProjectiveEndomorphismData base_field N d) (Y : Set (Fin (N + 1) → base_field)), projective_endomorphism_condition_2 σ f → Sized_1 σ Y →
    let Z := exists_bounded_galois_extension (G σ) (Y ∩ iterate_coordinate_locus f (T σ))
    Sized_1 (G σ) Z ∧ Z ⊆ Y ∧ point_set_relation f.card_le_degree_pow Z ∧ Y ∩ f.small (1 / (G σ + 1)) ⊆ Z
def polynomial_dimension_hypothesis : Prop := period_comparison_family → embedded_height_eq_normalized_log_height → polynomial_elimination_hypothesis_7 → point_set_with_small_value_inclusion → projective_endomorphism_condition_1
def polynomial_uniformity_hypothesis_1 : Prop := projective_endomorphism_condition_1 → InvariantPairHypotheses
theorem prime_specialization_of_uniformizer (h : projective_endomorphism_condition_1) : Quantitative_1 := by
  obtain ⟨G, T, a, b, -, c⟩ := h
  exact ⟨G, T, a, b, c⟩
end estimate_le_of_index_le
