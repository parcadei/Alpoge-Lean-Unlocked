import P.ExistsBoundedMetricExtension_M54543

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.E.BlockNormalForm
open Ari_102 Ari_102.DenseRationalPlaceSystem MetricCone
open Ari_102.Pri_101 (BoundedLatticePairs)

def exists_dvd_of_box_dimension : Prop := ∀ (A : DenseRationalPlaceSystem) (d : SubspaceDegree A) (k : ℕ) (E : IntegralUnimodularTuple A k), E.uniform_polynomial_criterion (0, 1) → ∀ s : Finset Nat.Primes,
  ∑ ℓ ∈ s, PolynomialMatrixMethods.hypersurface_stabilizer_condition E ℓ * Real.log ℓ ≤ conjugate_point_condition d E

def card_common_zeros_le_of_not_dvd : Prop := ∀ (A : DenseRationalPlaceSystem) (k : ℕ) (E : IntegralUnimodularTuple A k) (s : ℤ) (j : ℕ), 2 ≤ k → E.uniform_polynomial_criterion ((s : ℚ), 1) →
  E.map_111 (j + 1) ≤ prime_degree_bounds_map_cast_int_matrix (weighted_atlas_transform.symmetric_power_matrix !![1, -s; 0, 1] (j + 1))
    (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun i : Fin (j + 1) => (E.exi_113 ((s : ℚ), 1)).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j - (i : ℕ) * k))

def vanishing_of_many_curve_points_2 : Prop := ∀ (A : DenseRationalPlaceSystem) (k : ℕ) (E : IntegralUnimodularTuple A k) (ℓ : Nat.Primes) (s : ℤ) (j : ℕ), 2 ≤ k → s ≠ 0 → E.uniform_polynomial_criterion ((s : ℚ), 1) →
  (A.disjoint_average_norm_dist_bounds ℓ (E.map_111 (j + 1))).map (PolynomialMatrixMethods.ev 0 (j + 1)) ≤
    (A.pl ℓ).T.exists_uniform_valuation_bound_of_is_algebraic (((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j) / k * padicValInt ℓ s)
      ((A.pl ℓ).filtration_point ((padicValInt ℓ s : ℝ≥0) • (k : ℝ≥0)⁻¹ • E.exi_113 ((s : ℚ), 1))).pt.1

def continuous_measure_condition_3 : Prop := ∀ (A : DenseRationalPlaceSystem) (ℓ : Nat.Primes) (y : A.M.F) (R : ℕ) (ξ : ℝ≥0), weighted_atlas_transform.is_bounded_integral_filtration y R →
  (A.pl ℓ).T.Bounded_1 ((A.pl ℓ).filtration_point (ξ • y)).pt.1 (ξ * R) ∧
  (∀ a : ℤ, (A.pl ℓ).T.exists_uniform_valuation_bound_of_is_algebraic (-((ξ : ℝ) * a)) (A.disjoint_average_norm_dist_bounds ℓ (y.step a)) ≤ ((A.pl ℓ).filtration_point (ξ • y)).pt.1) ∧
  ∀ G : (A.pl ℓ).T.Sub Unit, (A.pl ℓ).T.exists_uniform_valuation_bound_of_is_algebraic (ξ * R) (A.pl ℓ).T.o ≤ G →
    (A.pl ℓ).T.rel ((A.pl ℓ).filtration_point (ξ • y)).pt.1 G ≤
      ∑ a ∈ Finset.Ioc (-(R : ℤ)) R, (A.pl ℓ).T.rel ((A.pl ℓ).T.exists_uniform_valuation_bound_of_is_algebraic (-((ξ : ℝ) * a)) (A.disjoint_average_norm_dist_bounds ℓ (y.step a))) G

def exists_small_kernel_vector_3 : Prop := ∀ (A : DenseRationalPlaceSystem) (_ : SubspaceDegree A) (k : ℕ) (E : IntegralUnimodularTuple A k) (ℓ : Nat.Primes) (s : ℤ), 2 ≤ k → s ≠ 0 →
  E.uniform_polynomial_criterion (0, 1) → E.uniform_polynomial_criterion ((s : ℚ), 1) →
  dist ((A.pl ℓ).exists_fixed_tripotent_of_idempotent ((padicValInt ℓ s : ℝ≥0) • (k : ℝ≥0)⁻¹ • E.exi_113 (0, 1)))
    ((A.pl ℓ).exists_fixed_tripotent_of_idempotent ((padicValInt ℓ s : ℝ≥0) • (k : ℝ≥0)⁻¹ • E.exi_113 ((s : ℚ), 1))) ^ 2 ≤
    8 * ((padicValInt ℓ s : ℝ) * E.arithmetic_compatibility_of_three_comparisons / k) * PolynomialMatrixMethods.hypersurface_stabilizer_condition E ℓ

def curve_point_bound_3 : Prop := ∀ (A : DenseRationalPlaceSystem) (k : ℕ) (E : IntegralUnimodularTuple A k) (ℓ : Nat.Primes) (s u : ℤ) (j G : ℕ), 2 ≤ k → s ≠ 0 → u ∣ s →
  E.uniform_polynomial_criterion (0, 1) → E.uniform_polynomial_criterion ((s : ℚ), 1) →
  (A.pl ℓ).T.rel (A.disjoint_average_norm_dist_bounds ℓ ((E.exi_113 (0, 1)).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j)))
    ((A.pl ℓ).T.exists_group_factorization ((G : ℝ) * padicValInt ℓ u) (A.disjoint_average_norm_dist_bounds ℓ ((E.exi_113 ((s : ℚ), 1)).step ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j - G * k)))) ≤
    A.local_matrix_error ℓ (PolynomialMatrixMethods.ev 0 (j + 1)) (E.map_111 (j + 1))

def degree_bound_of_mem_box_1 : Prop := ∀ (A : DenseRationalPlaceSystem) (d : SubspaceDegree A) (k : ℕ) (E : IntegralUnimodularTuple A k) (s : ℤ) (u G L : ℕ) (a₀ : ℤ), 2 ≤ k → s ≠ 0 →
  (u : ℤ) ∣ s → E.uniform_polynomial_criterion (0, 1) → E.uniform_polynomial_criterion ((s : ℚ), 1) → 0 < L → ∃ a : ℤ, a₀ < a ∧ a ≤ a₀ + L ∧
    L * ArithmeticHypotheses.subobject_comparison_value A u G ((E.exi_113 (0, 1)).step a) ((E.exi_113 ((s : ℚ), 1)).step ((a : ℝ) - G * k)) ≤ conjugate_point_condition d E

def adjoint_mem_and_neg_eigenvalue : Prop := ∀ (A : DenseRationalPlaceSystem) (d : SubspaceDegree A) (q : Nat.Primes) (g : configuration_permutation_subgroup prime_measure_index) (n : A.X q),
  (∀ T, A.local_subspace_mass q (exists_bounded_metric_extension A g T) (g • n) = A.local_subspace_mass q T n) ∧ (∀ T, A.GeneratedSublattice T → projective_residue_value d q (g • n) (exists_bounded_metric_extension A g T) = projective_residue_value d q n T) ∧
  (∀ y, A.type_a_weight_parity_condition y → prime_local_weight_1 d q (g • n) (A.toNormalizedMeasureAction.aeval_preserves_congruence g y) = prime_local_weight_1 d q n y) ∧
  ∀ y z, A.homogeneous_gradient_estimate q (A.toNormalizedMeasureAction.aeval_preserves_congruence g y) (A.toNormalizedMeasureAction.aeval_preserves_congruence g z) = A.homogeneous_gradient_estimate q y z

def adjoint_translation_formula : Prop := ∀ (A : DenseRationalPlaceSystem) (d : SubspaceDegree A) (q : Nat.Primes) (n n' : A.X q), (A.pl q).compact_chart_density_gluing n = 0 → (A.pl q).compact_chart_density_gluing n' = 0 →
  (∀ T, |projective_residue_value d q n T - projective_residue_value d q n' T| ≤ Real.log q * dist n n') ∧
  (∀ y, |prime_local_weight_1 d q n y - prime_local_weight_1 d q n' y| ≤ Real.log q * (isi_100 y.exists_maximal_ideal_of_valuation * dist n n')) ∧
  (∀ S T : A.M.Sub Unit, |A.local_subspace_mass q S n - A.local_subspace_mass q T n| ≤ √(Con_101.is_term_conditional_prod S T) * dist n ProjectiveKobayashiChain.o) ∧
  (∀ y, A.type_a_weight_parity_condition y → -prime_local_weight_1 d q n y ≤ Real.log q * dist n ProjectiveKobayashiChain.o * isi_100 y.exists_maximal_ideal_of_valuation) ∧
  ∀ y w : A.M.F, prime_local_weight_1 d q ((A.pl q).exists_fixed_tripotent_of_idempotent w) y ≤ d.D y - Real.log q * matrix_family_bilinear_form y.exists_maximal_ideal_of_valuation w.exists_maximal_ideal_of_valuation

def AdjointGeneratingTriple : Prop := ∀ (A : DenseRationalPlaceSystem) (d : SubspaceDegree A) (q : Nat.Primes) (n : A.X q), (A.pl q).compact_chart_density_gluing n = 0 →
  (∀ (T : A.M.Sub Unit) (c : ℝ≥0), prime_local_weight_1 d q n (c • Mri_100.algebraic_independent_of_adjoin_eq_top T) = -(c * projective_residue_value d q n T)) ∧
  ∀ (C : ℝ) (y z : A.M.F) (R : ℕ), d.measure_bound_condition C → 1 ≤ R → A.type_a_weight_parity_condition y → A.type_a_weight_parity_condition z → weighted_atlas_transform.is_bounded_integral_filtration y R → weighted_atlas_transform.is_bounded_integral_filtration z R →
    prime_local_weight_1 d q n (y ⊞₂ z) ≤ prime_local_weight_1 d q n y + prime_local_weight_1 d q n z + C * R * Real.log (2 * R)

def multivariate_polynomial_condition_29 : Prop := ∀ (A : DenseRationalPlaceSystem) (d : SubspaceDegree A) (q : Nat.Primes) (n : A.X q) (S T : A.M.Sub Unit), A.GeneratedSublattice S → A.GeneratedSublattice T →
  0 ≤ prime_local_pairing A q S T ∧ projective_residue_value d q n S + projective_residue_value d q n T + prime_local_pairing A q S T ≤ projective_residue_value d q n (S ⊔ T) + projective_residue_value d q n (S ⊓ T) + 4

def finite_prime_condition : Prop := ∀ (A : DenseRationalPlaceSystem) (d : SubspaceDegree A) (q : Nat.Primes) (n : A.X q) (y : A.M.F) (R L : ℕ) (a : ℤ),
  (A.pl q).compact_chart_density_gluing n = 0 → A.type_a_weight_parity_condition y → weighted_atlas_transform.is_bounded_integral_filtration y R → 0 < L →
  A.type_a_weight_parity_condition (number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) y) ∧ weighted_atlas_transform.is_bounded_integral_filtration (number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) y) (R + L) ∧
  d.D (number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) y) ≤ d.D y ∧ isi_100 (number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) y).exists_maximal_ideal_of_valuation ≤ isi_100 y.exists_maximal_ideal_of_valuation ∧
  (∀ P, A.map_105 P (number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) y) = number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) (A.map_105 P y)) ∧
  ∃ c : ℤ, a < c ∧ c ≤ a + L ∧
    prime_local_weight_1 d q n (number_field_zeta_condition.NumberFieldApproximationData.com_108 (a : ℝ) (L : ℝ≥0) y) - prime_local_weight_1 d q n y ≤ L * projective_residue_value d q n (y.step c)

def prime_local_pairing_lower_bounds : Prop := ∀ (A : DenseRationalPlaceSystem) (_ : SubspaceDegree A) (q : Nat.Primes) (U U' : A.M.Sub Unit), A.GeneratedSublattice U → A.GeneratedSublattice U' →
  (∀ (m : ℕ) (φ φ' : ℝ), 0 ≤ φ → φ ≤ φ' → ArithmeticHypotheses.subobject_comparison_value A m φ U U' ≤ ArithmeticHypotheses.subobject_comparison_value A m φ' U U') ∧
  (∀ (m : ℕ) (φ : ℝ) (V : A.M.Sub Unit), 0 ≤ φ → ¬ (q : ℕ) ∣ m →
    ArithmeticHypotheses.subobject_comparison_value A m φ (U ⊔ U') V ≤ ArithmeticHypotheses.subobject_comparison_value A m φ U V + ArithmeticHypotheses.subobject_comparison_value A m φ U' V + prime_local_pairing A q U U' ∧
    ArithmeticHypotheses.subobject_comparison_value A m φ V (U ⊓ U') ≤ ArithmeticHypotheses.subobject_comparison_value A m φ V U + ArithmeticHypotheses.subobject_comparison_value A m φ V U' + prime_local_pairing A q U U') ∧
  ∀ (ι : Type) [Fintype ι] (m : ι → ℕ) (φ : ι → ℝ), (∀ f, 0 ≤ φ f) → (∀ f, ¬ (q : ℕ) ∣ m f) →
    Pairwise (fun f f' => Nat.Coprime (m f) (m f')) →
    ∑ f, (Real.log (m f) * φ f * Con_101.rel U U' - ArithmeticHypotheses.subobject_comparison_value A (m f) (φ f) U U') ≤ prime_local_pairing A q U U'

def prime_finset_condition_6 : Prop := ∀ (L : Type) [Lattice L] (α : Type) (v : α → L) (ok : α → Prop) (f : L → ℝ) (j : L → L → ℝ) (e : ℝ) (N : ℕ),
  0 ≤ e → (∀ a, ok a → -e ≤ f (v a)) → (∀ x : BoundedLatticePairs α, x.box_parametrization_principle ok → ArithmeticHypotheses.atom_count x ≤ N → f (x.eval v) ≤ e) →
  (∀ x x' : BoundedLatticePairs α, x.box_parametrization_principle ok → x'.box_parametrization_principle ok → 0 ≤ j (x.eval v) (x'.eval v) ∧
    f (x.eval v) + f (x'.eval v) + j (x.eval v) (x'.eval v) ≤ f (x.eval v ⊔ x'.eval v) + f (x.eval v ⊓ x'.eval v) + e) →
  (∀ x : BoundedLatticePairs α, x.box_parametrization_principle ok → ArithmeticHypotheses.atom_count x ≤ N → -f (x.eval v) ≤ (3 * ArithmeticHypotheses.atom_count x - 2) * e) ∧
  ∀ x x' : BoundedLatticePairs α, x.box_parametrization_principle ok → x'.box_parametrization_principle ok → ArithmeticHypotheses.atom_count x + ArithmeticHypotheses.atom_count x' ≤ N →
    j (x.eval v) (x'.eval v) ≤ 3 * (ArithmeticHypotheses.atom_count x + ArithmeticHypotheses.atom_count x') * e

end w_arith.E.BlockNormalForm
