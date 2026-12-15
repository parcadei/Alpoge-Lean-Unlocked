import P.SquareCornerBounds_M28939
import P.EtaleSolutionProductRatio_M03217

set_option autoImplicit false
noncomputable section
namespace differentiable_function_integral_estimate.C
open SiegelGeometry Matrix Complex Filter Topology
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule right_index_finset sym scalar_tower_polynomial_comparison weight_submonoid)
open PolynomialMatrix_4 (E exists_ring_maps_with_nilpotent_images ContainsSpecialLinear_1 ReductionCompatible PadicComplexValuation lie_word_bound_condition satisfies_lie_constraints polynomial_index_type_3 Ext admissible_polynomial_index analytic_jet_coordinates)
open PolynomialMatrix_4.P (ConjugatePeriodLattice bounded_correction_condition cont_diff_at_smul_fderiv_apply relation_witness_compatible EvenAutomorphicFunctionConditions adjoint_relation_of_local_coordinates transpose_pair_matrix_mul_self transfer_derivation_bounds normalized_coordinate_ratio is_compatible_lie_extension specialize_integer_variables RationalMatrixFamilyBounds)
open is_admissible_matrix (theta_coordinate_value_pow_four_transform local_component_lifting adjoint_conjugate_bracket_coordinates is_admissible_complex_matrix)
open LinearApproximation (Mie_100 WeightedIrreducibilityBounds lie_word_list_condition)
variable {g r : ℕ}

def is_reduced_period_matrix (τ : WittCoordinateLift g) : Prop := τ.IsSymm ∧ (∀ i j, |(τ i j).re| ≤ 3 / 4) ∧
  ∃ (ν : Matrix (Fin g) (Fin g) ℝ) (d : Fin g → ℝ), (∀ i, ν i i = 1) ∧ (∀ i j, j < i → ν i j = 0) ∧
    (∀ i j, i < j → |ν i j| ≤ 3 / 4) ∧ (∀ i, 0 < d i) ∧ (∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 3 * d j) ∧
    (∀ i : Fin g, (i : ℕ) = 0 → 1 / 3 ≤ d i) ∧ τ.map im = νᵀ * diagonal d * ν
def exi_136 (i : Option (Fin g)) (u : ConjugatePeriodLattice g) : ℂ := i.elim 1 u
abbrev MonomialPhaseOperator (g M : ℕ) := FiniteRelationWitnesses g M × Option (Fin g) × Option (Fin g)
def local_congruence_of_intertwining (M : ℕ) (a : MonomialPhaseOperator g M) (p : invariant_forms_submodule g × ConjugatePeriodLattice g) : ℂ :=
  relation_witness_compatible M a.1 (fun u => exi_136 a.2.1 u * exi_136 a.2.2 u * specialize_integer_variables p.2 u) p.1 / adjoint_relation_of_local_coordinates M p.1
def invariant_form_functional (M : ℕ) : is_compatible_lie_extension g M ⊕ (Fin g × Fin g) ⊕ Fin g × Fin g → invariant_forms_submodule g → ℂ :=
  Sum.elim (normalized_coordinate_ratio M) (Sum.elim (fun p v => transpose_pair_matrix_mul_self M v p.1 p.2) fun p v => transfer_derivation_bounds M v p.1 p.2)
def valuation_level_ideal (g M : ℕ) : Set (invariant_forms_submodule g × ConjugatePeriodLattice g) := {p | p.1 ∈ ReductionCompatible g ∧ EvenAutomorphicFunctionConditions M 0 0 (specialize_integer_variables p.2) p.1 ≠ 0}
def IsScaledOrthogonalProjection (M : ℕ) {ν : Type} (φ : ν → invariant_forms_submodule g × ConjugatePeriodLattice g → ℂ) (b : ℕ) (f : invariant_forms_submodule g × ConjugatePeriodLattice g → ℂ) : Prop :=
  ∃ P : MvPolynomial ν ℂ, P.totalDegree ≤ b ∧ ∀ p ∈ valuation_level_ideal g M, f p = MvPolynomial.eval (fun a => φ a p) P
def dot_product_singleton_words (M : ℕ) : MonomialPhaseOperator g M ⊕ MonomialPhaseOperator g M → invariant_forms_submodule g × ConjugatePeriodLattice g → ℂ := Sum.elim (fun a p => local_congruence_of_intertwining M a (p.1, 0)) (local_congruence_of_intertwining M)
def affine_lie_morphism_of_torsion_fixed (τ : invariant_forms_submodule g) (z : ConjugatePeriodLattice g) (w : ℂ) : invariant_forms_submodule (g + 1) := scalar_tower_polynomial_comparison (of fun i j =>
  Fin.lastCases (Fin.lastCases w z j) (fun i => Fin.lastCases (z i) (sym τ i) j) i)
def lie_word_functionals_1 (I : Type) [Fintype I] : List (Mie_100 I) := Finset.univ.toList.map fun l x => (√(1 + x l * x l))⁻¹
def aeval_preserves_congruence (o : Option (right_index_finset r)) (j : Fin r) : ℂ := o.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then 1 else 0
def exists_diagonalizing_matrix (T : WittCoordinateLift (g + r)) : WittCoordinateLift r := T.submatrix (Fin.natAdd g) (Fin.natAdd g)
def PolarizedPeriodData (T : WittCoordinateLift (g + r)) : Prop := T.IsSymm ∧ is_reduced_period_matrix (local_component_lifting T) ∧ (∀ i j, |(T i j).re| ≤ (g + 2) ^ 2) ∧
  ∃ α : Matrix (Fin g) (Fin r) ℝ, (∀ i j, |α i j| ≤ 3 / 2) ∧ (adjoint_conjugate_bracket_coordinates T).map im = (local_component_lifting T).map im * α

def analytic_derivative_condition_17 : Prop := ∀ g M, RationalMatrixFamilyBounds g M → ∀ (c : FiniteRelationWitnesses g M) i j k l,
  PadicComplexValuation (invariant_form_functional M) 100 fun v => relation_witness_compatible M c (fun u => exi_136 i u * exi_136 j u * exi_136 k u * exi_136 l u) v / adjoint_relation_of_local_coordinates M v
def differentiable_chart_condition : Prop := (∀ g (v : invariant_forms_submodule g), is_reduced_period_matrix (sym v) → v ∈ ReductionCompatible g) ∧ ∀ g M b, PolynomialMatrix_4.Num_100 g M b →
  ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (L : List (Mie_100 Λ)) (T : (Λ → ℝ) → invariant_forms_submodule g),
    Fintype.card Λ = 2 * Fintype.card (right_index_finset g) ∧ lie_word_bound_condition L 10 (E 3 b) ∧ (∀ f ∈ L, WeightedIrreducibilityBounds f) ∧
    (∀ t, T t ∈ ReductionCompatible g ∧ Function.Injective (fderiv ℝ T t)) ∧ (∀ v, is_reduced_period_matrix (sym v) → v ∈ Set.range T) ∧
    (∀ p, satisfies_lie_constraints L (E 3 b) fun t => T t p) ∧ ∀ a, satisfies_lie_constraints L (E 4 b) fun t => local_congruence_of_intertwining M a (T t, 0)
def analytic_matrix_condition_17 : Prop := ∀ g r, ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (Y : (I → ℝ) → WittCoordinateLift (g + r)),
  Fintype.card I ≤ 2 * (g + r) ^ 2 ∧ lie_word_list_condition 4 (lie_word_functionals_1 I) ∧ Function.Injective Y ∧
  (∀ i j, satisfies_lie_constraints (lie_word_functionals_1 I) (3 * g + 9) fun x => Y x i j) ∧ (∀ x, PolarizedPeriodData (Y x)) ∧
  ∀ b, exists_ring_maps_with_nilpotent_images 3 (g + 8) ≤ b → ∀ T, SquareCornerBounds b T → T ∈ Set.range Y
def algebraic_dependence_condition_2 : Prop := ∀ g (τ : invariant_forms_submodule g) (z : ConjugatePeriodLattice g) (w : ℂ) (α : Fin g → ℝ),
  (sym (affine_lie_morphism_of_torsion_fixed τ z w) (Fin.last g) (Fin.last g) = w ∧ ∀ i, sym (affine_lie_morphism_of_torsion_fixed τ z w) i.castSucc (Fin.last g) = z i ∧
    sym (affine_lie_morphism_of_torsion_fixed τ z w) (Fin.last g) i.castSucc = z i ∧ ∀ j, sym (affine_lie_morphism_of_torsion_fixed τ z w) i.castSucc j.castSucc = sym τ i j) ∧
  (is_reduced_period_matrix (sym τ) → (∀ i, |(z i).re| ≤ 3 / 4) → |w.re| ≤ 3 / 4 → (∀ i, (g + 1) * |α i| ≤ 3 / 4) →
    (fun i => (z i).im) = (sym τ).map im *ᵥ α → 2 * ∑ i, ∑ j, |analytic_jet_coordinates τ i j| + 1 ≤ w.im → is_reduced_period_matrix (sym (affine_lie_morphism_of_torsion_fixed τ z w)))
def paired_transform_analytic_at_and_fderiv : Prop := ∀ g Λ (a b : Fin g → ℝ) F (p : invariant_forms_submodule g × ConjugatePeriodLattice g), 0 < Λ → bounded_correction_condition F → p.1 ∈ weight_submonoid g →
  AnalyticAt ℂ (fun p : invariant_forms_submodule g × ConjugatePeriodLattice g => cont_diff_at_smul_fderiv_apply Λ a b (fun u => F u * specialize_integer_variables p.2 u) p.1) p ∧
  ∀ ξ, fderiv ℂ (fun p : invariant_forms_submodule g × ConjugatePeriodLattice g => cont_diff_at_smul_fderiv_apply Λ a b (fun u => F u * specialize_integer_variables p.2 u) p.1) p ξ =
    cont_diff_at_smul_fderiv_apply Λ a b (fun u => (Real.pi * I * (u ⬝ᵥ sym ξ.1 *ᵥ u) + u ⬝ᵥ ξ.2) * F u * specialize_integer_variables p.2 u) p.1
def vanishes_on_lifts : Prop := ∀ g M, RationalMatrixFamilyBounds g M → ∀ v ∈ ReductionCompatible g, ∀ (z : ConjugatePeriodLattice g) (α : Fin g → ℝ), (∀ j, |α j| ≤ 3) →
  (fun i => (z i).im) = (sym v).map im *ᵥ α → EvenAutomorphicFunctionConditions M 0 0 (specialize_integer_variables ((2 * Real.pi * I) • z)) v ≠ 0
def matrix_extension_property : Prop := ∀ g r M (T : WittCoordinateLift (g + r)) (k : is_admissible_complex_matrix g r M), T.IsSymm → is_admissible_matrix.co M T k =
  ex (aeval_preserves_congruence k.1 ⬝ᵥ exists_diagonalizing_matrix T *ᵥ aeval_preserves_congruence k.1 / 2) * relation_witness_compatible M k.2 (specialize_integer_variables ((2 * Real.pi * I) • adjoint_conjugate_bracket_coordinates T *ᵥ aeval_preserves_congruence k.1)) (scalar_tower_polynomial_comparison (local_component_lifting T))
def analytic_derivative_condition_21 : Prop := ∀ g M, RationalMatrixFamilyBounds g M → ∃ (ν : Type) (_ : Fintype ν) (den : ν → invariant_forms_submodule g × ConjugatePeriodLattice g → ℂ),
  Fintype.card ν ≤ (g + 1) ^ 2 * M ^ (2 * g) + 2 ∧ (∀ a, IsScaledOrthogonalProjection M (dot_product_singleton_words M) (g + 1) (den a) ∧ ∀ p ∈ valuation_level_ideal g M, den a p ≠ 0) ∧
  ∀ a, AnalyticOnNhd ℂ (Sum.elim (dot_product_singleton_words M) (fun a p => (den a p)⁻¹) a) (valuation_level_ideal g M) ∧ ∀ ξ,
    IsScaledOrthogonalProjection M (Sum.elim (dot_product_singleton_words M) fun a p => (den a p)⁻¹) M fun p => fderiv ℂ (Sum.elim (dot_product_singleton_words M) (fun a p => (den a p)⁻¹) a) p ξ
def uniform_recursive_witness_bound : Prop := ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] (ι : Type) (c : ι → ℂ) (ℓ : ι → V →L[ℂ] ℂ)
  (j : ι → ℕ) (v : V) (s ρ : ℝ), 0 < s → 0 < ρ → Summable (fun n => ‖c n‖ * Real.exp ((ℓ n v).re + s * ‖ℓ n‖) * ρ ^ j n) →
  ContDiffAt ℂ 1 (fun p : V × ℂ => ∑' n, c n * exp (ℓ n p.1) * p.2 ^ j n) (v, 0)
def polynomial_coefficient_condition_5 : Prop := ∀ g M (K : ℕ), RationalMatrixFamilyBounds (g + 1) M → 2 * K < M → ∀ a : MonomialPhaseOperator g M,
  ∃ (Φ : invariant_forms_submodule (g + 1) × ℝ → ℂ) (c : MonomialPhaseOperator (g + 1) M → ℂ), ∀ τ z w,
    (τ ∈ ReductionCompatible g → (∃ l : ℝ, affine_lie_morphism_of_torsion_fixed τ z (w + l * I) ∈ weight_submonoid (g + 1)) → ContDiffAt ℝ 1 Φ (affine_lie_morphism_of_torsion_fixed τ z w, 0) ∧
      Φ (affine_lie_morphism_of_torsion_fixed τ z w, 0) = ex (K ^ 2 * w / 2) * local_congruence_of_intertwining M a (τ, (2 * Real.pi * I * K) • z)) ∧
    ∀ l : ℝ, affine_lie_morphism_of_torsion_fixed τ z (w + l * I) ∈ weight_submonoid (g + 1) → Φ (affine_lie_morphism_of_torsion_fixed τ z w, Real.exp (-(Real.pi * l))) =
      Real.exp (Real.pi * l * K ^ 2) * ∑ d, c d * local_congruence_of_intertwining M d (affine_lie_morphism_of_torsion_fixed τ z (w + l * I), 0)
def paired_orbit_test_and_nontriviality : Prop := ∀ (I Λ N B ν : Type) [Fintype I] [DecidableEq I] [Fintype Λ] [DecidableEq Λ] [Fintype N] [Fintype B]
  [Fintype ν] (L : List (Mie_100 Λ)) (L' : List (Mie_100 I)) (c b : ℕ) (T : (Λ → ℝ) → B → ℂ) (Y : ℝ → N → (I → ℝ) → B → ℂ)
  (f : ℝ → ν → (B → ℂ) → ℂ) (φ : N × ν → polynomial_index_type_3 I) (Φ : N × ν → (I → ℝ) × ℝ → ℂ), 16 ≤ b → lie_word_bound_condition L c b → (∀ u ∈ L, WeightedIrreducibilityBounds u) →
  Fintype.card I ≤ b → Fintype.card N ≤ b → Fintype.card Λ ≤ b → Fintype.card Λ = 2 * Fintype.card B →
  (∀ j, satisfies_lie_constraints L b fun t => T t j) → (∀ t, Function.Injective (fderiv ℝ T t)) → (∀ q k j, satisfies_lie_constraints (lie_word_functionals_1 I) b fun x => Y q k x j) →
  (∀ q a, (satisfies_lie_constraints L b fun t => f q a (T t)) ∧ ∀ t, DifferentiableAt ℝ (f q a) (T t)) → (∀ a, admissible_polynomial_index (φ a)) →
  (∀ a x, ContDiffAt ℝ 1 (Φ a) (x, 0) ∧ Φ a (x, 0) = φ a x) →
  (∀ x₀, ∀ᶠ p in 𝓝 ((x₀, 0) : (I → ℝ) × ℝ), 0 < p.2 → ∀ k, Y p.2 k p.1 ∈ Set.range T ∧
    ∀ a, Φ (k, a) p = f p.2 a (Y p.2 k p.1)) → Ext (lie_word_functionals_1 I) φ L' → lie_word_bound_condition L' (c + 3) b
def analytic_level_bound (g r M b b' : ℕ) : Prop := ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (L : List (Mie_100 I)) (K : LinearApproximation.PolynomialListBounds 14)
  (Y : (I → ℝ) → WittCoordinateLift (g + r)) (s : polynomial_index_type_3 I), Fintype.card I ≤ b' ∧
  (∀ (κ : Type) [Fintype κ] [DecidableEq κ] (e : I ↪ κ) (S : ℕ), b' ≤ S → Fintype.card κ ≤ S →
    K.ok S (L.map (LinearApproximation.pull e))) ∧ Continuous Y ∧ Function.Injective Y ∧ (∀ t, Y t ∈ theta_coordinate_value_pow_four_transform g r ∧ s t ≠ 0) ∧
  (∀ p, SquareCornerBounds b p → p ∈ Set.range Y) ∧ (∀ i j, satisfies_lie_constraints L b' fun t => Y t i j) ∧ ∀ k, satisfies_lie_constraints L b' fun t => s t * is_admissible_matrix.co M (Y t) k
def arithmetic_variety_condition_1 : Prop := ∀ g r M b R, PolynomialMatrix_4.Num_100 (g + 1) M b → b ≤ R → g + r ≤ R → analytic_level_bound g r M R (E 8 R)
def analytic_differentiability_condition_4 : Prop := differentiable_chart_condition → analytic_matrix_condition_17 → algebraic_dependence_condition_2 → vanishes_on_lifts → matrix_extension_property → analytic_derivative_condition_21 → polynomial_coefficient_condition_5 → paired_orbit_test_and_nontriviality → arithmetic_variety_condition_1
def valuation_extension_of_local : Prop := (∀ g M, Ari_100 5 g M → PolynomialMatrix_4.Num_100 g M (E 20 M)) → matrix_extension_property → paired_transform_analytic_at_and_fderiv → arithmetic_variety_condition_1 → period_matrix_condition

end differentiable_function_integral_estimate.C
