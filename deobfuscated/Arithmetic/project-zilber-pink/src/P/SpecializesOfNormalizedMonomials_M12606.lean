import P.FieldHeightConstantLeSum_M42450
import P.StageBoundMono_M44305
import P.ExistsConjugatePreservingSubspace_M25843
import P.EmbeddingWeightHypotheses_M35156
import P.ExistsFieldContainingCoordinateRatios_M37927

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace ArithmeticMatrix.SubexponentialWeightedAction
open Matrix Module finite_scale_index finite_scale_index.L finite_scale_index.IsHypersurfacePresentation finite_scale_index.fib_100
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 definable_coordinate_bounds ht field_height_constant DifferentialHeightData matrix_subspace_map_condition preserves_tagged_data RationalAndLocalMatrixData FiniteVariableFamily integral_differential_tensor_lattice)
open descends_to_subfield (add_le_pow_add_succ_1 pow_le_pow_mul_of_le_pow_1)
section
variable {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily)
def bounded_valuation_condition (c : ℕ) : Prop := ∀ A : ℝ, 2 ≤ A → ∀ y y' (k : Equ_100) [NumberField k] ξ, equivariant_coordinate_condition_1 C y k ξ → C.GeneratedFunctionAlgebra k y' → H.projective_point_field_condition D y (A ^ c) ∨
  DifferentialHeightData k (fun O => H.CoprimeTripleSequence C y O ∨ (matrix_subspace_map_condition (definable_coordinate_bounds (C.θ 3 y)) (definable_coordinate_bounds (C.θ 3 y')) O ∧ y' ∉ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) {y})) (ht ξ / A + A ^ c)
def valuation_bound_condition_16 (c : ℝ) : Prop := ∀ y (k : Equ_100) [NumberField k] ξ (t : ℝ), equivariant_coordinate_condition_1 C y k ξ → DifferentialHeightData k (H.CoprimeTripleSequence C y) t →
  ht ξ ≤ c * (field_height_constant k + t + (finrank ℚ k : ℝ) ^ 2)
def valuation_complexity_bound (c : ℕ) : Prop := ∀ A : ℝ, 2 ≤ A → ∀ y y' (k₀ k : Equ_100) [NumberField k₀] [NumberField k], C.GeneratedFunctionAlgebra k₀ y → k₀ ≤ k → C.GeneratedFunctionAlgebra k y' →
  ScaleDominates D (A ^ c) y y' ∨ DifferentialHeightData k (matrix_subspace_map_condition (definable_coordinate_bounds (C.θ 3 y)) (definable_coordinate_bounds (C.θ 3 y'))) (field_height_constant k₀ / A + (A + finrank ℚ k) ^ c)
theorem valuation_complexity_bound.up {c c' : ℕ} (h : valuation_complexity_bound C c) (l : c ≤ c') : valuation_complexity_bound C c' := fun A A2 y y' k₀ k _ _ a b d => (h A A2 y y' k₀ k a b d).imp
  (fun ⟨V, M, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ => ⟨V, M, a1, a2, a3, le_one_sub_inv_mul.trans (pow_le_pow_right₀ (by linarith) l), iterate_two_pow_le_ack⟩)
  fun h => differential_height_data_mono h (fun _ => id) (add_le_add le_rfl (pow_le_pow_right₀ (le_add_of_le_of_nonneg (by linarith) (Nat.cast_nonneg _)) l))
end
open PolynomialMethods PolynomialMethods.AckermannBounds_1 in
theorem exists_bounded_exceptional_denominator {R : ℕ} (definable_vector_combination : ContainsSpecialLinear_1 R) {ζ : ℂ} (h : is_dependent_over_set R ζ) : ∃ N, 0 < N ∧ N ≤ A 4 R ∧ ∀ O σ, preserves_tagged_data O σ → O.valuation (N : ℂ) < 1 ∨ σ ζ = ζ := by
  refine ⟨R.factorial * (A 2 R).factorial, by positivity, NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination (NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination (NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl)) (NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination le_rfl),
    fun O σ a => or_iff_not_imp_right.2 fun n => ?_⟩
  have b : 65536 ≤ R := definable_vector_combination
  have i : ∀ x : ℂ, IsIntegral ℤ x → O.valuation x ≤ 1 := fun x u => (Valuation.integer.integers O.valuation).mem_of_integral u.tower_top
  have h1 : is_dependent_over_set (A 1 R) (((-1 : ℤ) : ℂ) * ζ) := is_dependent_over_set_mono_1 (dependent_mul (exists_int_eq_coordinate (by simp; omega) (by omega)) h (by omega)) ((K.coordinate_row_pairing definable_vector_combination).optional_place_transition 0 4)
  have h2 : is_dependent_over_set (A 2 R) (σ ζ + ((-1 : ℤ) : ℂ) * ζ) := is_dependent_over_set_mono_1 (dependent_add_1 (is_dependent_over_set_mono_1 ((K.box_parametrization_principle.arithmetic_valuation_condition_holds R ζ h).2.2.2.1 σ) (NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl)) h1
    (NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide))) ((K.coordinate_row_pairing definable_vector_combination).optional_place_transition 1 4)
  rw [Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg] at h2
  have u := (K.box_parametrization_principle.arithmetic_valuation_condition_holds R ζ h).2.2.2.2.1
  have v := a _ (u.tower_top (A := ℚ)).isAlgebraic ((O.valuation_le_one_iff _).1 (i _ u))
  have w := i _ (K.box_parametrization_principle.arithmetic_valuation_condition_holds _ _ (dependent_inv h2)).2.2.2.2.1
  generalize (A 2 R).factorial = m at w ⊢
  rw [map_mul σ, map_natCast, ← mul_sub] at v
  rw [Nat.cast_mul, show (R.factorial : ℂ) * m = R.factorial * (σ ζ - ζ) * (m * (σ ζ - ζ)⁻¹) by
    rw [mul_mul_mul_comm, mul_inv_cancel₀ (sub_ne_zero.2 n), mul_one], map_mul]
  exact (mul_le_of_le_one_right' w).trans_lt v
theorem specializes_of_normalized_monomials {a κ W c₁ B c g q e : ℕ} (shifted_commutator_sandwich_eq_zero : κ ≤ B) (tez_100 : W ≤ B) (l1 : c₁ ≤ B) (evr_100 : 1 ≤ B) (g1 : 0 < g) (hq : q = (a + 1 + 1) * κ + 0 + 1)
    (he : e = W + q * 3 + 1) (hc : c ≤ (a + e * c₁ + 2) * g) :
    c + a + (W + q * 3 + (2 + e * c₁ + 1)) ≤ (a + 2) * (g * (3 * (2 * B + 1) ^ 2)) := by
  have h1 : e ≤ (a + 2) * (4 * B + 4) := by nlinarith [Nat.mul_le_mul_left (a + 2) shifted_commutator_sandwich_eq_zero, Nat.zero_le (a * B)]
  have h2 := Nat.mul_le_mul h1 l1
  have h3 : a + e * c₁ + 2 ≤ (a + 2) * (2 * B + 1) ^ 2 := by nlinarith
  have h4 : e ≤ (a + 2) * (2 * B + 1) ^ 2 := h1.trans (Nat.mul_le_mul_left _ (by nlinarith))
  have h5 := hc.trans (Nat.mul_le_mul_right g h3)
  have abv_100 := Nat.le_mul_of_pos_right ((a + 2) * (2 * B + 1) ^ 2) g1
  rw [show (a + 2) * (g * (3 * (2 * B + 1) ^ 2)) = 3 * ((a + 2) * (2 * B + 1) ^ 2 * g) by ring]
  omega
attribute [local irreducible] PolynomialMethods.A
theorem graded_family_height_estimate (lv : F.CanonicalHeights_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) (weighted_monomial_mem : tagged_matrix_inverse_separation_condition) (m0 : integer_exponent_data) (t1 : adjoint_mem_and_neg_eigenvalue) (t2 : adjoint_translation_formula) {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily)
    {A : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 A) (s : PolynomialMethods.NumberFieldPolynomials_5.PolynomialExpressionBound D A) (pow_100 : PolynomialMethods.ArithmeticLinearRelations.matrix_action_reconstruction_condition D A) (pt : PolynomialMethods.ArithmeticLinearRelations.prime_matrix_lifting_condition D A) :
    ∃ κ ≤ PolynomialMethods.A 99 A, ∃ R : Set (complex_coordinate_condition D.n ℝ), (∀ y ∈ D.X, ∃ γ ∈ D.norm_kronecker_eq_mul 3, arithmeticAction_1 γ y ∈ R) ∧ ∀ y ∈ R, ∀ U X, D.ultrafilter_bounded U y → D.subalgebra_compatibility U X →
      ∃ x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y, ∃ t, ComplexVectorPairData D U t x ∧ ∃ Q : Finset (complex_coordinate_condition D.n ℝ), Q.card ≤ (X + 2) ^ κ ∧
        ∀ σ u, C.GaloisLevelCompatibility σ y y u → ∃ x' ∈ Q, ∃ v, C.GaloisLevelCompatibility σ x x' v := by
  classical
  obtain ⟨t, tb, pt⟩ := pt
  obtain ⟨c, PP, ⟨c0, re⟩, _, separating_coordinates_smul⟩ := pow_100
  have matrix_submodule_bound_combined := fun P a P' b => InvariantSubmodule.polynomial_expression_comparison definable_vector_combination lv count_le_succ_height_mul_pi polynomial_continuity_2 lie_normalizer_reduction_1 lie_compatible_arithmetic_action weighted_monomial_mem s (separating_coordinates_smul P a).1 (separating_coordinates_smul P' b).1 ((separating_coordinates_smul P a).2 P' b) ((separating_coordinates_smul P' b).2 P' b)
  obtain ⟨B, _, hB⟩ := descends_to_subfield.integral_transform_estimate_1 definable_vector_combination s tb
  have : A ≤ A := le_rfl
  have : PolynomialMethods.A 50 A ≤ PolynomialMethods.A 50 A := le_rfl
  have l : PP.card + (B * A ^ 2 + 4 + 1) * PolynomialMethods.A 50 A ≤ PolynomialMethods.A 99 A := by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination
  generalize PolynomialMethods.A 50 A = K at *
  refine ⟨_, l, {y | ∃ P ∈ PP, D.CompatibleValuationFamily P c y}, re, fun y ⟨P, hP, hr⟩ U X inu_100 de => ?_⟩
  obtain ⟨v, wed_100, complex_coordinate_components⟩ := (separating_coordinates_smul P hP).1 U y X hr inu_100.1 de
  obtain ⟨y₁, w, block_perturbation_estimate⟩ := t1 D t U y X v pt inu_100.1 ⟨de.1, complex_coordinate_components⟩
  choose! Q differential_coefficient_eval hQ using fun P' b => matrix_submodule_bound_combined P hP P' b y U X (B * (A * X ^ 2) ^ 2) hr inu_100 de
  have tr := hB v (A * X ^ 2) fun p q => by
    exact_mod_cast wed_100 p q
  refine ⟨y₁, w, _, block_perturbation_estimate, PP.biUnion Q, (Finset.card_biUnion_le_card_mul _ _ _ differential_coefficient_eval).trans (descends_to_subfield.elliptic_relation_descent le_rfl), fun σ u mk => ?_⟩
  obtain ⟨t', x, u', a1, a2, a3, le_one_sub_inv_mul⟩ := t2 D _ σ y u U _ y₁ mk inu_100 w block_perturbation_estimate
  obtain ⟨δ, hδ, P', hP', r'⟩ := re x a1.1
  exact ⟨_, Finset.mem_biUnion.2 ⟨P', hP', hQ P' hP' t' x a1 δ hδ a3 (le_one_sub_inv_mul ▸ tr) r'⟩, _, ((m0 D (graded_matrix_ring C) σ y₁ x u' a2).2.2.1 δ hδ).1⟩

theorem theta_height_bound_of_arithmetic_descent (wt : FiniteVariableFamily) (h0 : integral_differential_tensor_lattice) (f1 : MatrixSubmoduleGeometry.constraint_indicator_product) (exists_alg_equiv_of_fixed_values : unlikely_intersection_height_bound_3) (m0 : integer_exponent_data) (hK : K) (first_factor_relation_of_product : polynomial_analyticity_condition_1) (differential_system_pairing : ArithmeticAlgebra.field_height_constant_le_sum) {S : DerivationEmbeddingInvariance} {D : IsHypersurfacePresentation}
    {c₂ : ℝ} {N W : ℕ} (sz : valuation_bound_condition_16 (S.C D) c₂) (is_compatible_lie_extension : 0 < N) (un : ∀ O σ, preserves_tagged_data O σ → O.valuation (N : ℂ) < 1 ∨ σ ((S.C D).ζ 3) = (S.C D).ζ 3)
    (hW : 2 * (Fintype.card (Fin ((S.C D).r 3)) : ℝ) ^ 2 * |c₂| + 2 + |(2 : ℝ)| + Real.log N ≤ W) : ∀ y y' x (k₀ k : Equ_100) [NumberField k₀] [NumberField k] b (Q : Finset (complex_coordinate_condition D.n ℝ))
      (A A' B q : ℝ), (S.C D).GeneratedFunctionAlgebra k₀ y → k₀ ≤ k → (S.C D).GeneratedFunctionAlgebra k y' → D.ultrafilter_bounded b x → y ∈ D.analytic_sequence_of_auxiliary_hypotheses b x →
      (∀ σ u, (S.C D).GaloisLevelCompatibility σ y y u → ∃ x' ∈ Q, ∃ v, (S.C D).GaloisLevelCompatibility σ x x' v) →
      (∀ x' (k : Equ_100) [NumberField k] ξ, equivariant_coordinate_condition_1 (S.C D) x k ξ → (S.C D).GeneratedFunctionAlgebra k x' → DifferentialHeightData k (fun O => H.CoprimeTripleSequence (S.C D) x O ∨
        (matrix_subspace_map_condition (definable_coordinate_bounds ((S.C D).θ 3 x)) (definable_coordinate_bounds ((S.C D).θ 3 x')) O ∧ x' ∉ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) {x})) (ht ξ / A' + B)) →
      1 ≤ A → 0 ≤ A' → 0 ≤ B → Q.card + 1 ≤ q → W * q ^ 3 * A ≤ A' → y' ∈ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) (D.analytic_sequence_of_auxiliary_hypotheses b x) ∨
        DifferentialHeightData k (matrix_subspace_map_condition (definable_coordinate_bounds ((S.C D).θ 3 y)) (definable_coordinate_bounds ((S.C D).θ 3 y'))) (field_height_constant k₀ / A + W * q ^ 3 * ((finrank ℚ k : ℝ) ^ 2 + B)) := by
  classical
  have valuation_specialization_of_integral_generator := @completion_limit_of_lie_relations D
  set C := S.C D with hC
  obtain ⟨AnalyticParametrization, hζ⟩ := C.base 3 three_pos dvd_rfl
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = Fintype.card (Fin (C.r 3)) ^ 2 := ⟨_, rfl⟩
  have tendsto_inv_pow_at_top_zero : 0 ≤ r := by rw [hr]; positivity
  rw [← hr] at hW
  intro y y' x k₀ k _ _ b Q A A' B q i₀ transfer_of_algebraic_independent_images i' exists_nonarchimedean_product_approximation hy hQ inv_product_pos_and_le_inv_mul_pow A1 exists_preimage_of_mem_degree_zero constantZero_1 hq hA
  refine or_iff_not_imp_left.2 fun nb => ?_
  have hx := exists_nonarchimedean_product_approximation.1.1
  let ρ := fun z => definable_coordinate_bounds (C.θ 3 z)
  have G : ∀ σ : ℂ ≃+* ℂ, σ (C.ζ 3) = C.ζ 3 → (ρ y = fun i => σ (ρ y i)) → ∃ x' ∈ Q, x' ∈ D.X ∧ ρ x' = fun i => σ (ρ x i) :=
    fun σ h e => by
      obtain ⟨u, m⟩ := sum_abs_log_finite_places_le m0 h hy.1 hy.1 e
      obtain ⟨x', a, v, m'⟩ := hQ σ u m
      exact ⟨x', a, (C.wf _ _ _ _ m').2.1, theta_coordinates_galois_equivariant h m'⟩
  have period_function_space : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k₀, σ a = a) → _ := fun σ h =>
    G σ (h _ i₀.2.2.1) (funext fun i => (h _ (i₀.2.2.2 _ _)).symm)
  have extend_with_witnesses : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k₀, σ a = a) → (fun i => σ (ρ x i)) ∈ Q.image ρ := fun σ h =>
    Finset.mem_image.2 ((period_function_space σ h).imp fun _ c => ⟨c.1, c.2.2⟩)
  obtain ⟨k₁, _, l₁, d₁, m₁⟩ := f1 k₀ _ (ρ x) _ extend_with_witnesses
  have : NumberField k₁ := NumberField.of_module_finite ℚ _
  obtain ⟨F, hF⟩ : ∃ F, F = k₀ ⊔ IntermediateField.adjoin ℚ (Set.range (ρ x)) := ⟨_, rfl⟩
  obtain ⟨_, pri_104⟩ := unit_parameter_estimate (k := k₁) (k' := F) (hF ▸ sup_le l₁ (IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact m₁ i)))
  have lF : k₀ ≤ F := hF ▸ le_sup_left
  have mF : ∀ i, ρ x i ∈ F := fun i => hF ▸ le_sup_right (a := k₀) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)
  have pt : ∀ (E : Equ_100) [NumberField E], k₀ ≤ E → ∀ z ∈ D.X, (∀ i, ρ z i ∈ E) → C.GeneratedFunctionAlgebra E z := fun E _ l z hz h =>
    ⟨hz, inferInstance, l i₀.2.2.1, fun i j => h (i, j)⟩
  let ξ : _ → F := fun i => ⟨_, mF i⟩
  obtain ⟨t, ht'⟩ : ∃ t, t = r * ht ξ / A' + B := ⟨_, rfl⟩
  have t0 : 0 ≤ t := ht' ▸ add_nonneg (div_nonneg (mul_nonneg tendsto_inv_pow_at_top_zero (exc_101 _)) exists_preimage_of_mem_degree_zero) constantZero_1
  have R : ∀ (E : Equ_100) [NumberField E], k₀ ≤ E → (∀ i, ρ x i ∈ E) → ∀ z ∈ D.X, (∀ i, ρ z i ∈ E) →
      DifferentialHeightData E (fun O => H.CoprimeTripleSequence C x O ∨ matrix_subspace_map_condition (ρ x) (ρ z) O ∧ ρ z ≠ ρ x) t := fun E _ l h z hz h' => by
    refine differential_height_data_mono (inv_product_pos_and_le_inv_mul_pow z E (fun i => ⟨_, h i⟩) ⟨pt E l x hx h, fun _ => rfl⟩ (pt E l z hz h'))
      (fun O c => c.imp_right fun c => ⟨c.1, fun o => c.2 ((theta_eq_iff_mem_orbit hx hz).2 o)⟩) ?_
    have a := (h0.1 _ (C.θ 3 x)).2.2.2
    rw [ht']
    refine add_le_add (div_le_div_of_nonneg_right ((a E _ (AnalyticParametrization.model.ne x hx) fun _ => rfl).2.trans ?_) exists_preimage_of_mem_degree_zero) le_rfl
    exact hr ▸ mul_le_mul_of_nonneg_left (a F ξ (AnalyticParametrization.model.ne x hx) fun _ => rfl).1 tendsto_inv_pow_at_top_zero
  have cartier_operator_of_perfect_field : ((Q.image ρ).card : ℝ) + 1 ≤ q := le_trans (by exact_mod_cast Nat.succ_le_succ Finset.card_image_le) hq
  have q0 : (0 : ℝ) ≤ Q.card := Nat.cast_nonneg _
  have dq : (finrank ℚ F : ℝ) ^ 2 ≤ (finrank ℚ k * q) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (le_trans
    (by exact_mod_cast pri_104.trans d₁) (mul_le_mul (Nat.cast_le.2 (unit_parameter_estimate transfer_of_algebraic_independent_images).2) ((le_add_of_nonneg_right zero_le_one).trans cartier_operator_of_perfect_field)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _))) 2
  have e1 := differential_system_pairing k₀ F _ (ρ x) ((Q.image ρ).filter (· ∈ RationalAndLocalMatrixData k₀ (ρ x) \ {ρ x})) (fun _ => t) hF (Set.ext fun η => by
      rw [Finset.mem_coe, Finset.mem_filter]
      exact ⟨fun c => c.2, fun c => ⟨c.1.elim fun σ a => a.2 ▸ extend_with_witnesses σ a.1, c⟩⟩) fun η hη E _ l h => by
    obtain ⟨-, ⟨σ, a, rfl⟩, ne⟩ := Finset.mem_filter.1 hη
    obtain ⟨z, -, hz, e⟩ := period_function_space σ a
    rw [← e] at h ne ⊢
    exact differential_height_data_mono (R E (lF.trans l) (fun i => l (mF i)) z hz h) (fun O c => .inr ⟨c, ne⟩) le_rfl
  rw [Finset.sum_const, nsmul_eq_mul] at e1
  have e2 := sz x F ξ t ⟨pt F lF x hx mF, fun _ => rfl⟩ (differential_height_data_mono (R F lF mF x hx mF) (fun O c => .inl c) le_rfl)
  have spe_100 : ht ξ ≤ |c₂| * (field_height_constant k₀ + (|(2 : ℝ)| + 1) * (finrank ℚ k * q) ^ 2 + q * t) := by
    refine e2.trans (mul_le_mul (le_abs_self _) ?_ (add_nonneg (add_nonneg field_height_constant_nonneg t0) (by positivity)) (abs_nonneg _))
    have a1 := mul_le_mul (le_abs_self (2 : ℝ)) dq (by positivity) (abs_nonneg _)
    have a2 := mul_le_mul_of_nonneg_right ((add_le_add (Nat.cast_le.2
      (Finset.card_filter_le _ (· ∈ RationalAndLocalMatrixData k₀ (ρ x) \ {ρ x}))) le_rfl).trans cartier_operator_of_perfect_field) t0
    linarith
  let Adj_101 : (ℂ ≃+* ℂ) → Prop := fun σ => σ (C.ζ 3) = C.ζ 3 ∧ ρ y' = fun i => σ (ρ y i)
  obtain ⟨T, eq_zero_of_forall_lie_eq_zero, hT⟩ : ∃ T : Finset (_ → ℂ), T.card ≤ Q.card ∧ ∀ σ, Adj_101 σ → (fun i => σ (ρ x i)) ∈ T := by
    by_cases c : ∃ σ, Adj_101 σ
    · obtain ⟨σ₀, z0, e0⟩ := c
      refine ⟨Q.image fun z i => σ₀ (ρ z i), Finset.card_image_le, fun σ ⟨map_zeta_ratio_inv_action, e1⟩ => ?_⟩
      obtain ⟨z, a, -, e⟩ := G (σ.trans σ₀.symm) (σ₀.symm_apply_eq.2 (map_zeta_ratio_inv_action.trans z0.symm))
        (funext fun i => σ₀.eq_symm_apply.2 (congrFun (e0.symm.trans e1) i))
      exact Finset.mem_image.2 ⟨z, a, funext fun i => σ₀.eq_symm_apply.1 (congrFun e i)⟩
    · exact ⟨∅, Nat.zero_le _, fun σ h => absurd ⟨σ, h⟩ c⟩
  have finite_prime_condition_of_max_valuation_diff := (wt k).1 _ (T.filter fun η => ∃ σ, Adj_101 σ ∧ η = fun i => σ (ρ x i)) (fun η => matrix_subspace_map_condition (ρ x) η)
    (fun _ => (Q.card * Q.card : ℕ) * t) (fun O => ∃ σ, preserves_tagged_data O σ ∧ Adj_101 σ) (fun η hη => by
      obtain ⟨-, σ, s, rfl⟩ := Finset.mem_filter.1 hη
      obtain ⟨z, v, m, -⟩ := (C.ex 3 σ three_pos dvd_rfl s.1).1 x hx
      have e : ρ z = fun i => σ (ρ x i) := theta_coordinates_galois_equivariant s.1 m
      obtain ⟨E, _, l, deriv_adjoint_exponential, analytic_condition_on_extension⟩ := f1 k _ (Sum.elim (ρ x) (ρ z)) ((Q.image ρ ×ˢ T).image fun p => Sum.elim p.1 p.2) fun τ h =>
        Finset.mem_image.2 ⟨(_, _), Finset.mem_product.2 ⟨extend_with_witnesses τ fun a ha => h a (transfer_of_algebraic_independent_images ha), hT (σ.trans τ)
          ⟨(congrArg τ s.1).trans (h _ i'.2.2.1), funext fun i => (h _ (i'.2.2.2 _ _)).symm.trans (congrArg τ (congrFun s.2 i))⟩⟩,
          funext fun i => by rw [e]; cases i <;> rfl⟩
      have : NumberField E := NumberField.of_module_finite ℚ _
      rw [← e]
      refine ((wt k).2.2.2 E _ t _ l).2 (deriv_adjoint_exponential.trans ((mul_comm _ _).trans_le (Nat.mul_le_mul_right _ (Finset.card_image_le.trans
        ((Finset.card_product _ _).trans_le (Nat.mul_le_mul Finset.card_image_le eq_zero_of_forall_lie_eq_zero)))))) (differential_height_data_mono (R E (transfer_of_algebraic_independent_images.trans l)
          (fun i => analytic_condition_on_extension (.inl i)) z (C.wf _ _ _ _ m).2.1 fun i => analytic_condition_on_extension (.inr i)) (fun O c => .inr ⟨c, fun o => nb ?_⟩) le_rfl)
      obtain ⟨u, m'⟩ := sum_abs_log_finite_places_le m0 s.1 hx hx (o.symm.trans e)
      exact valuation_specialization_of_integral_generator exists_alg_equiv_of_fixed_values m0 hK first_factor_relation_of_product exists_nonarchimedean_product_approximation hy s.1 m' i'.1 s.2)
    fun O _ ⟨σ, a, s⟩ => ⟨_, Finset.mem_filter.2 ⟨hT σ s, σ, s, rfl⟩, σ, a, rfl⟩
  refine differential_height_data_mono (differential_height_of_cover wt finite_prime_condition_of_max_valuation_diff ((wt k).2.1 N is_compatible_lie_extension) fun O ⟨σ, a, e⟩ => (un O σ a).symm.imp_left fun z => ⟨σ, a, z, e⟩) (fun _ => id)
    (le_trans ?_ (exists_exponential_counting_parameters tendsto_inv_pow_at_top_zero (abs_nonneg _) (abs_nonneg _) (by linarith) A1 constantZero_1 field_height_constant_nonneg t0 (Nat.one_le_cast.2 finrank_pos)
      (Real.log_natCast_nonneg N) hW hA ht' spe_100))
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_right (le_trans ?_ (pow_le_pow_left₀ q0 (by linarith) 3)) t0) le_rfl
  exact_mod_cast (Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans eq_zero_of_forall_lie_eq_zero)).trans_eq (by ring)

theorem height_bound_of_weighted_lattice (wt : FiniteVariableFamily) (h0 : integral_differential_tensor_lattice) (f1 : MatrixSubmoduleGeometry.constraint_indicator_product) (lv : F.CanonicalHeights_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) (weighted_monomial_mem : tagged_matrix_inverse_separation_condition) (exists_alg_equiv_of_fixed_values : unlikely_intersection_height_bound_3)
    (m0 : integer_exponent_data) (hK : K) (t1 : adjoint_mem_and_neg_eigenvalue) (t2 : adjoint_translation_formula) (integral_base_of_positive_level : multivariate_polynomial_condition_29) (first_factor_relation_of_product : polynomial_analyticity_condition_1) (differential_system_pairing : ArithmeticAlgebra.field_height_constant_le_sum) {S : DerivationEmbeddingInvariance} {D : IsHypersurfacePresentation} {β c₁ c₂ : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 β)
    (s : PolynomialMethods.NumberFieldPolynomials_5.PolynomialExpressionBound D β) (pow_100 : PolynomialMethods.ArithmeticLinearRelations.matrix_action_reconstruction_condition D β) (pt : PolynomialMethods.ArithmeticLinearRelations.prime_matrix_lifting_condition D β) (az : PolynomialMethods.is_dependent_over_set β ((S.C D).ζ 3)) (r1 : (S.C D).r 3 ≤ β) (l1 : c₁ ≤ β)
    (exists_square_decomposition_of_quartic : c₂ ≤ β) (inv_product_pos_and_le_inv_mul_pow : bounded_valuation_condition (S.C D) c₁) (sz : valuation_bound_condition_16 (S.C D) c₂) : ∃ c ≤ PolynomialMethods.A 120 β, valuation_complexity_bound (S.C D) c := by
  obtain ⟨κ, shifted_commutator_sandwich_eq_zero, R, hR, exists_factorial_unit_bound⟩ := graded_family_height_estimate lv count_le_succ_height_mul_pi polynomial_continuity_2 lie_normalizer_reduction_1 lie_compatible_arithmetic_action weighted_monomial_mem m0 t1 t2 (S.C D) definable_vector_combination s pow_100 pt
  obtain ⟨M, M0, FreeGradedGenerators, un⟩ := exists_bounded_exceptional_denominator definable_vector_combination az
  obtain ⟨W, hW⟩ : ∃ W, W = 2 * (S.C D).r 3 ^ 2 * c₂ + 4 + M := ⟨_, rfl⟩
  have tez_100 : W ≤ PolynomialMethods.A 99 β := hW.trans_le (by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination)
  have la := theta_height_bound_of_arithmetic_descent wt h0 f1 exists_alg_equiv_of_fixed_values m0 hK first_factor_relation_of_product differential_system_pairing (W := W) sz M0 un (by
    rw [hW, Fintype.card_fin, Nat.abs_cast, abs_two]
    push_cast
    linarith [Real.log_le_self M.cast_nonneg])
  have := s.1
  have : PolynomialMethods.A 99 β ≤ PolynomialMethods.A 99 β := le_rfl
  have g1 : (0 + 2) * (3 * (2 * PolynomialMethods.A 99 β + 1) ^ 2) ^ (D.n + 1) ≤ PolynomialMethods.A 120 β := by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination
  replace l1 : c₁ ≤ PolynomialMethods.A 99 β := PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound l1
  have evr_100 : 1 ≤ PolynomialMethods.A 99 β := PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide)
  generalize PolynomialMethods.A 99 β = B at *
  clear hW
  have key : ∀ j a : ℕ, ∃ c ≤ (a + 2) * (3 * (2 * B + 1) ^ 2) ^ j, ∀ A : ℝ, 2 ≤ A → ∀ y ∈ R, ∀ y' (k₀ k : Equ_100) [NumberField k₀] [NumberField k],
      (S.C D).GeneratedFunctionAlgebra k₀ y → k₀ ≤ k → (S.C D).GeneratedFunctionAlgebra k y' → ∀ b (N : ℕ), D.ultrafilter_bounded b y → b ≤ D.subobject_of_weighted_submodule y → D.subalgebra_compatibility b N → (N : ℝ) ≤ A ^ a →
      finrank ℚ (complex_coordinate_condition D.n ℚ) < finrank ℚ b + j → ScaleDominates D (A ^ c) y y' ∨
        DifferentialHeightData k (matrix_subspace_map_condition (definable_coordinate_bounds ((S.C D).θ 3 y)) (definable_coordinate_bounds ((S.C D).θ 3 y'))) (field_height_constant k₀ / A + (A + finrank ℚ k) ^ c) := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨0, Nat.zero_le _, fun _ _ _ _ _ _ _ _ _ _ _ _ b _ _ _ _ _ h => absurd h (not_lt.2 (Submodule.finrank_le b))⟩
    | succ j ih =>
      intro a
      obtain ⟨q, hq⟩ : ∃ q, q = (a + 1 + 1) * κ + 0 + 1 := ⟨_, rfl⟩
      obtain ⟨e, he⟩ : ∃ e, e = W + q * 3 + 1 := ⟨_, rfl⟩
      obtain ⟨c, hc, ih⟩ := ih (a + e * c₁)
      refine ⟨c + a + (W + q * 3 + (2 + e * c₁ + 1)), specializes_of_normalized_monomials (g := (3 * (2 * B + 1) ^ 2) ^ j) shifted_commutator_sandwich_eq_zero tez_100 l1 evr_100 (by positivity) hq he hc,
        fun A A2 y hy y' k₀ k _ _ i₀ transfer_of_algebraic_independent_images i' b N tb lb pulled_back_operator_condition hN hj => ?_⟩
      clear hc
      obtain ⟨x, w, t, p, Q, differential_coefficient_eval, hQ⟩ := exists_factorial_unit_bound y hy b N tb pulled_back_operator_condition
      have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
      have A1 : 1 ≤ A := by linarith
      have p2 : 2 ≤ A + finrank ℚ k := by linarith
      by_cases cont_diff_at_smul_fderiv_apply : H.projective_point_field_condition D x ((A ^ e) ^ c₁)
      · obtain ⟨U, N', ne, h_mem_1071, h_loc_318, matrix_relation_complexity_bound, hN'⟩ := cont_diff_at_smul_fderiv_apply
        obtain ⟨s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos⟩ := con_101 count_le_succ_height_mul_pi lie_normalizer_reduction_1 weighted_monomial_mem tb lb w p h_mem_1071 h_loc_318 ne pulled_back_operator_condition matrix_relation_complexity_bound
        refine (ih A A2 y hy y' k₀ k i₀ transfer_of_algebraic_independent_images i' _ _ s1 s2 determinant_product_equations_of_pos ?_ (by have := Submodule.finrank_lt_finrank_of_lt mul_vec_eq_zero_of_det_ne_zero; omega)).imp
          (fun ⟨V, M, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ => ⟨V, M, a1, a2, a3, le_one_sub_inv_mul.trans (pow_le_pow_right₀ A1 (by omega)), iterate_two_pow_le_ack⟩)
          fun h => differential_height_data_mono h (fun _ => id) (add_le_add le_rfl (pow_le_pow_right₀ (by linarith) (by omega)))
        rw [Nat.cast_mul, pow_add, pow_mul]
        exact mul_le_mul hN hN' (Nat.cast_nonneg _) (by positivity)
      have h_loc_9225 : ∀ z : ℝ, 2 ≤ z → (W : ℝ) ≤ z ^ W := fun z h =>
        le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two h W)
      refine (la y y' x k₀ k b Q A (A ^ e) ((A ^ e) ^ c₁) (A ^ q) i₀ transfer_of_algebraic_independent_images i' (((lie_normalizer_reduction_1 D b y).2 tb).1 x w)
        (local_approximation_bound.chart_fiber_eq w.2 ▸ local_approximation_bound.mem_analytic_sequence_of_transform tb.1.1) hQ (fun x' E _ ξ h h' => (inv_product_pos_and_le_inv_mul_pow _ (A2.trans (le_self_pow₀ A1 (by omega))) x x' E ξ h h').resolve_left cont_diff_at_smul_fderiv_apply)
        A1 (by positivity) (by positivity) ?_ ?_).imp
          (fun h => ⟨b, N, tb, lb, pulled_back_operator_condition, hN.trans (pow_le_pow_right₀ A1 (by omega)), local_approximation_bound.chart_fiber_eq w.2 ▸ h⟩)
          fun h => differential_height_data_mono h (fun _ => id) (add_le_add le_rfl (le_trans ?_ (pow_le_pow_right₀ (by linarith) (Nat.le_add_left _ _))))
      · exact hq ▸ add_le_pow_add_succ_1 A2 (le_trans (by exact_mod_cast differential_coefficient_eval) (pow_le_pow_mul_of_le_pow_1 (by positivity)
          (add_le_pow_add_succ_1 A2 hN (A2.trans_eq (pow_one A).symm)) κ)) (pow_zero A).ge
      · rw [he, pow_succ A, pow_add, pow_mul]
        have := h_loc_9225 A A2
        gcongr
      · have l : A ≤ A + finrank ℚ k := by linarith
        rw [pow_add, pow_add, pow_mul]
        exact mul_le_mul (mul_le_mul (h_loc_9225 _ p2) (by gcongr) (by positivity) (by positivity)) (add_le_pow_add_succ_1 p2
          (pow_le_pow_left₀ d0 (by linarith) 2) (pow_le_pow_mul_of_le_pow_1 (by positivity) (pow_le_pow_left₀ (by linarith) l e) c₁))
          (by positivity) (by positivity)
  obtain ⟨c, hc, key⟩ := key (finrank ℚ (complex_coordinate_condition D.n ℚ) + 1) 0
  refine ⟨c, le_trans (by rwa [finrank_fin_fun] at hc) g1, fun A A2 y y' k₀ k _ _ i₀ transfer_of_algebraic_independent_images i' => ?_⟩
  obtain ⟨γ, hγ, r⟩ := hR y i₀.1
  have i₁ := (integral_base_of_positive_level D _ k₀ y i₀).1 γ hγ
  have := key A A2 _ r y' k₀ k i₁ transfer_of_algebraic_independent_images i' ⊥ 1 ⟨local_approximation_bound.bot_lie_subspace_properties i₁.1, fun _ _ _ => bot_le⟩ bot_le
    ⟨one_pos, fun a => ⟨0, funext fun _ => Int.cast_zero, fun x (h : x = 0) => by rw [h, mulVec_zero, dotProduct_zero]⟩⟩
    (by simp) (by omega)
  rw [(theta_eq_iff_mem_orbit i₀.1 i₁.1).2 ⟨γ, hγ, _, rfl, rfl⟩] at this
  refine this.imp_left fun h => ?_
  have := scale_dominates_arithmetic_action lv lie_compatible_arithmetic_action (inv_mem hγ) h
  rwa [← local_approximation_bound.matrix_mul_action_eq_comp_apply, inv_mul_cancel, local_approximation_bound.one_matrix_action] at this

open PolynomialMethods ArithmeticAlgebra in
theorem valuation_condition_of_finite_matrix (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) (y : FiberAnalyticHypotheses) (f1 : MatrixSubmoduleGeometry.constraint_indicator_product) (t2 : adjoint_translation_formula) (integral_base_of_positive_level : fib_100.multivariate_polynomial_condition_29) (pt : PolynomialGrowth.prime_matrix_data_of_graded_generators) : number_field_valuation_condition_44 := fun differential_system_pairing F S p transfer_definable_iff_from_distinguished_model inv_product_pos_and_le_inv_mul_pow sz D R sd => by
  have g := p.transfer_invariant_valuation_predicate.toGradedFractionGenerators
  have l : F R ≤ mem_succ_of_bounded_iteration F R := iterate_le_iterate_of_le_1 (m := 1) (n := 99) g (by norm_num) R
  have analytic_at_of_local_condition := (lt_growth_function g R).le.trans l
  have n := p.nm.nm D 3 R sd ⟨three_pos, dvd_rfl, le_trans (by norm_num) sd.1⟩
  obtain ⟨c, hc, h⟩ := height_bound_of_weighted_lattice a.wt a.h0 f1 x.lv x.count_le_succ_height_mul_pi x.polynomial_continuity_2 x.lie_normalizer_reduction_1 x.lie_compatible_arithmetic_action y.weighted_monomial_mem y.conj y.m0 y.k y.t1 t2 integral_base_of_positive_level y.polynomial_analyticity_of_continuity differential_system_pairing (le_trans sd.1 analytic_at_of_local_condition)
    (PolynomialGrowth.polynomial_expression_bound_mono_1 (PolynomialGrowth.polynomial_expression_estimate sd) analytic_at_of_local_condition) (finite_scale_index.fib_100.InvariantSubmodule.matrix_reduction_of_height_bounds x.count_le_succ_height_mul_pi F g p.red D R _ sd le_rfl) (pt F g transfer_definable_iff_from_distinguished_model D R _ sd le_rfl) (dependent_mono_1 n.ζ l) (n.r.trans l) l l
    (inv_product_pos_and_le_inv_mul_pow D R sd) (sz D R sd)
  have b : 65536 ≤ R := sd.1
  exact h.up _ (hc.trans ((stage_bound_mono_1 (n := 9 * 14) (by norm_num) _).trans ((iterate_mono_3 g 14 _).trans
    ((Function.iterate_add_apply F 14 99 R).ge.trans (iterate_le_successor_bound g (by omega))))))
end ArithmeticMatrix.SubexponentialWeightedAction
