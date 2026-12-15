import P.RelativelyClosedPullbackField_M47977
import P.ValuationSpecialization_M91484
import P.WeightedIrreducibilityBounds_M97843
import P.ExistsUniformValuationBoundOfIsAlgebra_M02019
import P.IsIntegralOfPrimeLocalTests_M04683

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PolynomialMatrixIntegrals
open Matrix Finset finite_scale_index.L
open W (aeval_eq_zero_iff_of_prime_relation bifiltration_and_deriv_compatibility_of_over matrix_sequence_congruence valuative_differential_condition BoundedCentralizerWitness Pair rational_matrix_bound_2 bounded_presentation_embedding determinant_product_equations)
open polynomial_differentiation_condition_1 (pairing_condition_of_abs_det_le LieEndomorphismCompatibility ModularDivisibilityData RationalLieEmbedding com_124 eval_comp_const com_120 EquivariantThetaMap CutOutInWeight_1 AffineLieMorphism)
open polynomial_differentiation_condition_1.A is_adjoint_weight_basis is_adjoint_weight_basis.Int_101
open is_adjoint_weight_basis.int_102 hiding M
open PolynomialMethods (IteratedIdealBounds is_dependent_over_set HeightAxioms)

def polynomial_degree_condition_36 : Prop := ∀ D₀ m₀ ρ₀ h_loc_16503 a₀ z₀ y₀ t₀ e₀ i H₀ φ₀ c₀ y' s₀ j H₁ φ₁ c₁ e₁ n R, PolynomialMethods.ContainsSpecialLinear_1 R → n ≤ R → m₀ ≤ R → IsHypersurfacePresentation.n D₀ ≤ R →
  (∀ k, IteratedIdealBounds R (ρ₀ k)) → IteratedIdealBounds R a₀ → IteratedIdealBounds R φ₀ → IteratedIdealBounds R φ₁ → ModularDivisibilityData (D := D₀) (m := m₀) ρ₀ h_loc_16503 a₀ y₀ z₀ t₀ e₀ →
  RationalLieEmbedding D₀ (t₀ i) H₀ φ₀ c₀ → CutOutInWeight_1 H₀ y' s₀ → RationalLieEmbedding H₀ (s₀ j) H₁ φ₁ c₁ → e₁ * e₀ i = e₁ → (∀ b ∈ com_120 ρ₀ a₀ φ₀, b * com_124 e₁ = com_124 e₁ * b) →
  PolynomialMethods.prime_finset_condition_6.compatible_coordinate_embedding R ρ₀ h_loc_16503 a₀ (aeval_eq_zero_iff_of_prime_relation φ₀ y' + c₀) (φ₀ * φ₁) e₁ → ∃ c ≤ PolynomialMethods.A 23 R, ∀ D ι X t m ρ ψ a z e q α l e' H φ ι' s l', D.n ≤ n →
    bounded_presentation_embedding D₀ D ι X X → determinant_product_equations D ι t₀ t → LieRepresentationData (m := m) ρ ψ a z (aeval_eq_zero_iff_of_prime_relation ι y₀) t e X q → ProjectiveBoxChart ρ ψ a z ι ρ₀ h_loc_16503 a₀ z₀ e₀ e X → LieEndomorphismCompatibility D X α →
    l * α = α * t i → PeriodUniformization ρ ψ a (bifiltration_and_deriv_compatibility_of_over α) (e i) e' → rational_matrix_bound_2 X e' → RationalLieEmbedding D l H φ (aeval_eq_zero_iff_of_prime_relation (α * ι) c₀) → rational_matrix_bound_2 1 φ → φ * ι' = α * ι * φ₀ →
    bounded_presentation_embedding H₀ H ι' X X → determinant_product_equations H ι' s₀ s → AffineLieMorphism H X (s j) l' → ∃ d, 0 < d ∧ d ≤ (X + 2) ^ c ∧ ∀ (N : ℕ) (g : transform_compatible m ℤ) A, 0 < N →
      A = (fun x => aeval_eq_zero_iff_of_prime_relation φ x + aeval_eq_zero_iff_of_prime_relation (α * ι) c₀) '' W.ThetaLevelHypotheses H (bifiltration_and_deriv_compatibility_of_over l') → ∀ x ∈ A, ∀ x' ∈ A, ConjugatePeriodLattice (d * N) g 1 → (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le g)ᵀ * ψ * multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le g = ψ →
      multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le g * (1 - e') = 1 - e' → bifiltration_and_deriv_compatibility_of_over (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le g) * (real_coordinate_matrix_1 ρ z x * bifiltration_and_deriv_compatibility_of_over e') = real_coordinate_matrix_1 ρ z x' * bifiltration_and_deriv_compatibility_of_over e' * bifiltration_and_deriv_compatibility_of_over (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le g) →
      ∃ γ ∈ D.norm_kronecker_eq_mul N, pairing_condition_of_abs_det_le γ * l = l * pairing_condition_of_abs_det_le γ ∧ arithmeticAction_1 γ '' A = A ∧ arithmeticAction_1 γ x = x' ∧
        ∀ y, aeval_eq_zero_iff_of_prime_relation l y = y → bifiltration_and_deriv_compatibility_of_over (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le g) * (real_coordinate_matrix_1 ρ z y * bifiltration_and_deriv_compatibility_of_over e') = real_coordinate_matrix_1 ρ z (arithmeticAction_1 γ y) * bifiltration_and_deriv_compatibility_of_over e' * bifiltration_and_deriv_compatibility_of_over (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le g)

theorem height_axioms_of_dependence_1 {R : ℕ} {q : ℚ} (h : is_dependent_over_set R q) : HeightAxioms R q := by
  obtain ⟨P, p0, d, c, e⟩ := h
  refine ⟨?_, PolynomialMethods.K.ValuedSubfields_1.den p0 c e⟩
  obtain ⟨P', p1, -, c', e'⟩ := PolynomialMethods.K.ValuedSubfields_1.exi_104 p0 c d e
  obtain rfl | z := eq_or_ne q 0
  exacts [Nat.zero_le _, Rat.den_inv_of_ne_zero z ▸ PolynomialMethods.K.ValuedSubfields_1.den p1 c' e']
theorem matrix_bound_le_polynomial_bound (k R : ℕ) : PolynomialMatrix_4.E k R ≤ PolynomialMethods.A k R := by
  have t : ∀ x j, PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images j x ≤ ack 4 (x + j) := fun x j => by
    induction j with
    | zero => exact (lt_ack_right 4 x).le
    | succ j i =>
      have := Nat.pow_le_pow_right two_pos i
      have := Nat.two_pow_pos (ack 4 (x + j))
      rw [PolynomialMatrix_4.refinement_succ_eq_mul, ← add_assoc, show ack 4 (x + j + 1) = ack 3 (ack 4 (x + j)) from ack_succ_succ 3 _, ack_three, pow_add]
      omega
  induction k with
  | zero => exact le_rfl
  | succ k i =>
    rw [PolynomialMatrix_4.growth_succ_1, PolynomialMethods.NumberFieldPolynomials_5.iterate_bound_succ]
    refine ((t _ _).trans (le_trans ?_ (ack_succ_right_le_ack_succ_left 5 _))).trans (ack_mono_right 6 i)
    rw [ack_succ_succ 4]
    exact ack_mono_right 4 (le_trans (show _ ≤ ack 2 (PolynomialMatrix_4.E k R) by rw [ack_two]; omega) (ack_mono_left _ (by norm_num : 2 ≤ 5)))
theorem factorial_expression_le_growth {Q c n m : ℕ} (g : PolynomialMethods.ContainsSpecialLinear_1 Q) (h : c ≤ PolynomialMatrix_4.E 22 Q) (u : n ≤ Q) (v : m ≤ Q) :
    (c.factorial + Q.factorial + 2 * (m * n) + 2 + 2) * (n + 9) * 2 * c * 13 ≤ PolynomialMethods.A 23 Q :=
  (PolynomialMatrix_4.con_101 g (PolynomialMatrix_4.Le.mono (j := 10) (.mul (.mul (.mul (.mul (.add (.add (.add (.add (.norm_group_error_le (.measure_singleton_eq_zero h)) (.norm_group_error_le (.measure_singleton_eq_zero (PolynomialMatrix_4.le_expansion 22 Q))))
    (.mul .exists_exponential_counting_parameters (.mul (.measure_singleton_eq_zero (PolynomialMatrix_4.exists_alg_hom_of_relations 22 v)) (.measure_singleton_eq_zero (PolynomialMatrix_4.exists_alg_hom_of_relations 22 u))))) .exists_exponential_counting_parameters) .exists_exponential_counting_parameters) (.add (.measure_singleton_eq_zero (PolynomialMatrix_4.exists_alg_hom_of_relations 22 u)) .exists_exponential_counting_parameters)) .exists_exponential_counting_parameters) (.measure_singleton_eq_zero h))
    .exists_exponential_counting_parameters))).trans (matrix_bound_le_polynomial_bound 23 Q)
section
variable {D H H' : IsHypersurfacePresentation} {m Q : ℕ} {ρ : Fin D.n → transform_compatible m ℚ} {ψ a f : transform_compatible m ℚ} {φ : Matrix (Fin D.n) (Fin H.n) ℚ}
  {φ' : Matrix (Fin H.n) (Fin H'.n) ℚ} {Ψ h_loc_7724 : transform_compatible m (MvPolynomial (Fin m × Fin m) ℚ)}
variable (ρ ψ a f φ φ') in
abbrev norm_bound_polynomial_data := NondegenerateThetaFrame ψ a f (Algebra.adjoin ℚ (IndependentResidueFamily ρ a φ)) (Subalgebra.centralizer ℚ (IndependentResidueFamily ρ a (φ * φ'))) ![LinearMap.range (rho_sq_eq ρ),
  LinearMap.range (rho_sq_eq ρ ∘ₗ (φ * φ').mulVecLin)]
def norm_sq_mul_pow_le_sum_of_squares {X : Prop} {α : Type} {P : α → Prop} (_ : X → ∃ a, P a) := P
theorem theta_extension_of_series {y : complex_coordinate_condition D.n ℝ} (F : norm_bound_polynomial_data ρ ψ a f φ φ' h_loc_7724) (hΨ : norm_sq_mul_pow_le_sum_of_squares (fun U : EquivariantThetaMap ρ ψ a y (φ * φ') f => U.ext) Ψ) : norm_bound_polynomial_data ρ ψ a f φ φ' Ψ := by
  refine ⟨F.1, F.2, F.3, F.4, F.5, F.6, F.7, fun g g1 g2 lift_compatibility_of_intertwining level_subgroup_of_matrix_and_polynomial polynomial_bound_of_joint_filtration => ?_⟩
  have sk := F.fx.sk
  have definable_polynomial_system := F.eval_product_coeff_relation.2.2
  have cm : ∀ {H : IsHypersurfacePresentation} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {b}, b ∈ Subalgebra.centralizer ℚ (IndependentResidueFamily ρ a φ) ↔ com_124 b ∈ com_120 ρ a φ :=
    (forall₂_congr fun s _ => ⟨fun r => Commute.map r (up ℂ), Commute.of_map up_injective_2⟩).trans exi_121.symm
  obtain ⟨h1, h2, h3, h4, h5, abv_100⟩ := hΨ g _ rfl (sk.exists_universal_support_polynomial.2 g1) g2 (fun b r => (Submodule.span_le (p := LinearMap.eqLocus
    (LinearMap.mulRight ℂ g ∘ₗ LinearMap.mulLeftRight ℂ (com_124 f, com_124 f)) (LinearMap.mulLeft ℂ g ∘ₗ LinearMap.mulLeftRight ℂ (com_124 f, com_124 f)))).2
    (by
      rintro _ ⟨b, r, rfl⟩
      simpa only [map_mul] using! (lift_compatibility_of_intertwining _ (mul_mem (mul_mem definable_polynomial_system r) definable_polynomial_system) (by simp only [← mul_assoc, F.eval_product_coeff_relation.1, mul_assoc _ f f])).eq)
    (mem_span_centralizer_of_commute (exi_121.1 r))) level_subgroup_of_matrix_and_polynomial polynomial_bound_of_joint_filtration
  refine ⟨h1, h2, sk.exists_universal_support_polynomial.1 h3, fun b r => h4 _ (cm.1 r), Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩ <;> rintro _ ⟨x, rfl⟩
  · obtain ⟨x', r⟩ := h5 (com_124 1 *ᵥ fun i => x i)
    rw [eval_complexified_matrix_mul_vec, one_mulVec] at r
    exact ⟨_, sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨_, rho_single i⟩, rfl⟩), r⟩
  obtain ⟨x', r⟩ := abv_100 fun i => x i
  rw [eval_complexified_matrix_mul_vec] at r
  exact ⟨_, sum_lifted_coordinates_mem (ρ := ρ) (φ := φ * φ') (fun i => by exact Submodule.subset_span ⟨_, ⟨_, rfl⟩, rfl⟩) x', r⟩
theorem iterated_ideal_comparison (lin : matrix_submodule_condition_3) (g : PolynomialMethods.ContainsSpecialLinear_1 Q) (mQ : m ≤ Q) (theta_relation_value : D.n ≤ Q) (hQ : H.n ≤ Q) (hQ' : H'.n ≤ Q) (h_loc_11158 : ∀ k, IteratedIdealBounds Q (ρ k)) (uniform_bound_self_adjoint_integral_matrix : IteratedIdealBounds Q a)
    (h_mem_2181 : IteratedIdealBounds Q φ) (h_arg_652 : IteratedIdealBounds Q φ') (matrix_transform_bound_mono_1 : IteratedIdealBounds Q f) (h_loc_15993 : ∀ i j, PolynomialMethods.ZeroFreePolydisc Q (Ψ i j)) (F : norm_bound_polynomial_data ρ ψ a f φ φ' Ψ)
    (hS : B a = Algebra.adjoin ℚ (insert a (Set.range ρ))) : ∃ c ≤ PolynomialMatrix_4.E 22 Q, norm_sq_mul_pow_le_sum_of_squares (fun _ : True => exists_theta_frame_intertwiner F hS) c := by
  replace g : PolynomialMatrix_4.ContainsSpecialLinear_1 Q := g
  have z : ∀ {α β : Type} {x : Matrix α β ℚ}, IteratedIdealBounds Q x → bounded_field_representation 0 Q x := fun h i j => height_axioms_of_dependence_1 (h i j)
  have s : ∀ {H : IsHypersurfacePresentation} {φ : Matrix (Fin D.n) (Fin H.n) ℚ}, bounded_field_representation 1 Q φ → ∀ i, bounded_field_representation 4 Q (rho_sq_eq ρ (φ *ᵥ Pi.single i 1)) := fun h i => by
    rw [mulVec_single_one]
    exact (sum_mul_pow_eq_pow_mul_sum g theta_relation_value fun k => specializes_of_normalized_monomials g (PolynomialMethods.B.rational_matrix_bound.smul (h.rational_matrix_bound_base k i) ((z (h_loc_11158 k)).mono (l := 1)).rational_matrix_bound_base)).mono
  have dot_product_singleton_words : PolynomialMatrix_4.Le 1 Q (m * m) := .mul (.measure_singleton_eq_zero mQ) (.measure_singleton_eq_zero mQ)
  have eight_mul_sq_le_add_three_cube : m * m ≤ PolynomialMatrix_4.E 4 Q := PolynomialMatrix_4.up (PolynomialMatrix_4.valuation_comparison_of_relations g dot_product_singleton_words.mono)
  have le_one_sub_inv_mul : bounded_field_representation 4 Q a := (z uniform_bound_self_adjoint_integral_matrix).mono
  have e : IndependentResidueFamily ρ a (φ * φ') = Set.range fun o : Option (Fin H'.n) => o.elim a fun i => rho_sq_eq ρ ((φ * φ') *ᵥ Pi.single i 1) := by
    rw [Option.range_eq]; rfl
  rw [← PolynomialMatrix_4.exp_iterate_add 18 4]
  refine span_of_bounded_representations (g.E 4) eight_mul_sq_le_add_three_cube lin F hS (Set.forall_mem_insert.2 ⟨le_one_sub_inv_mul, Set.forall_mem_range.2 fun k => (z (h_loc_11158 k)).mono (l := 4)⟩)
    (Set.forall_mem_insert.2 ⟨le_one_sub_inv_mul, Set.forall_mem_range.2 (s (z h_mem_2181).mono)⟩) ?_ ((z matrix_transform_bound_mono_1).mono (l := 4)) fun i j k =>
      PolynomialMatrix_4.exists_alg_hom_of_relations 4 (height_axioms_of_dependence_1 ((h_loc_15993 i j).2 k)).2
  rw [e]
  exact fun x => centralizer_mem_span (g.E 4) eight_mul_sq_le_add_three_cube lin (PolynomialMatrix_4.up (PolynomialMatrix_4.valuation_comparison_of_relations g (PolynomialMatrix_4.Le.mono (j := 2) (.mul (by
    rw [Fintype.card_option, Fintype.card_fin]; exact .add (.measure_singleton_eq_zero hQ') .exists_exponential_counting_parameters) dot_product_singleton_words))))
    (by exact Option.forall.2 ⟨le_one_sub_inv_mul, s (mul_comp_group_hom g ((Fintype.card_fin _).trans_le hQ) (z h_mem_2181) (z h_arg_652))⟩)
end

set_option maxHeartbeats 1000000 in
theorem polynomial_condition_of_modular_positivity (lin : matrix_submodule_condition_3) (pos : signed_level_modular_matrix_condition) (ld : integral_differential_condition_3) : polynomial_degree_condition_36 := by
  rintro D₀ m₀ ρ₀ h_loc_16503 a₀ z₀ y₀ t₀ e₀ i H₀ φ₀ c₀ y' s₀ j H₁ φ₁ c₁ e₁ n Q g₀ h_loc_20795 mQ theta_relation_value h_loc_11158 uniform_bound_self_adjoint_integral_matrix h_mem_2181 h_arg_652 d₀ σ₀ cut σ₁ eval_product_coeff_relation hc ⟨U, matrix_transform_bound_mono_1, Ψ, h_loc_15993, hΨ⟩
  have p₀ := d₀.pair.1
  have U₀ := (antilinear_part_eq σ₀).comp (antilinear_part_eq σ₁)
  obtain ⟨y₁, -, hy₁⟩ := σ₁.prime_degree_bounds_map_cast_int_matrix.superset ⟨cut.exists_limit_polynomial_system.2.2.2, (cut.inv j).2.2.2⟩
  obtain ⟨⟨_, f⟩, hS, iso, fa⟩ := exists_map_of_commuting_action d₀ (pos _ _ _ _ _ _ _ _ _ d₀) (antilinear_part_eq σ₀) (σ₀.prime_degree_bounds_map_cast_int_matrix.subset ⟨y', cut.exists_limit_polynomial_system.2.2.2, rfl⟩).1 hc U
  replace f := theta_extension_of_series (y := y₀) f hΨ
  have h0 : H₀.n ≤ Q := σ₀.hom.2.1.ge.trans ((rank_le_height φ₀).trans theta_relation_value)
  obtain ⟨c, block_matrix_complexity_bound, c0, core⟩ := iterated_ideal_comparison lin g₀ mQ theta_relation_value h0 (σ₁.hom.2.1.ge.trans ((rank_le_height φ₁).trans h0)) h_loc_11158 uniform_bound_self_adjoint_integral_matrix h_mem_2181 h_arg_652 matrix_transform_bound_mono_1 h_loc_15993 f hS
  obtain ⟨_, _, ld⟩ := ld H₀ (s₀ j) H₁ φ₁ c₁ cut.exists_limit_polynomial_system.1 (cut.inv j).1 (cut.inv j).2.1 σ₁ n
  obtain ⟨adjoin_bound_of_polynomial_relation, h_arg_6740, hda, h_arg_14050⟩ : ∃ adjoin_bound_of_polynomial_relation : ℕ, 0 < adjoin_bound_of_polynomial_relation ∧ (∀ i : Fin m₀ × Fin m₀, ∃ z : ℤ, adjoin_bound_of_polynomial_relation • a₀ i.1 i.2 = z) ∧ adjoin_bound_of_polynomial_relation = Q.factorial :=
    ⟨_, Q.factorial_pos, fun i => exists_denominator_in_power (height_axioms_of_dependence_1 (uniform_bound_self_adjoint_integral_matrix _ _)).2, rfl⟩
  have finite_size_condition_1 := f.le.2.1
  have assemble_modular_levels : e₀ i ∈ Subalgebra.centralizer ℚ (IndependentResidueFamily ρ₀ a₀ (φ₀ * φ₁)) := Set.forall_mem_insert.2 ⟨(p₀.inv i).2.2.2.2.2.1,
    Set.forall_mem_range.2 fun k => ((p₀.inv i).2.2.2.2.2.2 _).1 (by rw [mulVec_mulVec, ← Matrix.mul_assoc, lie_embedding_left_fixed σ₀])⟩
  refine ⟨(c.factorial + adjoin_bound_of_polynomial_relation + 2 * (m₀ * n) + 2 + 2) * (n + 9) * 2 * c * 13, h_arg_14050 ▸ factorial_expression_le_growth g₀ block_matrix_complexity_bound h_loc_20795 mQ, ?_⟩
  clear g₀ block_matrix_complexity_bound h_arg_14050
  rintro D ι X t m ρ ψ a z e q₁ α l e' H φ ι' s l' hn eval_eq_zero_of_aeval_eq_zero_of_indep ex R ⟨infinite_place_bounds_1, hκ, hm⟩ ⟨h_loc_10923, h_arg_13466, -⟩ hl ⟨A, legendre_parameter, eA⟩ de σ h_diff_13 hφ h_loc_19123 ex' ⟨β, h_loc_5247, hβ⟩
  have p := R.pair.1
  have sk := exists_local_automorphic_expansion p
  obtain ⟨H', φ', ι'', σ', -, hφ', h_arg_11964, -⟩ := ld H ι' X (s j) X β l' σ.hom.1 (σ.hom.2.1.ge.trans ((rank_le_height φ).trans hn)) h_loc_19123
    (fun _ => ex' j) h_loc_5247 hβ
  have U' := (antilinear_part_eq σ).comp (antilinear_part_eq σ')
  obtain ⟨h, weierstrass_polynomial, A', lt_initial_scale, hh, isa_101⟩ := exists_finite_iterate_representatives p (antilinear_part_eq σ) _ h_loc_5247.2.1
  have residue_polynomial_1 := lift_mul_1 lt_initial_scale legendre_parameter
  have odd_box_size_mul_square : A * up ℝ (e i) * coefficient_bound_of_algebraic_independence ψ A = up ℝ e' := (congrArg (· * _) eA.symm).trans (by rw [mul_assoc, (linear_combination_intertwine p legendre_parameter).2.1, mul_one]; rfl)
  have cr := odd_box_size_mul_square ▸ trace_minimizer_condition p h_loc_10923 hl legendre_parameter
  have scale_growth_condition : A' * A * up ℝ (e i) * coefficient_bound_of_algebraic_independence ψ (A' * A) = up ℝ e' := by
    rw [sk.mul, mul_assoc A', mul_assoc A', ← mul_assoc _ (coefficient_bound_of_algebraic_independence ψ A), odd_box_size_mul_square, ← mul_assoc,
      ← (isa_101 _ fun v => (cr _).1 (by rw [mulVec_mulVec, ← matrix_transform_mul_1, lie_embedding_left_fixed σ])).eq, mul_assoc, (linear_combination_intertwine p lt_initial_scale).2.1, mul_one]
  generalize A' * A = P at residue_polynomial_1 scale_growth_condition
  obtain ⟨scaled_corrections_mem_valuation_subring, BinaryPolynomial_1, finite_place_chordal_distance_properties⟩ := linear_combination_intertwine p residue_polynomial_1
  obtain ⟨κ, dot_product_ad_eq, kronecker_mul_vec_apply_1⟩ : ∃ κ : transform_compatible m₀ ℚ →ₗ[ℚ] transform_compatible m ℚ, (∀ x, Commute a (κ x)) ∧ ∀ {x} (r : x ∈ B a₀), κ x = infinite_place_bounds_1 ⟨x, hS.le r⟩ := by
    obtain ⟨pr, r⟩ := (Algebra.adjoin ℚ (insert a₀ (Set.range ρ₀))).val.toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.2 Subtype.val_injective)
    exact ⟨infinite_place_bounds_1.toLinearMap ∘ₗ pr, fun x => (hκ _).1.symm, fun k => congrArg infinite_place_bounds_1 (LinearMap.congr_fun r ⟨_, hS.le k⟩)⟩
  have shifted_commutator_sandwich_eq_zero : κ 1 = 1 := (kronecker_mul_vec_apply_1 (one_mem _)).trans (map_one infinite_place_bounds_1)
  have km : ∀ {x y}, x ∈ B a₀ → y ∈ B a₀ → κ (x * y) = κ x * κ y := fun r s => by rw [kronecker_mul_vec_apply_1 r, kronecker_mul_vec_apply_1 s, kronecker_mul_vec_apply_1 (mul_mem r s), ← map_mul]; rfl
  have translated_coordinate_estimate : ∀ {x}, x ∈ B a₀ → κ (coefficient_bound_of_algebraic_independence h_loc_16503 x) = coefficient_bound_of_algebraic_independence ψ (κ x) := fun r => by
    rw [kronecker_mul_vec_apply_1 r, kronecker_mul_vec_apply_1 (f.fx.sk.adjoint_commutator_estimate f.fx.as r)]
    exact (sk.iff.2 ((hκ _).2.2.2.2.1 _ (f.fx.sk.iff.1 rfl))).symm
  have h_loc_18978 : ∀ v, κ (rho_sq_eq ρ₀ v) = rho_sq_eq ρ (ι *ᵥ v) := LinearMap.congr_fun (f := κ ∘ₗ rho_sq_eq ρ₀) (g := rho_sq_eq ρ ∘ₗ ι.mulVecLin)
    ((Pi.basisFun ℚ _).ext fun k => by
      simpa only [Pi.basisFun_apply, LinearMap.comp_apply, mulVecLin_apply, mulVec_single_one] using!
        (kronecker_mul_vec_apply_1 (representation_mem_of_pair p₀ _)).trans ((hκ _).2.2.1 k (rho_single k)))
  have integral_mem_local_ring : a₀ ∈ B a₀ := Commute.refl a₀
  obtain ⟨θ, hθ⟩ : ∃ θ : transform_compatible m₀ ℚ → transform_compatible m ℝ, ∀ x, P * up ℝ (κ x) * coefficient_bound_of_algebraic_independence ψ P = θ x := ⟨_, fun _ => rfl⟩
  have h_loc_17155 : ∀ v, θ (rho_sq_eq ρ₀ v) = real_linear_combination ρ (h *ᵥ exists_positive_trace_ratio (α * ι) *ᵥ cartier_operator_of_perfect_field v) := fun v => by
    rw [← hθ, h_loc_18978, up_real_rational_coordinates, finite_place_chordal_distance_properties, matrix_transform_mul_1, ← lifted_matrix_mul_vec, ← mulVec_mulVec, ← mulVec_mulVec]; rfl
  have h_exists_95 : ∀ {x y}, x ∈ B a₀ → y ∈ B a₀ → θ (x * y) = θ x * θ y := fun r s => by
    simp only [← hθ, km r s, map_mul, mul_assoc]; rw [← mul_assoc _ P, scaled_corrections_mem_valuation_subring, one_mul]
  have h_mem_467 : ∀ {x y}, x ∈ B a₀ → y ∈ B a₀ → Commute x y → Commute (θ x) (θ y) := fun r s k =>
    (h_exists_95 r s).symm.trans ((congrArg θ k).trans (h_exists_95 s r))
  have da' : coefficient_bound_of_algebraic_independence ψ (up ℝ a) = -up ℝ a := by rw [coefficient_map_upper_block, conjugation_eq_neg p, map_neg]
  have relation_witness_weight : Commute (up ℝ a) P := residue_polynomial_1.2.1.symm
  have h_loc_19579 : ∀ x, Commute (up ℝ a) (θ x) := fun x => hθ x ▸ (relation_witness_weight.mul_right ((dot_product_ad_eq x).map (up ℝ))).mul_right (sk.adjoint_commutator_estimate da' relation_witness_weight)
  have h_mem_1648 : ∀ {x}, x ∈ B a₀ → coefficient_bound_of_algebraic_independence h_loc_16503 x = x → coefficient_bound_of_algebraic_independence ψ (θ x) = θ x := fun r s => by
    rw [← hθ, sk.mul, sk.mul, sk.exists_continuous_polynomial_divided_difference, coefficient_map_upper_block, ← translated_coordinate_estimate r, s, ← mul_assoc]
  have h_loc_10717 : θ (e₀ i) = up ℝ e' := by rw [← hθ, kronecker_mul_vec_apply_1 (finite_size_condition_1 assemble_modular_levels), (hκ _).2.2.2.1 i rfl, scale_growth_condition]
  have eta_pos : ∀ v, h *ᵥ exists_positive_trace_ratio (α * ι) *ᵥ exists_positive_trace_ratio φ₀ *ᵥ v = exists_positive_trace_ratio φ *ᵥ exists_positive_trace_ratio (β * ι') *ᵥ v := fun v => by
    rw [aeval_preserves_congruence (show _ = exists_positive_trace_ratio φ * exists_positive_trace_ratio ι' by rw [← matrix_transform_mul_1, ← hφ, matrix_transform_mul_1]), aeval_preserves_congruence hh, matrix_transform_mul_1, ← mulVec_mulVec]; rfl
  have h_le_2666 : ∀ v, h *ᵥ exists_positive_trace_ratio (α * ι) *ᵥ exists_positive_trace_ratio (φ₀ * φ₁) *ᵥ v = exists_positive_trace_ratio (φ * φ') *ᵥ exists_positive_trace_ratio ι'' *ᵥ v := fun v => by
    rw [matrix_transform_mul_1 φ₀, ← mulVec_mulVec, eta_pos, aeval_preserves_congruence (show exists_positive_trace_ratio (β * ι') * _ = exists_positive_trace_ratio φ' * exists_positive_trace_ratio ι'' by rw [← matrix_transform_mul_1, ← hφ', matrix_transform_mul_1]), matrix_transform_mul_1, ← mulVec_mulVec]
  have algebraicity_of_galois_estimate : ∀ {G G'} {W : Submodule ℝ (transform_compatible m ℝ)}, Commute (up ℝ a) G → (∀ y ∈ W, up ℝ a * up ℝ a * y ∈ W) →
      ∀ y ∈ W.comap (LinearMap.mulLeftRight ℝ (G, G')), up ℝ a * up ℝ a * y ∈ W.comap (LinearMap.mulLeftRight ℝ (G, G')) :=
    fun r k y s => by simpa only [Submodule.mem_comap, LinearMap.mulLeftRight_apply, ← mul_assoc, (r.mul_left r).eq] using k _ s
  have ad_mem_of_mem_span : ∀ {x}, Commute (up ℝ a) x → ∀ y ∈ (minor_function_space x).toSubmodule, up ℝ a * up ℝ a * y ∈ (minor_function_space x).toSubmodule :=
    fun r y s => (r.symm.mul_right r.symm).mul_right s
  have exists_transcendence_basis_of_valuations : ∀ W : Submodule ℝ (transform_compatible m ℝ), (∀ y ∈ W, up ℝ a * up ℝ a * y ∈ W) → (∀ x, θ (rho_sq_eq ρ₀ x) ∈ W) → ∀ v, real_linear_combination ρ v ∈ W := fun W k r v => by
    have := mul_vec_mem_of_embedding p (identity_matrix_embedding R.cut.1) eval_eq_zero_of_aeval_eq_zero_of_indep (algebraicity_of_galois_estimate (G' := coefficient_bound_of_algebraic_independence ψ P) relation_witness_weight k) (fun x => by
      simpa only [trace_ratio_one, one_mulVec, ← hθ, h_loc_18978, up_real_rational_coordinates, lifted_matrix_mul_vec] using! r x) ((h * bifiltration_and_deriv_compatibility_of_over α)⁻¹ *ᵥ v)
    rwa [Submodule.mem_comap, LinearMap.mulLeftRight_apply, finite_place_chordal_distance_properties, trace_ratio_one, one_mulVec, mulVec_mulVec,
      mul_nonsing_inv _ (finite_family_of_mem_centralizer (bounded_centralizer_mul_mem weierstrass_polynomial h_arg_13466)).1.1, one_mulVec] at this
  have zero_free_polydisc_estimate : ∀ W : Submodule ℝ (transform_compatible m ℝ), (∀ y ∈ W, up ℝ a * up ℝ a * y ∈ W) → (∀ x, θ (rho_sq_eq ρ₀ ((φ₀ * φ₁) *ᵥ x)) ∈ W) →
      ∀ v, real_linear_combination ρ (exists_positive_trace_ratio (φ * φ') *ᵥ v) ∈ W := fun W k r => mul_vec_mem_of_embedding p U' h_arg_11964 k fun x => by simpa only [h_loc_17155, ← lifted_matrix_mul_vec, h_le_2666] using r x
  obtain ⟨r1, evr_100, map_zeta_ratio_inv_action⟩ := derivation_eq_on_transcendence_basis R.den.2.1
  obtain ⟨r2, blm_100, determinant_product_equations_of_fintype⟩ := derivation_eq_on_transcendence_basis R.den.2.2.1
  obtain ⟨add_le_mul_add_div, def_100, unit_equation_ratio_height_le⟩ := derivation_eq_on_transcendence_basis de
  choose mul_pow_add_sq_le par_102 four_tuple_coordinates using fun k => derivation_eq_on_transcendence_basis (R.den.1 k)
  obtain ⟨polynomial_comparison, auxiliary_height_bound, h_loc_6351⟩ := derivation_eq_on_transcendence_basis ((hκ ⟨_, hS.le (nsmul_mem integral_mem_local_ring adjoin_bound_of_polynomial_relation)⟩).2.1 ⟨1, one_pos, le_rfl, fun i j => (hda (i, j)).elim fun w r =>
    (congrArg Rat.den r).dvd⟩)
  obtain ⟨diff_integral_of_matrix_bounds, polynomial_matrix_data_1, h_le_5733⟩ := derivation_eq_on_transcendence_basis eval_eq_zero_of_aeval_eq_zero_of_indep.1
  obtain ⟨differential_comparison, ideal_polynomial_data, h_loc_19342⟩ := derivation_eq_on_transcendence_basis (det_den_mul_1 h_diff_13 (det_den_mul_1 h_loc_5247.2.2 h_loc_19123.1))
  have exi_136 : m ≤ m₀ * n := (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun z => d₀.cut.exists_limit_polynomial_system.1.1 (funext fun i =>
    (Fin.cast z i).elim0))).trans (hm.trans_le (Nat.mul_le_mul_left _ hn))
  have hlo_149 : 0 < (scaled_mul_mem_filtration D.L ℤ).det.natAbs ∧ (scaled_mul_mem_filtration D.L ℤ).det.natAbs ≤ X := ⟨Int.natAbs_pos.2 fun z => killing_det_ne_zero (R := ℚ) D.mem (by
    rw [triple_iterate_le_of_ack_bound, ← Int.cast_det, z, Int.cast_zero]), by have := R.cut.2.2.1; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this⟩
  obtain ⟨q, q0, bracket_quadratic_form_le, exists_monic_division_degree_bound⟩ := matrix_submodule_rank_bound hn exi_136 c.factorial_pos h_arg_6740 evr_100 blm_100 def_100 par_102 auxiliary_height_bound polynomial_matrix_data_1 ideal_polynomial_data hlo_149
  have local_congruence_of_intertwining : ∀ {x : transform_compatible m ℝ} {r k}, k ≠ 0 → r • x ∈ Λ m → r ^ k • x ∈ Λ m := fun {x r k} com_109 w => by
    simpa only [smul_smul, ← pow_succ, Nat.sub_one_add_one com_109] using nsmul_mem w (r ^ (k - 1))
  have dq := fun k => homogeneous_frobenius_lift (four_tuple_coordinates k q (exists_monic_division_degree_bound (.inl k)))
  have derivative_transformed_section : ∀ x ∈ Λ m, q ^ 2 • coefficient_bound_of_algebraic_independence ψ x ∈ Λ m := fun x w => by
    simpa only [valuation_control_of_series_evaluation, smul_mul_assoc, mul_smul_comm, smul_smul, sq] using
      mul_mem (mul_mem (homogeneous_frobenius_lift (determinant_product_equations_of_fintype q (exists_monic_division_degree_bound (.inr 1)))) (lam w).2.2.1) (homogeneous_frobenius_lift (map_zeta_ratio_inv_action q (exists_monic_division_degree_bound (.inr 0))))
  have dA : q ^ 2 • up ℝ (κ a₀) ∈ Λ m := local_congruence_of_intertwining two_ne_zero (by
    obtain ⟨w, r⟩ : adjoin_bound_of_polynomial_relation * polynomial_comparison ∣ q := exists_monic_division_degree_bound (.inr 3)
    have := homogeneous_frobenius_lift (h_loc_6351 _ (dvd_mul_right polynomial_comparison w))
    rwa [← kronecker_mul_vec_apply_1 (nsmul_mem integral_mem_local_ring adjoin_bound_of_polynomial_relation), map_nsmul, map_nsmul, smul_smul, mul_comm, ← mul_assoc, ← r] at this)
  have lq : 2 * X + 2 * m + 1 ≤ q := Nat.le_of_dvd q0 (exists_monic_division_degree_bound (.inr 7))
  have exists_square_decomposition_of_quartic := Nat.le_self_pow two_ne_zero q
  obtain ⟨h_arg_6487, core⟩ := core m ψ a κ P (q ^ 2) θ ⟨⟨sk, conjugation_eq_neg p, R.pair.2.1⟩, shifted_commutator_sandwich_eq_zero, km, translated_coordinate_estimate, dot_product_ad_eq, fun x r w => mem_adjoin_of_commutes R.congruent_up_to_unit_transfer r.symm
    (exists_transcendence_basis_of_valuations _ (ad_mem_of_mem_span r) fun v => hθ _ ▸ (w _ (representation_mem_of_pair p₀ v)).symm), fun x r => exists_bounded_conjugate_fields p.cm.2.2.2.1 (R.congruent_up_to_unit_transfer x (Commute.of_map up_injective_2 (commute_of_mem_adjoin rfl r).symm)
      fun k => Commute.of_map up_injective_2 (commute_of_mem_adjoin (Commute.map (p.lie k k).2.2.symm (up ℝ)) r).symm), ⟨scaled_corrections_mem_valuation_subring, relation_witness_weight⟩, pow_pos q0 2, by omega, derivative_transformed_section,
    Set.forall_mem_insert.2 ⟨dA, Set.forall_mem_range.2 fun k => by rw [← rho_single (ρ := ρ₀), h_loc_18978]; exact projective_line_zero_count dq (h_le_5733 q (exists_monic_division_degree_bound (.inr 4))) k⟩,
    Set.forall_mem_insert.2 ⟨by
      rwa [(Algebra.commute_of_mem_adjoin_singleton_of_commute (R := ℚ) (c := up ℝ (κ a₀)) (by
        simpa [← AlgHom.map_adjoin_singleton] using ⟨_, kronecker_mul_vec_apply_1 integral_mem_local_ring ▸ ((hκ _).2.2.2.2.2 rfl).1, rfl⟩) relation_witness_weight.symm).eq, mul_assoc, BinaryPolynomial_1, mul_one],
      Set.forall_mem_range.2 fun k => by
        rw [hθ, h_loc_17155, ← lifted_matrix_mul_vec, eta_pos, lifted_matrix_mul_vec, lifted_matrix_mul_vec, mulVec_mulVec, ← up_real_rational_coordinates]; exact projective_line_zero_count dq (h_loc_19342 q (exists_monic_division_degree_bound (.inr 5))) k⟩⟩
    ((exists_monic_division_degree_bound (.inr 8)).pow two_ne_zero) hθ
  have exi_119 := Nat.le_self_pow c0.ne' (q ^ 2)
  refine ⟨((q ^ 2) ^ c) ^ 13, pow_pos (pow_pos (pow_pos q0 2) c) 13, ?_, ?_⟩
  · rw [pow_mul, pow_mul, pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.pow_le_pow_left bracket_quadratic_form_le 2) c) 13
  replace derivative_transformed_section := fun x w => local_congruence_of_intertwining c0.ne' (derivative_transformed_section x w)
  replace dq := fun k => local_congruence_of_intertwining c0.ne' (local_congruence_of_intertwining two_ne_zero (dq k))
  have deriv_adjoint_exponential := local_congruence_of_intertwining c0.ne' (local_congruence_of_intertwining two_ne_zero (homogeneous_frobenius_lift (unit_equation_ratio_height_le q (exists_monic_division_degree_bound (.inr 2)))))
  have scaled_product_le : (scaled_mul_mem_filtration D.L ℤ).det ∣ ((q ^ 2) ^ c : ℕ) := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (((exists_monic_division_degree_bound (.inr 6)).pow two_ne_zero).pow c0.ne'))
  generalize (q ^ 2) ^ c = Q at *
  obtain ⟨e1, e2, definable_polynomial_system⟩ := f.eval_product_coeff_relation
  obtain ⟨F, hF⟩ : ∃ F, up ℝ F = θ e₁ := (lam h_arg_6487).2.2.2.elim fun w r => ⟨(Q : ℚ)⁻¹ • w, by
    rw [map_smul, r, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (Nat.cast_ne_zero.2 (by omega))]⟩
  have h_loc_22668 : ∀ b ∈ Subalgebra.centralizer ℚ (IndependentResidueFamily ρ₀ a₀ (φ₀ * φ₁)), ∀ v, Commute (θ b) (real_linear_combination ρ (exists_positive_trace_ratio (φ * φ') *ᵥ v)) := fun b r =>
    zero_free_polydisc_estimate _ (ad_mem_of_mem_span (h_loc_19579 b)) fun x => h_mem_467 (finite_size_condition_1 r) (representation_mem_of_pair p₀ _) (centralizer_commute_image r x)
  have nz : real_linear_combination ρ (exists_positive_trace_ratio (φ * φ') *ᵥ cartier_operator_of_perfect_field (ι'' *ᵥ 1)) * up ℝ F ≠ 0 := fun r => σ₁.hom.1.1 (funext fun k => by
    haveI : Nontrivial (transform_compatible m ℚ) := ⟨⟨_, _, R.pair.2.1⟩⟩
    rw [← lifted_matrix_mul_vec, ← h_le_2666, lifted_matrix_mul_vec, ← h_loc_17155, hF, ← h_exists_95 (representation_mem_of_pair p₀ _) (finite_size_condition_1 definable_polynomial_system), ← hθ, (IsUnit.of_mul_eq_one _ scaled_corrections_mem_valuation_subring).mul_left_eq_zero,
      (IsUnit.of_mul_eq_one _ BinaryPolynomial_1).mul_right_eq_zero, map_eq_zero_iff _ up_injective_2] at r
    exact (one_ne_zero (congrFun (fa _ (eq_zero_of_representation_eq_zero f.fx shifted_commutator_sandwich_eq_zero km (mul_mem (representation_mem_of_pair p₀ _) (finite_size_condition_1 definable_polynomial_system)) r)) k)).elim)
  have components_eq_zero_of_eventually_vanish := hF ▸ linear_combination_kernel_trivial p U' (hF ▸ h_loc_22668 _ definable_polynomial_system) nz
  have inj : Function.Injective (real_linear_combination ρ) := (injective_iff_map_eq_zero _).2 fun v r => linear_combination_kernel_trivial p (identity_matrix_embedding R.cut.1) (f := 1)
    (fun _ => by simp) (x := (φ * φ') *ᵥ ι'' *ᵥ 1) (by simpa only [trace_ratio_one, one_mulVec, map_one, mul_one, lifted_matrix_mul_vec] using left_ne_zero_of_mul nz)
    v (by simp [trace_ratio_one, r])
  have lift_coordinate_factor : h *ᵥ exists_positive_trace_ratio (α * ι) *ᵥ (exists_positive_trace_ratio φ₀ *ᵥ c₁ + c₀) = exists_positive_trace_ratio φ *ᵥ aeval_eq_zero_iff_of_prime_relation (β * ι') c₁ + aeval_eq_zero_iff_of_prime_relation (α * ι) c₀ := by
    rw [mulVec_add, mulVec_add, eta_pos]
    refine congrArg _ (inj ?_)
    rw [← (linear_combination_intertwine p lt_initial_scale).2.2, ← show _ = A' * real_linear_combination ρ (exists_positive_trace_ratio _ *ᵥ _) from isa_101 _ (linear_combination_intertwines p (antilinear_part_eq σ)), mul_assoc, (linear_combination_intertwine p lt_initial_scale).2.1, mul_one]; rfl
  have fraction_field_evaluation : ∀ {S v y}, (∀ b ∈ S, Commute (up ℝ b) (real_linear_combination ρ₀ v)) → (∀ x, (∀ b ∈ S, Commute b (rho_sq_eq ρ₀ x)) → Commute y (θ (rho_sq_eq ρ₀ x))) →
      Commute y (real_linear_combination ρ (h *ᵥ exists_positive_trace_ratio (α * ι) *ᵥ v)) := fun r k => mem_of_contains_commuting_generators r (W := (minor_function_space _).toSubmodule.comap
    (real_linear_combination ρ ∘ₗ h.mulVecLin ∘ₗ (exists_positive_trace_ratio (α * ι)).mulVecLin)) fun x w => (h_loc_17155 x ▸ k x w :)
  have hA : (fun x => aeval_eq_zero_iff_of_prime_relation φ x + aeval_eq_zero_iff_of_prime_relation (α * ι) c₀) '' W.ThetaLevelHypotheses H (bifiltration_and_deriv_compatibility_of_over l') = (exists_positive_trace_ratio (φ * φ') *ᵥ · + (exists_positive_trace_ratio φ *ᵥ aeval_eq_zero_iff_of_prime_relation (β * ι') c₁ + aeval_eq_zero_iff_of_prime_relation (α * ι) c₀)) '' H'.X := by
    rw [← σ'.prime_degree_bounds_map_cast_int_matrix, Set.image_image]
    exact Set.image_congr fun x _ => by rw [matrix_transform_mul_1, ← mulVec_mulVec, ← add_assoc, ← mulVec_add]; rfl
  have fx := hA.superset.trans ((Set.image_mono (Set.sep_subset _ _)).trans σ.prime_degree_bounds_map_cast_int_matrix.subset)
  rw [hA]
  generalize exists_positive_trace_ratio φ *ᵥ aeval_eq_zero_iff_of_prime_relation (β * ι') c₁ + aeval_eq_zero_iff_of_prime_relation (α * ι) c₀ = c' at *
  have local_section_transform : ∀ b ∈ Subalgebra.centralizer ℚ (IndependentResidueFamily ρ₀ a₀ (φ₀ * φ₁)), e₁ * b * e₁ = b → ∀ w, Commute (real_coordinate_matrix_1 ρ z (exists_positive_trace_ratio (φ * φ') *ᵥ w + c')) (θ b) :=
    fun b r k w => (commute_real_coordinate_matrix p (h_loc_19579 b).symm (by
      have := fraction_field_evaluation (S := {b}) (by rintro _ rfl; exact iso _ r k) fun x w => h_mem_467 (finite_size_condition_1 r) (representation_mem_of_pair p₀ _) (w b rfl)
      rw [← hy₁, show exists_positive_trace_ratio φ₀ *ᵥ _ + c₀ = exists_positive_trace_ratio (φ₀ * φ₁) *ᵥ y₁ + (exists_positive_trace_ratio φ₀ *ᵥ c₁ + c₀) by
        rw [matrix_transform_mul_1, ← mulVec_mulVec, ← add_assoc, ← mulVec_add]; rfl, mulVec_add, mulVec_add, h_le_2666, lift_coordinate_factor] at this
      simpa only [← map_add, mulVec_sub, ← add_assoc, sub_add_cancel] using! (h_loc_22668 b r (w - exists_positive_trace_ratio ι'' *ᵥ y₁)).add_right this)).symm
  rintro N g₀ _ is_compatible_lie_extension rfl _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ cg g1 g2 lift_compatibility_of_intertwining
  choose w hw using cg
  have eg : up ℝ (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le g₀) = 1 + (Q ^ 13 * N) • (Int.castRingHom ℝ).mapMatrix (of w) := by
    rw [← map_nsmul, ← map_one (Int.castRingHom ℝ).mapMatrix, ← map_add, ← sub_eq_iff_eq_add'.1 (Matrix.ext fun i j =>
      (hw i j).trans (nsmul_eq_mul _ _).symm : g₀ - 1 = (Q ^ 13 * N) • of w)]
    exact Matrix.ext fun _ _ => Rat.cast_intCast _
  have h_mem_1989 : (Int.castRingHom ℝ).mapMatrix (of w) ∈ Λ m := ⟨_, rfl⟩
  replace g1 := sk.exists_universal_support_polynomial.1 (show (up ℝ (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le g₀))ᵀ * _ * _ = _ by simpa only [map_mul, lift_transpose_1] using congrArg (up ℝ) g1)
  replace g2 := congrArg (up ℝ) g2
  rw [map_mul, map_sub, map_one] at g2
  change up ℝ _ * (_ * up ℝ _) = _ * up ℝ _ * up ℝ _ at lift_compatibility_of_intertwining
  change ∃ γ ∈ _, _ ∧ _ ∧ _ ∧ ∀ y, exists_positive_trace_ratio l *ᵥ y = y → up ℝ _ * (_ * up ℝ _) = _ * up ℝ _ * up ℝ _
  generalize up ℝ (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le g₀) = g, (Int.castRingHom ℝ).mapMatrix (of w) = w, up ℝ e' = E at *
  subst h_loc_10717
  have zero_free_polydisc_iff_ring_bifiltration := zero_free_polydisc_iff_ring_bifiltration p (algebraic_coordinates_of_mem p R.cut.2.1 R.pair.2.2 (fx ⟨x, hx, rfl⟩).1)
  have d0 := f.fx.sk.iff.2 (p₀.inv i).2.2.2.2.1
  have decode_assignment := (h_exists_95 (finite_size_condition_1 assemble_modular_levels) (finite_size_condition_1 assemble_modular_levels)).symm.trans (congrArg θ (p₀.inv i).2.2.2.1)
  have E2 := h_mem_1648 (finite_size_condition_1 assemble_modular_levels) d0
  have constraint_indicator_product := (h_exists_95 (finite_size_condition_1 definable_polynomial_system) (finite_size_condition_1 definable_polynomial_system)).symm.trans (congrArg θ e1)
  have joint_observable_filtration := h_mem_1648 (finite_size_condition_1 definable_polynomial_system) e2
  have MatrixExpression := (h_exists_95 (finite_size_condition_1 definable_polynomial_system) (finite_size_condition_1 assemble_modular_levels)).symm.trans (congrArg θ eval_product_coeff_relation)
  have estimate_le_of_index_le : θ (e₀ i) * θ e₁ = θ e₁ := by simpa only [sk.mul, E2, joint_observable_filtration] using congrArg (coefficient_bound_of_algebraic_independence ψ) MatrixExpression
  have h_loc_12287 : ∀ {y}, y ∈ H'.X → Commute (real_coordinate_matrix_1 ρ z (exists_positive_trace_ratio (φ * φ') *ᵥ y + c')) (θ (e₀ i)) := fun r =>
    (commute_real_coordinate_matrix p (h_loc_19579 _).symm ((cr _).1 (fx ⟨_, r, rfl⟩).2)).symm
  have MatrixParameterBounds : ∀ y, Commute (real_coordinate_matrix_1 ρ z y) (up ℝ a) := fun y => (commute_real_coordinate_matrix p (Commute.refl _) (commute_of_representation p y).symm).symm
  have period_pairing_condition_1 := local_section_transform _ definable_polynomial_system (by rw [e1, e1])
  have pol_113 := valuation_matrix_approximation sk g1 g2 E2 (h_loc_12287 hx) lift_compatibility_of_intertwining MatrixExpression estimate_le_of_index_le (period_pairing_condition_1 x') zero_free_polydisc_iff_ring_bifiltration (period_pairing_condition_1 x) is_compatible_lie_extension derivative_transformed_section eg h_mem_1989 h_arg_6487 (by
    have l := trace_comparison_after_multiplication sk zero_free_polydisc_iff_ring_bifiltration constraint_indicator_product joint_observable_filtration (.one_right _) (period_pairing_condition_1 x) (.one_left _)
    simp only [one_mul, sk.tendsto_of_flat_valuation_transfer, trace_one, Fintype.card_fin] at l
    exact (mul_le_mul_of_nonneg_left l two_pos.le).trans_lt (by exact_mod_cast (by omega : 2 * m < Q)))
  have ga := valuation_matrix_approximation sk g1 g2 E2 (h_loc_12287 hx) lift_compatibility_of_intertwining (k := up ℝ a * θ (e₀ i)) (by rw [mul_assoc, decode_assignment]) (by rw [← mul_assoc, ← (h_loc_19579 _).eq, mul_assoc, decode_assignment])
    ((MatrixParameterBounds _).mul_right (h_loc_12287 hx')) zero_free_polydisc_iff_ring_bifiltration ((MatrixParameterBounds _).mul_right (h_loc_12287 hx)) is_compatible_lie_extension derivative_transformed_section eg h_mem_1989 (by
      obtain ⟨r, k, w⟩ := derivation_eq_on_transcendence_basis R.den.2.2.2.1
      simpa only [one_smul, mul_smul_comm] using mul_mem (homogeneous_frobenius_lift (w 1 (le_antisymm k.2 k.1).dvd)) deriv_adjoint_exponential) (by
      have l := trace_comparison_after_multiplication sk zero_free_polydisc_iff_ring_bifiltration decode_assignment E2 (MatrixParameterBounds _) (h_loc_12287 hx) (h_loc_19579 _)
      rw [da', neg_mul, ← map_mul, trace_neg, trace_up, ← map_neg] at l
      exact (mul_le_mul_of_nonneg_left (l.trans (Rat.cast_le.2 R.den.2.2.2.2.1)) two_pos.le).trans_lt
        (by exact_mod_cast (by omega : 2 * X < Q)))
  have localize_at_element : Commute (up ℝ a) w := eq_of_nsmul_eq_of_pos (mul_pos (pow_pos (by omega : 0 < Q) 13) is_compatible_lie_extension) (by
    have : up ℝ a * g = g * up ℝ a := by
      linear_combination (norm := noncomm_ring) ga.eq + up ℝ a * g2 + up ℝ a * pow_mul_pow_mem sk g1 g2 E2 - g2 * up ℝ a + (g - 1) * (h_loc_19579 (e₀ i)).eq
    simpa only [eg, mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, add_right_inj] using this)
  have h_loc_10867 : coefficient_bound_of_algebraic_independence ψ g * θ e₁ = θ e₁ * coefficient_bound_of_algebraic_independence ψ g := by simpa only [sk.mul, joint_observable_filtration] using congrArg (coefficient_bound_of_algebraic_independence ψ) pol_113.eq
  have matrix_eq_zero_of_commute : coefficient_bound_of_algebraic_independence ψ (1 - θ e₁ + g * θ e₁) = 1 - θ e₁ + θ e₁ * coefficient_bound_of_algebraic_independence ψ g := by rw [map_add, map_sub, sk.tendsto_of_flat_valuation_transfer, sk.mul, joint_observable_filtration]
  obtain ⟨G, v, wed_100, h_loc_16674, extend_with_witnesses, aG, G2, assemble_complex_blocks, level_subgroup⟩ := core (Q ^ 4 * N) _ (1 - θ e₁ + g * θ e₁) (w * Q • θ e₁) zero_free_polydisc_iff_ring_bifiltration (MatrixParameterBounds _).symm
    (mul_pos (pow_pos (by omega) 4) is_compatible_lie_extension) (by
      simp only [eg, add_mul, one_mul, smul_mul_assoc, mul_smul_comm]; module) (mul_mem h_mem_1989 h_arg_6487) (localize_at_element.mul_right ((h_loc_19579 _).smul_right Q)) (by
      rw [matrix_eq_zero_of_commute]
      linear_combination (norm := noncomm_ring) constraint_indicator_product + constraint_indicator_product - pol_113.eq * θ e₁ - g * constraint_indicator_product - θ e₁ * h_loc_10867 - constraint_indicator_product * coefficient_bound_of_algebraic_independence ψ g + θ e₁ * g1 * θ e₁)
    (by linear_combination (norm := noncomm_ring) constraint_indicator_product - g * constraint_indicator_product) fun b r k => ⟨local_section_transform b r k x, by
      have u1 : θ e₁ * θ b = θ b := (h_exists_95 (finite_size_condition_1 definable_polynomial_system) (finite_size_condition_1 r)).symm.trans (congrArg θ (by rw [← k, ← mul_assoc, ← mul_assoc, e1]))
      have mem_subfield_of_algebraic_sequence : θ b * θ e₁ = θ b := (h_exists_95 (finite_size_condition_1 r) (finite_size_condition_1 definable_polynomial_system)).symm.trans (congrArg θ (by rw [← k, mul_assoc, e1]))
      rw [matrix_eq_zero_of_commute, ← h_loc_10867, ← pol_113.eq, add_mul, sub_mul, one_mul, mul_assoc _ _ (θ b), u1, sub_self, zero_add, mul_assoc, mul_add, mul_sub,
        ← mul_assoc _ _ g, mem_subfield_of_algebraic_sequence, mul_one, sub_self, zero_add, ← mul_assoc]
      exact eval_complexity_bound sk g1 g2 E2 (h_loc_12287 hx) lift_compatibility_of_intertwining (by rw [← mem_subfield_of_algebraic_sequence, mul_assoc, MatrixExpression]) (by rw [← u1, ← mul_assoc, estimate_le_of_index_le]) (local_section_transform b r k x')⟩
  have tendsto_inv_pow_at_top_zero := mem_adjoin_iff_exists_preimage p (identity_matrix_embedding R.cut.1)
  simp only [trace_ratio_one, mulVecLin_one, LinearMap.comp_id] at tendsto_inv_pow_at_top_zero
  obtain rfl : l = α * t i * α⁻¹ := by rw [← hl, mul_assoc, ordered_iso_mul_inv h_loc_10923, mul_one]
  refine (valuation_specialization p U' inj is_compatible_lie_extension (by omega) dq scaled_product_le derivative_transformed_section (hom_intertwines_ad (ordered_family_iso_mul_1 (ordered_family_iso_mul_1 h_loc_10923 (p.inv i).1) (ordered_family_iso_inv h_loc_10923)).2.2) (by
    rw [← matrix_transform_mul_1, ← mul_assoc, ← mul_assoc, hl, mul_assoc α, (p.inv i).2.1, mul_one, ordered_iso_mul_inv h_loc_10923, trace_ratio_one]) cr (h_loc_19579 _).symm decode_assignment E2 deriv_adjoint_exponential estimate_le_of_index_le components_eq_zero_of_eventually_vanish
    ⟨hx, fx ⟨_, hx, rfl⟩⟩ ⟨hx', fx ⟨_, hx', rfl⟩⟩ zero_free_polydisc_iff_ring_bifiltration (period_pairing_condition_1 x) eg h_mem_1989 g1 g2 lift_compatibility_of_intertwining pol_113 h_loc_16674 wed_100 extend_with_witnesses aG (by
      linear_combination (norm := noncomm_ring) G2 + (g - 1) * constraint_indicator_product) (assemble_complex_blocks _ definable_polynomial_system) (assemble_complex_blocks _ assemble_modular_levels) (lift_coordinate_factor ▸ fraction_field_evaluation (S := IndependentResidueFamily ρ₀ a₀ (φ₀ * φ₁))
      (Set.forall_mem_insert.2 ⟨(commute_of_representation p₀ _).symm, Set.forall_mem_range.2 fun k => by rw [up_real_rational_coordinates, ← lifted_matrix_mul_vec]; exact (linear_combination_intertwines p₀ U₀ _).symm⟩)
      fun x r => (assemble_complex_blocks _ r).symm) (exists_transcendence_basis_of_valuations _ (algebraicity_of_galois_estimate aG tendsto_inv_pow_at_top_zero) fun x => level_subgroup 0 _ tendsto_inv_pow_at_top_zero ?_ _ ⟨x, rfl⟩)
    (zero_free_polydisc_estimate _ (algebraicity_of_galois_estimate aG (mem_adjoin_iff_exists_preimage p U')) fun x => level_subgroup 1 _ (mem_adjoin_iff_exists_preimage p U') ?_ _ ⟨x, rfl⟩)).imp fun γ r => ⟨r.1, up_injective_2 (K := ℝ) ?_, r.2.2⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, (h_loc_17155 x).symm⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨exists_positive_trace_ratio ι'' *ᵥ cartier_operator_of_perfect_field x, ((h_loc_17155 _).trans (congrArg _ ((congrArg (h *ᵥ _ *ᵥ ·) (lifted_matrix_mul_vec _ x).symm).trans (h_le_2666 _)))).symm⟩
  rw [map_mul, map_mul _ _ (pairing_condition_of_abs_det_le γ), show up ℝ (pairing_condition_of_abs_det_le γ) = exists_congruent_lift_of_small_coordinates ℝ γ from Matrix.ext fun _ _ => Rat.cast_intCast _]
  exact r.2.1

end finite_scale_index.PolynomialMatrixIntegrals
