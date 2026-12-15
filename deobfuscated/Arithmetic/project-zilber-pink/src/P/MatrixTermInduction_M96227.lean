import P.RelationWitnessCompatible_M79764
import P.NormSqMulPowLeSumOfSquares_M31836

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PolynomialMethods.B.CoordinateMatrix
open Matrix Finset Sym_100 Sym_100.B Sym_100.FiniteSymplecticGroups
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation GermExpressionBound Lie power_series_order_ideal HomogeneousDerivationPolynomial exists_uniform_specialization_bounds exi_130 toR exists_derivation_over_algebraic_extension SmallRangeSequence coefficientNorm_1 nondegenerate_matrix_conditions period_coordinate_list exponential_coordinate_list lie_trace_nondegeneracy small_range_lie_subspace_laws continuous_polynomial_condition_36 lie_subspace_compatible congruent_at_prime subalgebra_compatibility cont_diff_at_complex_linear_apply Med_100)
open differential_continuity_condition (NormalizedWeightCoordinates graph_coordinates)
open differential_continuity_condition.quantitative_matrix_descent_criterion (mul_bound_of_integral_bounds representation_inv_mul congruent_one_conjugate congruent_one_inv)
open PolynomialMatrix_4 (ContainsSpecialLinear_1 E Le con_101 up exists_alg_hom_of_relations)
open finite_scale_index (IntegralLieBracket homogeneous_system_of_integral_extension ConjugatePeriodLattice)
open scoped Nat
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m N B M : ℕ}
theorem representation_height_bound (exi_119 : period_coordinate_list) (lin : intermediate_field_elimination_condition_1) {L : IntegralLieBracket n} {J₀ : Fin n → ℝ} {c : SeparatingFormFamily L J₀ g m} (h₀ : J₀ ∈ homogeneous_system_of_integral_extension L) {R : ℕ} (b : ContainsSpecialLinear_1 R)
    (s1 : (g + g) * (g + g) ≤ R) (s2 : n + m ≤ R) (h1 : ∀ i a b, HeightAxioms R (c.ρ i a b)) (h2 : ∀ i a b, HeightAxioms R (c.z i a b)) {a : GermExpressionBound g}
    (z : a ∈ vanishes_on_lifts c.transfer_derivation_bounds) (h : congruent_at_prime (M * ((E 1 R)! * R !)) a.1 1) :
    ∃ X : Matrix (Fin n) (Fin n) ℤ, ConjugatePeriodLattice M X 1 ∧ CanonicalAnticommutationRelations c a (X.map (Int.cast : ℤ → ℝ)) := by
  obtain ⟨A, hA⟩ : ∃ A : Matrix (power_series_order_ideal g × power_series_order_ideal g) (Fin n ⊕ Fin m) ℚ, A = of fun p k => k.elim c.ρ c.z p.1 p.2 := ⟨_, rfl⟩
  obtain ⟨G, g1, g2⟩ := lin _ _ R A b (by simpa using s1) (by simpa using s2) fun p k => by
    subst hA; cases k; exacts [h1 _ _ _, h2 _ _ _]
  have measure_estimate_of_continuous_graph : ∀ u p, (A *ᵥ u) p = (real_linear_combination ℚ c (u ∘ .inl) + residue_subspace_element ℚ c (u ∘ .inr)) p.1 p.2 := fun u p => by
    simp [hA, mulVec, dotProduct, coordinate_map_eq_sum, residue_element_eq_sum, Matrix.sum_apply, mul_comm]
  have pi : ∀ x w i, ∑ p, G (.inl i) p * (real_linear_combination ℚ c x + residue_subspace_element ℚ c w) p.1 p.2 = x i := fun x w i => by
    have := eq_of_coordinates c h₀ (coordinate_operators_commute c _) (coordinate_operators_commute c _) (Matrix.ext fun i j => (measure_estimate_of_continuous_graph (G *ᵥ A *ᵥ Sum.elim x w) (i, j)).symm.trans
      ((by rw [mulVec_mulVec, mulVec_mulVec, g1] : _ = (A *ᵥ Sum.elim x w) (i, j)).trans (measure_estimate_of_continuous_graph _ _)))
    exact (sum_congr rfl fun p _ => congrArg _ (measure_estimate_of_continuous_graph (Sum.elim x w) p).symm).trans (congrFun this i)
  obtain ⟨k, hk⟩ := exists_common_denominator (f := fun p : Fin n × power_series_order_ideal g × power_series_order_ideal g => c.ρ p.1 p.2.1 p.2.2) fun _ => h1 _ _ _
  obtain ⟨l, hl⟩ := exists_common_denominator (f := fun p : Fin n × power_series_order_ideal g × power_series_order_ideal g => G (.inl p.1) p.2) fun _ => g2 _ _
  obtain ⟨V, hV⟩ := SiegelGeometry.ArithmeticMatrixTheory.congruent_iff_eq_add_smul.1 h
  have r : ∀ j, c.ρ j = real_linear_combination ℚ c (Pi.single j 1) + residue_subspace_element ℚ c 0 := fun j => by
    rw [map_zero, add_zero, real_linear_combination, Fintype.linearCombination_apply_single, one_smul]
    rfl
  have h3 : ∀ j, ∃ (s : Fin n → ℤ) (w : Fin m → ℝ), exists_alg_equiv_of_fixed_values ℝ a (toR (c.ρ j)) =
      real_linear_combination ℝ c (fun i => ((1 : Matrix _ _ ℤ) i j + M * s i : ℤ)) + residue_subspace_element ℝ c w := fun j => by
    obtain ⟨y, w, e⟩ := (residue_linear_combination_add c _).1 ((((exi_119 g).2.2 c.transfer_derivation_bounds).2.1 (exists_alg_equiv_of_fixed_values ℚ a (c.ρ j))).1 (by
      rw [realification_subspace_action]
      exact nz z _ (Submodule.subset_span ⟨_, (residue_linear_combination_add c _).2 ⟨_, _, r j⟩, rfl⟩)))
    let q : upper_half_plane_relation g ℤ →+* upper_half_plane_relation g ℚ := (Int.castRingHom ℚ).mapMatrix
    obtain ⟨W, hW⟩ : ∃ W, exists_alg_equiv_of_fixed_values ℚ a (c.ρ j) = c.ρ j + (M * (E 1 R)! : ℚ) • q W := by
      obtain ⟨K, e1⟩ : ∃ K, q K = (R ! : ℚ) • c.ρ j := ⟨of fun u v => k (j, u, v), Matrix.ext fun u v => (hk (j, u, v)).1⟩
      have e2 : finite_type_countable_fibre_relations ℚ a = 1 + (M * ((E 1 R)! * R !) : ℚ) • q V := (congrArg q hV).trans (by
        rw [map_add, map_one, map_zsmul, ← Int.cast_smul_eq_zsmul ℚ]; push_cast; rfl)
      have spe_100 : exists_alg_equiv_of_fixed_values ℚ a (c.ρ j) = c.ρ j + (finite_type_countable_fibre_relations ℚ a * c.ρ j - c.ρ j * finite_type_countable_fibre_relations ℚ a) * finite_type_countable_fibre_relations ℚ a⁻¹ := by
        rw [sub_mul, mul_assoc (c.ρ j), fiber_matrix_mul_inv, mul_one, add_sub_cancel, matrix_action_eq_conjugation]
      refine ⟨(V * K - K * V) * a⁻¹.1, ?_⟩
      rw [spe_100, map_mul, map_sub, map_mul, map_mul, e1, show q a⁻¹.1 = finite_type_countable_fibre_relations ℚ a⁻¹ from rfl]
      generalize finite_type_countable_fibre_relations ℚ a⁻¹ = b
      rw [e2]
      simp only [add_mul, mul_add, sub_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
      module
    refine ⟨fun i => ∑ p, l (i, p) * W p.1 p.2, fun i => w i, ?_⟩
    rw [← realification_subspace_action, e, to_real_add, coe_linear_combination, to_real_residue_subspace]
    refine congrArg (real_linear_combination ℝ c · + _) (funext fun i => (congrArg _ ?_).trans (Rat.cast_intCast _))
    have u := pi (Pi.single j 1) 0 i
    rw [← r] at u
    rw [← pi y w i, ← e, hW]
    simp only [Matrix.add_apply, Matrix.smul_apply, mul_add, sum_add_distrib, u, Int.cast_add, Int.cast_mul, Int.cast_sum, (hl _).1, mul_sum]
    exact congrArg₂ _ (by simp [Pi.single_apply, one_apply]) (sum_congr rfl fun p _ => by simp [q]; ring)
  choose s w hX using h3
  refine ⟨of fun i j => (1 : Matrix _ _ ℤ) i j + M * s j i, fun i j => ⟨s j i, add_sub_cancel_left _ _⟩, fun x v => ?_⟩
  obtain ⟨v', e⟩ := residue_action_eq h₀ z v
  refine ⟨∑ j, x j • w j + v', ?_⟩
  have : ∀ X : Fin n → Fin n → ℤ, (of X).map (Int.cast : ℤ → ℝ) *ᵥ x = ∑ j, x j • fun i => (X i j : ℝ) := fun X => funext fun i => by
    simp [mulVec, dotProduct, mul_comm]
  rw [map_add, e, this, map_add, map_sum, map_sum, ← add_assoc, ← sum_add_distrib]
  rw [show real_linear_combination ℝ c x = ∑ j, x j • toR (c.ρ j) from Fintype.linearCombination_apply _ _ _, map_sum]
  refine congrArg (· + _) (sum_congr rfl fun j _ => ?_)
  rw [map_smul, hX, map_smul, map_smul, smul_add]
theorem matrix_term_induction (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (exi_119 : period_coordinate_list) (exists_affine_fourth_power_repr : exponential_coordinate_list) (count_le_succ_height_mul_pi : lie_trace_nondegeneracy) (polynomial_matrix_data_5 : small_range_lie_subspace_laws) (lie_compatible_arithmetic_action : continuous_polynomial_condition_36) (p : etale_solution_specialization_lift) (o : local_automorphism_compatibility_criterion) :
    intermediate_field_elimination_condition_1 → intermediate_field_polynomial_condition_5 → PolynomialMatrix_4.arithmetic_analytic_condition_1 → PolynomialMethods.PolynomialGrowth.intermediate_field_matrix_condition_1 := by
  rintro lin exi_145 separating_coordinates_smul D g m c R galois_valuation_estimate sz ⟨t, t0, t1, red⟩ τ affine_lie_morphism_of_torsion_fixed
  obtain ⟨N, n1, power_growth_estimate_of_le_pow⟩ := exi_145 D g m c R galois_valuation_estimate sz
  obtain ⟨b, ⟨nR, -⟩, -⟩ := galois_valuation_estimate
  obtain ⟨directional_data_of_sequence, mem_theta_addition_law_iff, h1, h2⟩ := sz
  have local_congruence_of_intertwining : ∀ {q}, HeightAxioms R q → HeightAxioms (E 1 R) q := fun h => ⟨exists_alg_hom_of_relations 1 h.1, exists_alg_hom_of_relations 1 h.2⟩
  have add_le_mul_add_div := fun M a => representation_height_bound (M := M) exi_119 lin D.mem (b.E 1) (PolynomialMatrix_4.valuation_comparison_of_relations b ((((Le.measure_singleton_eq_zero directional_data_of_sequence).add (.measure_singleton_eq_zero directional_data_of_sequence)).mul ((Le.measure_singleton_eq_zero directional_data_of_sequence).add (.measure_singleton_eq_zero directional_data_of_sequence)) :
    Le 2 R _).mono)) (PolynomialMatrix_4.valuation_comparison_of_relations b (((Le.measure_singleton_eq_zero nR).add (.measure_singleton_eq_zero mem_theta_addition_law_iff) : Le 1 R _).mono)) (fun _ _ _ => local_congruence_of_intertwining (h1 _ _ _))
    (fun _ _ _ => local_congruence_of_intertwining (h2 _ _ _)) (a := a)
  have dl := fun δ τ => reduced_period_matrix_comparison exists_square_decomposition_of_quartic count_le_succ_height_mul_pi polynomial_matrix_data_5 lie_compatible_arithmetic_action (separating_coordinates_smul g t R b directional_data_of_sequence t0 t1) red (valuation_bound_of_canonical_data exists_affine_fourth_power_repr (local_automorphism_compatibility c l1)) power_growth_estimate_of_le_pow (Nat.lt_succ_self _) (δ := δ) (τ := τ)
  have u1 : E 1 R ≤ E 16 R := up le_rfl
  have mem_subfield_of_algebraic_sequence : E 1 (E 1 R) ≤ E 16 R := up (PolynomialMatrix_4.exp_iterate_add 1 1 R).le
  have triple_sub_one_mul_eq_zero : E 12 R ≤ E 16 R := up le_rfl
  have u4 := exists_alg_hom_of_relations 16 directional_data_of_sequence
  generalize E 1 (E 1 R) = x at add_le_mul_add_div mem_subfield_of_algebraic_sequence
  generalize E 1 R = y, E 12 R = w at add_le_mul_add_div dl u1 triple_sub_one_mul_eq_zero
  refine ⟨((g + g) * (g + g) * (w * N ^ 2 * (w * N ^ 2)) + N * (w * N ^ 2) + 1) * (3 * (x ! * y !)),
    mul_pos (Nat.succ_pos _) (mul_pos three_pos (mul_pos x.factorial_pos y.factorial_pos)),
    up (con_101 (k := 16) b (norm_sq_mul_pow_le_sum_of_squares u1 mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero u4 n1)), fun M _ lie_word_functional_list δ h x₀ hx x' hx' e => ?_⟩
  have z : δ ∈ vanishes_on_lifts c.transfer_derivation_bounds := Subgroup.subset_closure (dl δ (τ x₀) (fun i j => (Int.natCast_dvd_natCast.2 ((dvd_mul_right _ _).mul_right _)).trans (h i j))
    (affine_lie_morphism_of_torsion_fixed x₀ hx).1 (e ▸ (affine_lie_morphism_of_torsion_fixed x' hx').1))
  replace h : congruent_at_prime (M * (x ! * y !)) δ.1 1 := fun i j => (Int.natCast_dvd_natCast.2 ((mul_comm M _).dvd.trans
    (Nat.mul_dvd_mul_right ((dvd_mul_left _ 3).mul_left _) M))).trans (h i j)
  obtain ⟨X, cg, hX⟩ := add_le_mul_add_div M δ z h
  obtain ⟨X', -, hX'⟩ := add_le_mul_add_div M δ⁻¹ (inv_mem z) (congruent_one_inv h)
  have i : X * X' = 1 := Matrix.map_injective (Int.cast_injective (α := ℝ)) ((Matrix.map_mul (f := Int.castRingHom ℝ)).trans
    ((weierstrass_unit_comparison D.mem (intertwining_mul hX hX') (by rw [mul_inv_cancel]; exact unit_relations_iff_algebraic_independent)).trans matrix_lift_one.symm))
  have weighted_projectors_mul_inverse := real_matrix_condition_of_lift D.mem l1 exists_square_decomposition_of_quartic p o z (γ := ⟨X, X', i, mul_eq_one_comm.1 i⟩) hX
  refine ⟨_, Subgroup.subset_closure ⟨weighted_projectors_mul_inverse, cg⟩, Subgroup.subset_closure ⟨weighted_projectors_mul_inverse, fun i j => (Int.natCast_dvd_natCast.2 lie_word_functional_list).trans (cg i j)⟩, fun y hy => ?_⟩
  have v1 := affine_lie_morphism_of_torsion_fixed _ (weighted_projectors_mul_inverse.2.subset ⟨y, hy, rfl⟩)
  have v2 := local_compatibility_action D.mem l1 exists_square_decomposition_of_quartic p hX (affine_lie_morphism_of_torsion_fixed y hy)
  exact (l1 g).2.1 v1.1.1 v2.1.1 (v1.2.trans v2.2.symm)
end PolynomialMethods.B.CoordinateMatrix
