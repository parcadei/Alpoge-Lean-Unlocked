import P.FilteredRationalSection_M42829
import P.FgAdjoinAndIsTranscendenceBasis_M97268
import P.ExistsIntegralCommutatorExpansion_M92669
import P.EvalSumElimEqAlgebraMapMul_M24192

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.DirectSumDecomposition.bounded_field_representation
open Matrix Complex finite_scale_index ArithmeticMatrix Sym_100.B is_admissible_matrix.small_range_lie_subspace_laws is_admissible_matrix.LT.ComplexMatrices
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation Lie power_series_order_ideal complex_of_rooted_direction_system exi_130)
open is_admissible_matrix (theta_coordinate_value_pow_four_transform sum_root_multiplicity_eq_degree polynomial_sum_bound exists_nonzero_twisted_power_sum toC exists_uniform_bound_of_small_sq_integral)
open PolynomialMatrix_4 (E Le)
open PolynomialMethods.B (height_axioms_mul height_sum_elim log_height_monomials_le_1 AffineLieMorphism)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n g r g' m : ℕ}

theorem valuation_predicate_eq_power_sum (h4 : is_admissible_matrix.upper_half_plane_action_laws) {T : WittCoordinateLift (g' + 0)} (h : T ∈ theta_coordinate_value_pow_four_transform g' 0) : is_admissible_matrix.transfer_invariant_valuation_predicate T = exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system T) := by
  have e : ∀ p : power_series_order_ideal g', (is_admissible_matrix.spe_100 g' 0).symm p = .inl p := fun p => (is_admissible_matrix.spe_100 g' 0).symm_apply_eq.2 (by rcases p with p | p <;> rfl)
  rw [(h4 _ _ T h).2.2.1]
  ext p q
  change fromBlocks _ _ _ _ ((is_admissible_matrix.spe_100 g' 0).symm p) ((is_admissible_matrix.spe_100 g' 0).symm q) = _
  rw [e, e]
  rfl
theorem exists_common_denominator {ι : Type} {b : ℕ} {f : ι → ℚ} (h : ∀ i, PolynomialMethods.HeightAxioms b (f i)) :
    ∃ k : ι → ℤ, ∀ i, (k i : ℚ) = b.factorial * f i ∧ |k i| ≤ (b.factorial * b : ℕ) := by
  choose s hs using fun i => Nat.dvd_factorial (f i).den_pos (h i).2
  refine ⟨fun i => s i * (f i).num, fun i => ⟨?_, ?_⟩⟩
  · rw [hs i, Int.cast_mul, ← Rat.mul_den_eq_num]
    push_cast
    ring
  rw [Int.abs_eq_natAbs, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.cast_le.2 (Nat.mul_le_mul (Nat.le_of_dvd b.factorial_pos ⟨_, (hs i).trans (mul_comm _ _)⟩) (h i).1)
theorem height_axioms_of_dependence (arithmetic_valuation_condition_holds : PolynomialMethods.K.arithmetic_valuation_condition) {b : ℕ} {q : ℚ} (h : PolynomialMethods.is_dependent_over_set b q) : PolynomialMethods.HeightAxioms b q := by
  obtain ⟨P, a, b', c, e⟩ := h
  obtain ⟨u, v⟩ := (arithmetic_valuation_condition_holds b q ⟨P, a, b', c, (Polynomial.aeval_algHom_apply (Rat.castHom ℂ).toIntAlgHom q P).trans
    ((congrArg _ e).trans (map_zero _))⟩).2.2.2.2.2.2 q rfl
  rw [Int.abs_eq_natAbs] at v
  exact ⟨Nat.cast_le.1 v, u⟩
variable {D : ApproximateRootTranslations n} {μ₀ : complex_coordinate_condition n ℂ} {B : PeriodDomainRepresentation g} {𝔲 : is_admissible_matrix.Sub r} (e : TaggedMatrixPreservation D μ₀ r B 𝔲) (c : Sym_100.SeparatingFormFamily B.D.L B.D.y₀ (g' + 0) m)
def adjoin_image_eq_top_of_base_change : Fin n ⊕ Fin m → upper_half_plane_relation ((g + g') + (r + 0)) ℚ :=
  Sum.elim (fun i => sum_root_multiplicity_eq_degree (e.ρ (Pi.single i 1)) (∑ k, e.α k i • c.ρ k)) fun k => sum_root_multiplicity_eq_degree 0 (c.z k)
def normalized_coordinate_ratio (R : Type) [Field R] (x : complex_coordinate_condition n R) (w : complex_coordinate_condition m R) : upper_half_plane_relation ((g + g') + (r + 0)) R :=
  sum_root_multiplicity_eq_degree (∑ i, x i • (e.ρ (Pi.single i 1)).map (Rat.cast : ℚ → R)) (real_linear_combination R c (e.α.map (Rat.cast : ℚ → R) *ᵥ x) + residue_subspace_element R c w)
theorem chart_sup_of_prime_smul (R : Type) [Field R] [CharZero R] (v : Fin n ⊕ Fin m → R) :
    ∑ a, v a • (adjoin_image_eq_top_of_base_change e c a).map (Rat.cast : ℚ → R) = normalized_coordinate_ratio e c R (v ∘ .inl) (v ∘ .inr) := matrix_ext_of_eval_eq fun p q => by
  simp only [normalized_coordinate_ratio, Matrix.sum_apply, Matrix.smul_apply, map_apply, Fintype.sum_sum_type, adjoin_image_eq_top_of_base_change, Sum.elim_inl, Sum.elim_inr, reindex_block_diagonal_apply_1]
  rcases p with p | p <;> rcases q with q | q <;>
    simp [coordinate_map_eq_sum, residue_element_eq_sum, Matrix.sum_apply, mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem coordinate_combination_degree_bound (x : complex_coordinate_condition n ℚ) (w : complex_coordinate_condition m ℚ) : normalized_coordinate_ratio e c ℚ x w = sum_root_multiplicity_eq_degree (e.ρ x) (real_linear_combination ℚ c (e.α *ᵥ x) + residue_subspace_element ℚ c w) := by
  refine congrArg (sum_root_multiplicity_eq_degree · _) ?_
  conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
  exact Finset.sum_congr rfl fun i _ => (map_smul e.ρ _ _).symm
theorem representation_coordinate_formula {A} : A ∈ Submodule.span ℚ (Set.range (adjoin_image_eq_top_of_base_change e c)) ↔ ∃ x w, A = sum_root_multiplicity_eq_degree (e.ρ x) (real_linear_combination ℚ c (e.α *ᵥ x) + residue_subspace_element ℚ c w) := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨v, h⟩ => ⟨_, _, h.symm.trans ((chart_sup_of_prime_smul e c ℚ v).trans (coordinate_combination_degree_bound e c _ _))⟩,
    fun ⟨x, w, h⟩ => ⟨Sum.elim x w, ((chart_sup_of_prime_smul e c ℚ (Sum.elim x w)).trans (coordinate_combination_degree_bound e c x w)).trans h.symm⟩⟩
def transfer_derivation_bounds : Lie ((g + g') + (r + 0)) := { Submodule.span ℚ (Set.range (adjoin_image_eq_top_of_base_change e c)) with
  lie_mem' := fun {A A'} h h' => by
    obtain ⟨x, w, rfl⟩ := (representation_coordinate_formula e c).1 h
    obtain ⟨x', w', rfl⟩ := (representation_coordinate_formula e c).1 h'
    refine (representation_coordinate_formula e c).2 ⟨ad D.L ℚ x *ᵥ x', 0, ?_⟩
    rw [Ring.lie_def, block_sum_mul, block_sum_mul, block_matrix_sub, mul_add_residue_expansion, map_zero, add_zero (real_linear_combination ℚ c _), (e.exists_integral_commutator_expansion x).2.2, mulVec_mulVec, mulVec_mulVec,
      (e.exists_integral_commutator_expansion x).2.1] }
theorem coordinate_range_membership_iff {A} : A ∈ exists_uniform_bound_of_small_sq_integral (transfer_derivation_bounds e c) ↔ ∃ x w, A = normalized_coordinate_ratio e c ℂ x w := by
  have : exists_uniform_bound_of_small_sq_integral (transfer_derivation_bounds e c) = Submodule.span ℂ (Set.range fun a => toC (adjoin_image_eq_top_of_base_change e c a)) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
    · rintro _ ⟨A, h, rfl⟩
      obtain ⟨v, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 h
      refine (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨fun a => v a, Matrix.ext fun p q => ?_⟩
      simp only [toC, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul]
    · rintro _ ⟨a, rfl⟩
      exact ⟨_, Submodule.subset_span (s := Set.range (adjoin_image_eq_top_of_base_change e c)) ⟨a, rfl⟩, rfl⟩
  rw [this, Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun ⟨v, h⟩ => ⟨_, _, h.symm.trans (chart_sup_of_prime_smul e c ℂ v)⟩, fun ⟨x, w, h⟩ => ⟨Sum.elim x w, (chart_sup_of_prime_smul e c ℂ _).trans h.symm⟩⟩
theorem exists_bounded_integral_realization (exists_affine_fourth_power_repr : SiegelGeometry.exponential_coordinate_list) : ∀ A ∈ transfer_derivation_bounds e c, is_admissible_matrix.rational_block_condition A := fun A h => by
  obtain ⟨x, w, rfl⟩ := (representation_coordinate_formula e c).1 h
  obtain ⟨a, t, b⟩ := (e.exists_integral_commutator_expansion x).1
  exact ⟨place_specialization_sum_iff.2 ⟨a, bounded_adjoin_generator_1 c exists_affine_fourth_power_repr _ ((residue_linear_combination_add c _).2 ⟨_, _, rfl⟩)⟩, t, (block_eigenvector_condition_iff t).2 ⟨b, fun j => j.elim0⟩⟩
theorem hom_100 (arithmetic_valuation_condition_holds : PolynomialMethods.K.arithmetic_valuation_condition) {R : ℕ} (s : matrix_transform_bound e R) (z : PolynomialMethods.invariant_family_height_axioms c R) : is_admissible_matrix.PolynomialExpressionBound (transfer_derivation_bounds e c) (E 2 R) := by
  have b : PolynomialMatrix_4.ContainsSpecialLinear_1 R := s.2.2.1.1.1
  have p : 65536 ≤ R := b
  have l : R ≤ (R * R + R * R) ^ R := (show R ≤ R * R + R * R by nlinarith).trans (Nat.le_self_pow (by omega) _)
  have h0 : PolynomialMethods.HeightAxioms ((R * R + R * R) ^ R) 0 := ⟨Nat.zero_le _, le_trans (show 1 ≤ R by omega) l⟩
  have h : ∀ a u, PolynomialMethods.HeightAxioms ((R * R + R * R) ^ R) (adjoin_image_eq_top_of_base_change e c a (Prod.fst u) u.2) := fun a ⟨u, v⟩ => by
    obtain ⟨u, rfl⟩ := (sum_order_index_equiv g r g' 0).surjective u
    obtain ⟨v, rfl⟩ := (sum_order_index_equiv g r g' 0).surjective v
    rcases a with i | k <;> simp only [adjoin_image_eq_top_of_base_change, Sum.elim_inl, Sum.elim_inr, reindex_block_diagonal_apply_1] <;> rcases u with u | u <;> rcases v with v | v
    exacts [log_height_monomials_le_1 (height_axioms_of_dependence arithmetic_valuation_condition_holds (s.2.2.2.2.1 i u v)) l, h0, h0, by
      rw [fromBlocks_apply₂₂, Matrix.sum_apply]
      exact log_height_monomials_le_1 (height_sum_elim _ fun k => height_axioms_mul (height_axioms_of_dependence arithmetic_valuation_condition_holds (s.2.2.2.1 k i)) (z.2.2.1 k u v))
        (Nat.pow_le_pow_right (by nlinarith) (by simpa using s.2.2.1.1.2.1.1)), h0, h0, h0, log_height_monomials_le_1 (z.2.2.2 k u v) l]
  have A : ∀ {j}, Le j R R := Le.measure_singleton_eq_zero le_rfl
  have N := PolynomialMatrix_4.up (k := 2) (PolynomialMatrix_4.valuation_comparison_of_relations b (Le.mul (Le.norm_group_error_le (Le.pow (Le.add (Le.mul A A) (Le.mul A A)) A))
    (Le.pow (Le.add (Le.mul A A) (Le.mul A A)) A)))
  generalize (R * R + R * R) ^ R = b at h N
  refine ⟨1, fun _ => one_mulVec _, Submodule.span_le.2 ?_⟩
  rintro _ ⟨a, rfl⟩
  obtain ⟨k, hk⟩ := exists_common_denominator (h a)
  have f : (b.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 b.factorial_ne_zero
  rw [← inv_smul_smul₀ f (adjoin_image_eq_top_of_base_change e c a)]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(transfer_derivation_bounds e c).smul_mem _ (Submodule.subset_span (s := Set.range (adjoin_image_eq_top_of_base_change e c)) ⟨a, rfl⟩),
    of fun u v => k (u, v), fun u v => (hk (u, v)).2.trans (Nat.cast_le.2 N), ?_⟩)
  have o : SiegelGeometry.exists_derivation_over_algebraic_extension (1 : SiegelGeometry.GermExpressionBound ((g + g') + (r + 0))).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [inv_one, o, one_mul, mul_one]
  exact Matrix.ext fun u v => (hk (u, v)).1
theorem residue_subspace_decomposition (x : complex_coordinate_condition B.D.n ℝ) : exists_nonzero_twisted_power_sum (c.mul_vec_mem_ideal x) = real_linear_combination ℂ c ((2 : ℂ) • block_mem_lie_algebra_iff x) + residue_subspace_element ℂ c fun k => c.t k := Matrix.ext fun p q => by
  simp [translation_cocycle_identity, exists_nonzero_twisted_power_sum, block_mem_lie_algebra_iff, coordinate_map_eq_sum, residue_element_eq_sum, Matrix.sum_apply, Finset.mul_sum, mul_assoc]
variable {c} (h4 : is_admissible_matrix.upper_half_plane_action_laws) {τ : complex_coordinate_condition B.D.n ℝ → WittCoordinateLift (g' + 0)} (affine_lie_morphism_of_torsion_fixed : AffineLieMorphism c τ)
include h4 affine_lie_morphism_of_torsion_fixed
theorem exists_local_pairing_coordinates {μ : complex_coordinate_condition n ℂ} (h : μ ∈ ArithmeticMatrix.prime_quotient_substitution_relations D μ₀) : polynomial_sum_bound (e.σ μ).1 (τ (e.σ μ).2) ∈ theta_coordinate_value_pow_four_transform (g + g') (r + 0) ∧
    is_admissible_matrix.transfer_invariant_valuation_predicate (polynomial_sum_bound (e.σ μ).1 (τ (e.σ μ).2)) = normalized_coordinate_ratio e c ℂ ((2 * I) • μ) fun k => c.t k := by
  obtain ⟨a1, a2, a3⟩ := (e.pt μ _).1 ⟨h, rfl⟩
  obtain ⟨evr_100, blm_100⟩ := affine_lie_morphism_of_torsion_fixed _ a1.2
  have t : τ (e.σ μ).2 ∈ theta_coordinate_value_pow_four_transform g' 0 := ⟨evr_100.1.1, evr_100.1⟩
  have u := (block_sum_mem_iff _ _).2 ⟨a1.1, t⟩
  refine ⟨u, ?_⟩
  rw [transform_bound_of_continuation h4 _ _ u, valuation_predicate_eq_power_sum h4 t, blm_100, residue_subspace_decomposition, a2, a3, normalized_coordinate_ratio, mulVec_smul, smul_smul, Finset.smul_sum]
  exact congrArg (sum_root_multiplicity_eq_degree · _) (Finset.sum_congr rfl fun i _ => smul_smul _ _ _)
theorem derivative_of_vanishing_curve (l1 : SiegelGeometry.coefficientNorm_1) (homogeneous_system_of_integral_extension : Sym_100.etale_solution_specialization_lift) {Y : WittCoordinateLift ((g + g') + (r + 0))} (h : Y ∈ theta_coordinate_value_pow_four_transform (g + g') (r + 0)) {μ : complex_coordinate_condition n ℂ} {w : complex_coordinate_condition m ℂ}
    (u : is_admissible_matrix.transfer_invariant_valuation_predicate Y = normalized_coordinate_ratio e c ℂ ((2 * I) • μ) w) : μ ∈ ArithmeticMatrix.prime_quotient_substitution_relations D μ₀ ∧ polynomial_sum_bound (e.σ μ).1 (τ (e.σ μ).2) = Y := by
  obtain ⟨s, T, rfl⟩ := eval_sum_elim_eq_algebra_map_mul h4 h u
  obtain ⟨a1, a2⟩ := (block_sum_mem_iff _ _).1 h
  obtain ⟨evr_100, blm_100⟩ := paired_data_injective ((transform_bound_of_continuation h4 _ _ h).symm.trans u)
  have t : T ∈ exi_130 (g' + 0) := a2.2
  rw [valuation_predicate_eq_power_sum h4 a2] at blm_100
  generalize hy : e.α.map (Rat.cast : ℚ → ℂ) *ᵥ (2 * I) • μ = y at blm_100
  obtain ⟨x, x1, -, deformed_anticommutator⟩ := homogeneous_system_of_integral_extension _ _ _ _ _ c B.D.mem T ⟨t, complex_of_rooted_direction_system T, (mem_real_span_of_rational_duals c _).2 ⟨fun i => (y i).re, fun i => (w i).re,
    Matrix.ext fun p q => by simpa [exists_nonzero_twisted_power_sum, coordinate_map_eq_sum, residue_element_eq_sum, Matrix.sum_apply] using congrArg re (congrFun₂ blm_100 p q)⟩,
    (((l1 _).1 T t).2.2.2.2 _).2 rfl⟩
  rw [deformed_anticommutator, residue_subspace_decomposition] at blm_100
  have c1 := eq_of_coordinates c B.D.mem (coordinate_operators_commute c _) (coordinate_operators_commute c _) blm_100
  rw [← hy, mulVec_smul, ← smul_smul] at c1
  obtain ⟨d1, d2⟩ := (e.pt μ (s, x)).2 ⟨⟨a1, x1⟩, smul_right_injective _ two_ne_zero c1, evr_100.trans (by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => (smul_smul _ _ _).symm)⟩
  rw [← d2]
  exact ⟨d1, congrArg (polynomial_sum_bound s) ((l1 _).2.1 (affine_lie_morphism_of_torsion_fixed x x1).1.1 t ((affine_lie_morphism_of_torsion_fixed x x1).2.trans deformed_anticommutator.symm))⟩
omit h4 affine_lie_morphism_of_torsion_fixed

theorem period_comparison_of_arithmetic_valuation (l1 : SiegelGeometry.coefficientNorm_1) (exists_affine_fourth_power_repr : SiegelGeometry.exponential_coordinate_list) (h4 : is_admissible_matrix.upper_half_plane_action_laws) (homogeneous_system_of_integral_extension : Sym_100.etale_solution_specialization_lift) (arithmetic_valuation_condition_holds : PolynomialMethods.K.arithmetic_valuation_condition) : period_comparison_family := by
  intro n D μ₀ h₀ g r B 𝔲 e g' m c τ q M R s z affine_lie_morphism_of_torsion_fixed _ _ _ _
  have f := fun μ => exists_local_pairing_coordinates (g' := g') (c := c) (μ := μ) e h4 affine_lie_morphism_of_torsion_fixed
  have k := fun μ h => (coordinate_range_membership_iff (g' := g') e c).2 ⟨_, _, (f μ h).2⟩
  have o := mem_connectedComponentIn h₀
  refine ⟨transfer_derivation_bounds (g' := g') e c, ⟨(f _ o).1, exists_bounded_integral_realization e _ exists_affine_fourth_power_repr, k _ o⟩, hom_100 e _ arithmetic_valuation_condition_holds s z, Set.ext fun Y => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨x, w, u⟩ := (coordinate_range_membership_iff e _).1 ((Submodule.sub_mem_iff_left _ (k _ o)).1 h.2)
    rw [← smul_inv_smul₀ (mul_ne_zero two_ne_zero I_ne_zero) x] at u
    exact ⟨_, derivative_of_vanishing_curve (g' := g') (c := c) e h4 affine_lie_morphism_of_torsion_fixed l1 homogeneous_system_of_integral_extension h.1 u⟩
  · rintro ⟨μ, h, rfl⟩
    exact ⟨(f μ h).1, sub_mem (k μ h) (k _ o)⟩
end ArithmeticAlgebra.DirectSumDecomposition.bounded_field_representation
