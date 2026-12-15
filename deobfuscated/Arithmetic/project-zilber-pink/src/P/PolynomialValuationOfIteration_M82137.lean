import P.FieldRangeLeOfRatiosGenerate_M97992
import P.ExistsIntertwiningCongruenceElement_M33388

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.admissible_weight
open finite_scale_index.fib_100 hiding k
open Matrix finite_scale_index.L finite_scale_index.fib_100.int_102 finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators.PadicComplexRealization finite_scale_index.dist_le_of_observable_family_close.T
open finite_scale_index.integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials filtered_action_condition PadicComplexValuation admissible_real_coordinates ScaledLaurentMonomialData)
variable {T : CompatibleLevelOperators} {D D' : IsHypersurfacePresentation} {o : ProjectiveRealization T D} {α : InvolutionPreservingRepresentation D'.n D.n ℚ} {C : D'.LevelIndexedCoordinateFamily} {m : T.PadicComplexRealization} {x : T.X} {g g' : T.G} {γ γ' : matrix_transformation_group D'.n}
theorem polynomial_valuation_of_iteration {ℱ : ℕ → ℕ} (pol_113 : PolynomialMethods.GradedFractionGenerators ℱ) (sp : PolynomialMethods.M.intermediate_field_valuation_condition_14 ℱ) : PolynomialMethods.M.polynomial_valuation_condition_12 (PolynomialMethods.mem_succ_of_bounded_iteration ℱ) := fun T m R h =>
  let ⟨π, s, _, _, _, _, k⟩ := sp T m R h
  PolynomialMethods.M.valuation_prime_mono (k _ le_rfl).2 (fun _ _ hp _ a => ⟨hp, _, π, s, (k _ le_rfl).1, a.1⟩) (pol_113.homogeneous_relation_matrix 2)
theorem polynomial_valuation_of_theta (S : DerivationEmbeddingInvariance) : PolynomialMethods.M.kernel_vector_polynomial_valuation_condition_1 S := by
  rintro D C _ T o m R z₀ rfl σ y y' u N A z k p lv l c
  have is := z₀.is
  obtain ⟨evr_100, blm_100, -⟩ := polynomial_valuation_principle_holds T D D o 1 C m z₀.sz.2.2.2.2 is
  have mk := z₀.compatible_correspondences_of_level
  obtain ⟨Φ, matrix_transform_bound_mono_1, finite_of_separating_valuations, mv⟩ := mk σ y y' u z k (C.wf _ _ _ _ k).2.2.1
  replace mv := mv N A p fun g γ a b => (lv g).2 ⟨γ, a, b⟩
  have adjoint_conjugate_bracket_coordinates : ∀ {x x'}, T.orbit_approximation σ Φ A x x' → ∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i)) := fun q i => by
    rw [← q _ fun g a => m.mem_subgroup_space_of_mem_top i g (l.le a), finite_of_separating_valuations]
  have key : ∀ x x' v, C.GaloisLevelCompatibility σ (field_range_le_of_ratios_generate (D' := D) o 1 x) (field_range_le_of_ratios_generate (D' := D) o 1 x') v → ConjugatePeriodLattice (3 * N) (v (3 * N)) 1 → (∀ i, T.ev x' (m.z i) = σ (T.ev x (m.z i))) →
      T.orbit_approximation σ Φ A x x' := fun x x' v a b e => by
    obtain ⟨s, q⟩ := mv x x' v a (conjugate_period_lattice_trans b (is_symm_congr c))
    simpa [scalar_eq_one_of_eval_eq fun i => (adjoint_conjugate_bracket_coordinates q i).trans (e i).symm] using q
  refine ⟨Φ, matrix_transform_bound_mono_1, finite_of_separating_valuations, fun f r g a => eq_of_agree_on_eigenvectors fun x' => ?_, key⟩
  obtain ⟨_, v, n, e⟩ := exists_conjugate_orbit_preimage local_matrix_mul_vec_mem (T := graded_matrix_ring C) k (Nat.mul_pos three_pos p) (Dvd.intro _ rfl) _ (blm_100 x').1
  obtain ⟨x, rfl, -⟩ := evr_100 _ (C.wf _ _ _ _ n).1
  obtain ⟨s, q⟩ := mv x x' v n e
  obtain ⟨γ, t, w⟩ := (is.norm_kronecker_eq_mul _).1 (inv_mem a)
  have map_zeta_ratio_inv_action : ∀ i, T.ev x' (m.z i) = σ (T.ev (Units.map σ.symm.toMonoidHom s⁻¹ • x) (m.z i)) := fun i => by simp [eval_chart_coordinate, ← adjoint_conjugate_bracket_coordinates q i]
  rw [← exists_smul_projective_repr (Units.map σ.symm.toMonoidHom s⁻¹) x] at n
  rw [key _ _ v n (conjugate_period_lattice_trans e c) map_zeta_ratio_inv_action _ (m.sum_smul_div_pow_mem.1 (l.trace_span_of_paired_scalars ⊤ a (mem_top_algebra r))).1, eval_action, eval_action]
  refine (key _ _ (fun N => γ.1 * (v N * γ⁻¹.1)) ?_ (period_lattice_conjugate γ.mul_inv (conjugate_period_lattice_trans e c)) (fun i => by rw [eval_smul_action (inv_mem a), eval_smul_action (inv_mem a), map_zeta_ratio_inv_action]) f r).symm
  rw [coordinate_smul_equivariant w, coordinate_smul_equivariant w, matrix_action_eq_arithmetic_action, matrix_action_eq_arithmetic_action]
  exact galois_level_compatibility_left_mul ((local_matrix_mul_vec_mem _ (graded_matrix_ring C) _ _ _ _ n).2.2.1 γ t).2 t
end finite_scale_index.admissible_weight
namespace finite_scale_index.admissible_weight
open finite_scale_index.fib_100 hiding k
open Matrix finite_scale_index.L finite_scale_index.fib_100.int_102 finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators.PadicComplexRealization finite_scale_index.dist_le_of_observable_family_close.T
open finite_scale_index.integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials filtered_action_condition PadicComplexValuation admissible_real_coordinates ScaledLaurentMonomialData GermExpressionBound)
theorem valuation_of_height_data {ℱ : ℕ → ℕ} {S : DerivationEmbeddingInvariance} (pol_113 : PolynomialMethods.GradedFractionGenerators ℱ) (weighted_projectors_mul_inverse : SiegelGeometry.F.complex_automorphism_orbit_laws) (fr : continuous_measure_condition) (ta : valuative_polynomial_condition) (st : binary_polynomial_valuation_condition) (exists_integral_commutator_expansion : polynomial_valuation_principle_2) (transform_polynomial_pair : kernel_vector_polynomial_valuation_condition_1) (exists_injective_matrix_extension : valuation_polynomial_bound)
    (differential_system_pairing : PolynomialMethods.M.analytic_integrality_condition ℱ S) (sg : PolynomialMethods.M.polynomial_valuation_condition_12 ℱ) (complexity_select_option : PolynomialMethods.M.scale_valuation_restriction_condition ℱ) (hk : PolynomialMethods.M.differential_integrality_condition_3 ℱ S) : PolynomialMethods.M.valuation_polynomial_compatibility_2 (PolynomialMethods.mem_succ_of_bounded_iteration ℱ) S := by
  classical
  intro D C R e₀ s₀
  have := pol_113.exi_103 s₀.1
  have := s₀.2.1.1
  obtain ⟨T, o, m, z₀⟩ := differential_system_pairing.exists_ring_maps_with_nilpotent_images e₀ s₀ PolynomialMethods.M.arithmetic_family_of_base
  have is := z₀.is
  obtain ⟨evr_100, blm_100, -, -, auxiliary_height_bound⟩ := exists_integral_commutator_expansion T D D o 1 C m (val_151 D) is
  obtain ⟨ζ, norm_sub_real_le_one_add_im, transform_polynomial_pair⟩ := transform_polynomial_pair T D D o 1 C m (val_151 D) is
  obtain ⟨c, cm, cs⟩ := (complexity_select_option D R s₀).1
  obtain ⟨x₀, q, xs⟩ := (hk _ T D D o 1 3 m z₀.split_frame_polynomial_bound).2 c cm cs
  obtain rfl : field_range_le_of_ratios_generate (D' := D) o 1 x₀ = c := q
  have r₀ := xs.exists_intermediate_field_with_indep_generators
  refine PolynomialMethods.M.valuation_prime_mono (PolynomialMethods.M.valuation_property_and (sg T m _ z₀.lie_comparison_of_root_relations) (PolynomialMethods.M.valuation_property_and xs.field_range_le_of_ratios_generate (PolynomialMethods.M.eventually_mem_of_pos pol_113 R D.n three_pos))) ?_
  rintro p V hp - ⟨g_of_lefschetz_and_symmetric_operators, p₀, a3⟩ h y al it
  obtain ⟨s, us⟩ := exists_injective_matrix_extension D C _ p ⟨V, h⟩ cm hp
  obtain ⟨x, rfl, r, base_bound_of_witness⟩ : ∃ x, field_range_le_of_ratios_generate o 1 x = y ∧ m.cartier_image_condition Alg_100 x ∧ m.WittCoordinateLift V x := by
    obtain ⟨x, rfl, r⟩ := evr_100 y al.1
    obtain ⟨t, a, b⟩ := smul_lift_and_cartier_image (r al) (((blm_100 x).2.2.2 p _).2 it).choose_spec
    exact ⟨_, exists_smul_projective_repr t x, b, a⟩
  refine ⟨insert ζ (s ∪ scale_separation_estimates_1 C 3 (field_range_le_of_ratios_generate o 1 x) ∪ (Finset.univ.image (fun i => T.ev x (m.z i)) ∪ Finset.univ.image fun i => T.ev x₀ (m.z i))),
    fun Q q => ⟨al, fun σ i f => ?_⟩⟩
  obtain ⟨u, k, -⟩ := exists_galois_compatible_lattice weighted_projectors_mul_inverse three_pos dvd_rfl al fun a t => f a (by simp [t])
  refine ⟨u, k, fun j => ?_⟩
  have eva_104 := dependent_mul a3 (is_dependent_over_set_pow q j)
  have h_loc_2431 := dependent_mul a3 eva_104
  obtain ⟨A, lv, l, reindex_sigma_of_admissible⟩ := auxiliary_height_bound _ eva_104.1 (Dvd.intro _ rfl)
  have exists_unique_adic_variable_lift := ta T m V p g_of_lefschetz_and_symmetric_operators A l (reindex_sigma_of_admissible p hp eva_104)
  obtain ⟨u₀, k₀, c₀⟩ := (us _ h_loc_2431).2 σ i fun a t => f a (by simp [t])
  replace c₀ := c₀ 1
  rw [pow_one] at c₀
  obtain ⟨Φ, matrix_transform_bound_mono_1, finite_of_separating_valuations, co, mv⟩ := transform_polynomial_pair σ _ _ u₀ _ A (f ζ (by simp) norm_sub_real_le_one_add_im) k₀ eva_104.1 lv l c₀
  obtain ⟨_, w, k', c'⟩ := (graded_matrix_ring C).tot _ σ _ _ u₀ h_loc_2431.1 (Dvd.intro _ rfl) k₀ _ al.1
  obtain ⟨β, b, rfl, e⟩ := exists_action_and_conjugate_lattices k k'
  obtain ⟨g, hg⟩ := (exists_integral_commutator_expansion T D D o 1 C m (val_151 D) is).2.2.1 _ _ (exists_weighted_pullback_2 b).choose_spec
  have a := (is.norm_kronecker_eq_mul g).2 ⟨β, b, hg⟩
  have m1 := mv x (g • x) w (derivation_tower_empty_tail hg x ▸ k') (conjugate_period_lattice_trans c' c₀) fun i => (eval_smul_action a i).trans (f _ (by simp) (is_algebraic_eval_of_cartier_image r _)).symm
  have := exists_entry_sub_one_eq_mul (signed_level_realization_map lv hg ((fr T m V p g_of_lefschetz_and_symmetric_operators A).1 l.op l.le exists_unique_adic_variable_lift g a x ⟨base_bound_of_witness.smul a, base_bound_of_witness, fun b t => by
    have := Valuation.map_sub_lt _ (i _ (is_algebraic_eval_of_cartier_image r b) (eval_mem_of_generators_mem base_bound_of_witness.1 t)) ((st T m V p g_of_lefschetz_and_symmetric_operators A σ Φ x₀ l exists_unique_adic_variable_lift matrix_transform_bound_mono_1 i finite_of_separating_valuations co p₀ r₀
      (mv x₀ x₀ u₀ k₀ c₀ fun i => (f _ (by simp) (is_algebraic_eval_of_cartier_image r₀ _)).symm) b t).2.2 _ (base_bound_of_witness.smul a))
    rwa [map_sub (T.ev _), m1 b (m.sum_smul_div_pow_mem.1 t).1, sub_sub_sub_cancel_left] at this⟩))
  have h_le_4104 : Q ^ j ∣ 3 * (3 * Q ^ j) := (Dvd.intro_left _ rfl).mul_left 3
  exact (pullback_matrix_congruence (cyclotomic_exponents_compatible k) h_loc_2431.1 h_le_4104).2 (period_lattice_of_mul_left (conjugate_period_lattice_of_dvd_1 (Dvd.intro_left _ rfl) this) (conjugate_period_lattice_of_dvd_1 h_le_4104 (conjugate_period_lattice_trans (is_symm_congr (e _ h_loc_2431.1)) (conjugate_period_lattice_trans c' c₀))))
theorem theta_valuation_of_iteration {ℱ : ℕ → ℕ} {S : DerivationEmbeddingInvariance} (pol_113 : PolynomialMethods.GradedFractionGenerators ℱ) (weighted_projectors_mul_inverse : SiegelGeometry.F.complex_automorphism_orbit_laws) (local_congruence_of_intertwining : valuation_subring_extension_condition) (sp : PolynomialMethods.M.multivariate_valuation_condition_1 ℱ S) : PolynomialMethods.M.multivariate_polynomial_valuation_estimate (PolynomialMethods.mem_succ_of_bounded_iteration ℱ) S := by
  classical
  intro D C R e₀ s₀
  have := pol_113.exi_103 s₀.1
  obtain ⟨q, _, q0, sp⟩ := sp D C R e₀ s₀
  have eva_104 := Nat.mul_pos three_pos q0
  have := pol_113.mul (ℱ R) (a := 3) (c := q)
  refine ⟨3 * q, by omega, eva_104, PolynomialMethods.M.valuation_prime_mono sp fun p V hp _ sp h s y un => by_contra fun integral_matrix_hypotheses_of_growth => ?_⟩
  obtain ⟨k, _, hk⟩ := exists_bounded_conjugate_fields (insert (C.ζ 3) s)
  obtain ⟨π, exists_integral_regular_representation, p0, p1, hπ⟩ := eventually_norm_sub_fderiv_le_second_variable hp V h k
  have z : 0 < V.valuation π := by simpa [zero_lt_iff] using p0
  have al : ∀ y a, NaturalScalarFamilyCondition C y → Gen_100 (p := p) ⟨V, h⟩ C y a → IsAlgebraic ℚ a := fun y a u ⟨i, _, _, A, _, e⟩ =>
    mem_algebraicClosure_iff.1 (e ▸ prod_mem fun j _ => mem_algebraicClosure_iff.2 (u.2 j i))
  have key : ∀ n y a, PeriodIsogenyData V C (3 * q) (insert (C.ζ 3) s) y → ¬ admissible_real_coordinates (p := p) ⟨V, h⟩ C y → Gen_100 (p := p) ⟨V, h⟩ C y a →
      V.valuation a ≤ V.valuation π ^ 2 ^ n := fun n => by
    induction n with
    | zero =>
      intro y a u integral_matrix_hypotheses_of_growth dp
      have a1 := al y a u.1 dp
      obtain ⟨i, n, w, A, hA, rfl⟩ := dp
      have lt := lt_of_le_of_ne ((V.valuation_le_one_iff _).2 (prod_mem fun j (_ : j ∈ A) => w j)) fun e => integral_matrix_hypotheses_of_growth ⟨i, u.1.1, n, w, A, hA,
        (Finset.prod_eq_one_iff_of_le_one fun j _ => (V.valuation_le_one_iff _).2 (w j)).1 ((map_prod _ _ _).symm.trans e)⟩
      by_contra! c
      obtain ⟨σ, f, j, ne⟩ := SiegelGeometry.ArithmeticMatrixTheory.derivation_of_leibniz_1 k (SiegelGeometry.ArithmeticMatrixTheory.transformation_condition_of_mem SiegelGeometry.F.siegel_zilber_pink_height_bound_1) V hp.ne_zero h a1 fun b m e => by
        obtain ⟨t, e'⟩ := hπ b m fun o => by rw [← e, o, map_zero] at c; exact not_lt_zero c
        rw [← e, e', zpow_lt_one_iff_right_of_lt_one₀ z p1] at lt
        rw [← e, e', ← zpow_natCast, zpow_lt_zpow_iff_right_of_lt_one₀ z p1] at c
        simp at c; omega
      obtain ⟨w, m, -⟩ := u.2 σ j ((hk σ).1 f)
      exact ne ((map_prod σ _ _).trans (Finset.prod_congr rfl fun l _ => galois_theta_div three_pos dvd_rfl ((hk σ).1 f _
        (Finset.mem_insert_self _ _) (C.base 3 three_pos dvd_rfl).2) m (C.wf _ _ _ _ m).2.2.1 l i))
    | succ n ih =>
      intro y a u integral_matrix_hypotheses_of_growth dp
      obtain ⟨α, b, k, pulled_back_operator_condition, le, bilinear_operation_bound⟩ := sp h y u.1.1 a dp
      have d : 3 * q ^ 2 ∣ (3 * q) ^ 2 := ⟨3, by ring⟩
      rw [pow_succ, pow_mul]
      exact le.trans (pow_le_pow_left₀ zero_le (ih _ b (galois_compatibility_prime_tower weighted_projectors_mul_inverse local_congruence_of_intertwining k eva_104 (Finset.mem_insert_self _ _) u fun σ w _ m c =>
        (pullback_matrix_congruence (cyclotomic_exponents_compatible m) (pow_pos eva_104 2) d).2 (conjugate_period_lattice_of_dvd_1 d (c 2))) (mt bilinear_operation_bound integral_matrix_hypotheses_of_growth) pulled_back_operator_condition) 2)
  obtain ⟨j, n, w⟩ := exists_nonzero_maximal_coordinate V.valuation.toMonoidWithZeroHom ((C.base 3 three_pos dvd_rfl).1.model.ne y un.1.1)
  obtain ⟨A, hA, ne⟩ := (C.base 3 three_pos dvd_rfl).1.model.exists_bounded_eliminant_of_invariant_family y un.1.1
  have dp : Gen_100 (p := p) ⟨V, h⟩ C y _ := ⟨j, n, fun l => (V.valuation_le_one_iff _).1 (w l), A, hA, rfl⟩
  obtain ⟨e, l⟩ := embedding_norm_bound_of_galois_bounds hp V h (al _ _ un.1 dp) (SiegelGeometry.ArithmeticMatrixTheory.is_algebraic_of_mem_1 k exists_integral_regular_representation) (Finset.prod_ne_zero_iff.2 fun i t =>
    div_ne_zero (Finset.prod_ne_zero_iff.1 ne i t) n) p1
  exact l.not_ge ((key e y _ (first_factor_comparison (Finset.subset_insert _ _) un) integral_matrix_hypotheses_of_growth dp).trans
    (pow_le_pow_of_le_one zero_le p1.le Nat.lt_two_pow_self.le))
end finite_scale_index.admissible_weight
namespace finite_scale_index.admissible_weight
open finite_scale_index.fib_100 hiding k
open Matrix finite_scale_index.L finite_scale_index.fib_100.int_102 finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators.PadicComplexRealization finite_scale_index.dist_le_of_observable_family_close.T finite_scale_index.IntegralValuations
open finite_scale_index.integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials filtered_action_condition PadicComplexValuation admissible_real_coordinates ScaledLaurentMonomialData GermExpressionBound SublatticeShiftAndTailConditions graded_family_bound_2)
variable {T : CompatibleLevelOperators} {D D' E : IsHypersurfacePresentation} {o : ProjectiveRealization T D} {m m' : T.PadicComplexRealization} {x x' : T.X} {g : T.G} {V : ValuationSubring ℂ} {A A' : Subgroup T.G} {d M p : ℕ}
theorem valuation_of_polynomial_data {ℱ : ℕ → ℕ} {S : DerivationEmbeddingInvariance} (pol_113 : PolynomialMethods.GradedFractionGenerators ℱ) (weighted_projectors_mul_inverse : SiegelGeometry.F.complex_automorphism_orbit_laws) (polynomial_continuity_condition_holds_1 : F.polynomial_continuity_condition_4) (affine_lie_morphism_of_torsion_fixed : residue_condition_at_prime) (fr : continuous_measure_condition) (ta : valuative_polynomial_condition) (bv : witt_lift_transfer_and_valuation_maxima) (h2 : valuation_condition_1) (exists_integral_commutator_expansion : polynomial_valuation_principle_2)
    (blm_100 : polynomial_valuation_bounds) (local_congruence_of_intertwining : valuation_subring_extension_condition) (exists_injective_matrix_extension : valuation_polynomial_bound) (differential_system_pairing : PolynomialMethods.M.simultaneous_projective_realization ℱ S) (d1 : PolynomialMethods.M.analytic_integrality_condition ℱ S) (sg : PolynomialMethods.M.polynomial_valuation_condition_12 ℱ) (valuation_int_eq_one_of_not_dvd_1 : PolynomialMethods.M.valuation_polynomial_compatibility_2 ℱ S) (dl : PolynomialMethods.M.multivariate_polynomial_valuation_estimate ℱ S) : PolynomialMethods.M.even_theta_integrality (PolynomialMethods.mem_succ_of_bounded_iteration ℱ) S := by
  classical
  intro D D' R s₀ s₁
  have := pol_113.exi_103 s₀.1
  have := s₀.2.1.1
  have norm_sq_mul_pow_le_sum_of_squares : ∀ D D' : IsHypersurfacePresentation, PolynomialMethods.HeightGrowthBounds D R → PolynomialMethods.HeightGrowthBounds D' R → PolynomialMethods.Ab (ℱ (ℱ R)) fun p V => ∀ h d α y, WeightedPullbackData D D' d α → NaturalScalarFamilyCondition (S.C D) y → admissible_real_coordinates (p := p) ⟨V, h⟩ (S.C D) y →
      admissible_real_coordinates (p := p) ⟨V, h⟩ (S.C D') (trdeg_of_independent_coordinate_polynomials α y) := fun D D' s₀ s₁ => by
    have := s₀.2.1.1
    obtain ⟨Q, _, q, k⟩ := dl D' _ R rfl s₁
    refine PolynomialMethods.M.valuation_prime_mono (PolynomialMethods.M.valuation_property_and (valuation_int_eq_one_of_not_dvd_1 D _ R rfl s₀) (PolynomialMethods.M.valuation_property_and k (PolynomialMethods.M.eventually_mem_of_pos pol_113 (ℱ R) D.n q))) fun p V _ _ ⟨a, b, c⟩ h d α y e al it => ?_
    obtain ⟨s, u⟩ := a h y al it
    have projection_eq_of_bracket_eq_zero := Nat.mul_pos three_pos (pow_pos e.1 2)
    refine b h (insert ((S.C D').ζ 3) (s ∪ scale_separation_estimates_1 (S.C D) (3 * d ^ 2) y)) _ (galois_compatibility_prime_tower weighted_projectors_mul_inverse local_congruence_of_intertwining e q (Finset.mem_insert_self _ _)
      (first_factor_comparison (fun a t => by simp [t]) (u Q c)) fun σ w f n _ => ?_)
    obtain ⟨w', n', c'⟩ := exists_galois_compatible_lattice weighted_projectors_mul_inverse projection_eq_of_bracket_eq_zero (Dvd.intro _ rfl) al fun a t => f a (by simp [t])
    exact conjugate_period_lattice_trans (conjugate_period_lattice_of_compatible_1 affine_lie_morphism_of_torsion_fixed n' n projection_eq_of_bracket_eq_zero) c'
  have lv : ∀ {T D D' o α C m}, (∃ d, WeightedPullbackData D D' d α) → Is (T := T) (D := D) (D' := D') o α C 3 m → ∀ {p} (v : PadicComplexValuation p) {N}, PairedRepresentationBounds m v.V p →
      N ∈ filtered_action_condition D'.n p → 3 ∣ N → ∃ A, Sig_100 o α N A ∧ m.Ari_100 A ∧ m.SplitInvariantFrame v.V A ∧ ∀ x x', GermExpressionBound v C N 0 (field_range_le_of_ratios_generate o α x) (field_range_le_of_ratios_generate o α x') ↔
        ∃ s s' : ℂˣ, m.ConjugatePeriodLattice v.V A (s • x) (s' • x') := fun h is p v N g_of_lefschetz_and_symmetric_operators al t =>
    let ⟨A, a, b, c⟩ := (exists_integral_commutator_expansion _ _ _ _ _ _ _ h is).2.2.2.2 N al.1 t
    have e := ta _ _ _ _ g_of_lefschetz_and_symmetric_operators A b (c p g_of_lefschetz_and_symmetric_operators.1 al)
    ⟨A, a, b, e, blm_100 _ _ _ _ _ _ _ h is p v N A g_of_lefschetz_and_symmetric_operators al.1 t a e⟩
  have t1 : PolynomialMethods.Ab (ℱ (ℱ R)) fun p V => ∀ h, ∀ M ∈ filtered_action_condition D.n p, SublatticeShiftAndTailConditions (p := p) ⟨V, h⟩ (S.C D) (3 * M) 0 := by
    obtain ⟨T, o, m, z₀⟩ := d1.exists_ring_maps_with_nilpotent_images rfl s₀ PolynomialMethods.M.arithmetic_family_of_base
    have is := z₀.is
    obtain ⟨c1, -, curve_point_vanishing_of_fiber_hypotheses, -⟩ := exists_integral_commutator_expansion T D D o 1 _ m (val_151 D) is
    refine PolynomialMethods.M.valuation_prime_mono (PolynomialMethods.M.valuation_property_and (sg T m _ z₀.sz.2.2.2.1) (PolynomialMethods.M.eventually_mem_of_pos pol_113 R D.n three_pos)) fun p V _ _ ⟨g_of_lefschetz_and_symmetric_operators, a3⟩ h M al y y' sp => ?_
    obtain ⟨x, rfl, -⟩ := c1 y sp.choose_spec.1.1
    obtain ⟨x', rfl, -⟩ := c1 y' sp.choose_spec.2.1.1
    obtain ⟨A₀, l₀, -, -, k₀⟩ := lv (val_151 D) is ⟨V, h⟩ g_of_lefschetz_and_symmetric_operators a3 dvd_rfl
    obtain rfl : A₀ = m.Γ := Subgroup.ext fun g => (l₀ g).trans (is.norm_kronecker_eq_mul g).symm
    obtain ⟨A, l, n, exists_unique_adic_variable_lift, k⟩ := lv (val_151 D) is ⟨V, h⟩ g_of_lefschetz_and_symmetric_operators (dependent_mul a3 al) (Dvd.intro _ rfl)
    refine ⟨?_, fun γ a sp => ⟨?_, fun z i _ j => ⟨∑ r, integral_matrix_polynomial_bound.intermediate_field_of_polynomial_hypotheses (pairing_condition_of_abs_det_le γ.1 - 1) j r * z r, sum_mem fun r _ => mul_mem ?_ (i r), by
      rw [pow_zero, one_mul]; rfl⟩⟩⟩
    · obtain ⟨s, s', c⟩ := (k₀ x x').1 sp
      obtain ⟨g, a, c⟩ := (fr T m V p g_of_lefschetz_and_symmetric_operators A).2 n _ _ c
      obtain ⟨γ, b, e⟩ := (is.norm_kronecker_eq_mul g).1 a
      exact ⟨γ, b, derivation_tower_empty_tail e x ▸ (k _ _).2 ⟨s, s', T.adjoint_commutator_estimate g s x ▸ c⟩⟩
    · obtain ⟨g, e⟩ := curve_point_vanishing_of_fiber_hypotheses _ _ (exists_weighted_pullback_2 a).choose_spec
      have b := (is.norm_kronecker_eq_mul g).2 ⟨γ, a, e⟩
      obtain ⟨s, s', c⟩ := (k (g • x) x).1 ((derivation_tower_empty_tail e x).symm ▸ sp)
      exact signed_level_realization_map l e ((fr T m V p g_of_lefschetz_and_symmetric_operators A).1 n.op n.le exists_unique_adic_variable_lift g b _ (congruent_one_of_intertwining n.le b c))
    · by_cases c : j = r <;> simp [c, one_apply, sub_mem]
  have t2 : PolynomialMethods.Ab (ℱ (ℱ R)) fun p V => ∀ h, ∀ y ∈ D.X, D.sd y = 0 → admissible_real_coordinates (p := p) ⟨V, h⟩ (S.C D) y := by
    obtain ⟨Q, _, q, k⟩ := dl D _ R rfl s₀
    exact PolynomialMethods.M.valuation_prime_mono (PolynomialMethods.M.valuation_property_and k (PolynomialMethods.M.eventually_mem_of_pos pol_113 (ℱ R) D.n q)) fun p V hp _ ⟨a, b⟩ h y i z =>
      let ⟨s, u⟩ := exists_injective_matrix_extension D (S.C D) y p ⟨V, h⟩ (((polynomial_continuity_condition_holds_1 D).2.1 y i).2 z) hp; a h s y (u Q b)
  have matrix_submodule_bound_combined : PolynomialMethods.Ab (ℱ (ℱ R)) fun p V => ∀ h d α, WeightedPullbackData D D' d α → (∀ y, admissible_real_coordinates (p := p) ⟨V, h⟩ (S.C D) y → admissible_real_coordinates (p := p) ⟨V, h⟩ (S.C D') (trdeg_of_independent_coordinate_polynomials α y)) ∧
      ∀ M ∈ filtered_action_condition D.n p, d ∈ filtered_action_condition D.n p → ∀ y y', GermExpressionBound (p := p) ⟨V, h⟩ (S.C D) (3 * M * d ^ 2) 0 y y' →
        GermExpressionBound (p := p) ⟨V, h⟩ (S.C D') (3 * M) 0 (trdeg_of_independent_coordinate_polynomials α y) (trdeg_of_independent_coordinate_polynomials α y') := by
    by_cases ex : ∃ α d, WeightedPullbackData D D' d α
    swap
    · exact PolynomialMethods.M.eventual_valuation_of_forall fun _ _ _ d α k => absurd ⟨α, d, k⟩ ex
    obtain ⟨α₀, h₀⟩ := ex
    let P : Fin 2 → Σ E : IsHypersurfacePresentation, InvolutionPreservingRepresentation E.n D.n ℚ := ![⟨D, 1⟩, ⟨D', α₀⟩]
    obtain ⟨T, o, k⟩ := differential_system_pairing D R 2 (fun i => (P i).1) (fun i => (P i).2) (fun _ => 3) two_pos (by omega) s₀
      (Fin.forall_fin_two.2 ⟨⟨val_151 D, s₀, PolynomialMethods.M.arithmetic_family_of_base⟩, h₀, s₁, PolynomialMethods.M.arithmetic_family_of_base⟩)
    obtain ⟨m, z₀⟩ : ∃ m, PolynomialMethods.M.GeneratedFunctionAlgebra (ℱ R) o 1 (S.C D) 3 m := k 0
    obtain ⟨m', z₁⟩ : ∃ m, PolynomialMethods.M.GeneratedFunctionAlgebra (ℱ R) o α₀ (S.C D') 3 m := k 1
    clear k P
    have is := z₀.is
    have is' := z₁.is
    obtain ⟨c1, c2, -⟩ := exists_integral_commutator_expansion T D D o 1 _ m (val_151 D) is
    obtain ⟨-, h_loc_22604, -⟩ := exists_integral_commutator_expansion T D D' o α₀ _ m' h₀ is'
    refine PolynomialMethods.M.valuation_prime_mono (PolynomialMethods.M.valuation_property_and (PolynomialMethods.M.valuation_property_and (sg T m _ z₀.sz.2.2.2.1) (sg T m' _ z₁.sz.2.2.2.1)) (PolynomialMethods.M.valuation_property_and (PolynomialMethods.M.valuation_property_and (norm_sq_mul_pow_le_sum_of_squares D D' s₀ s₁) (norm_sq_mul_pow_le_sum_of_squares D' D s₁ s₀)) (PolynomialMethods.M.eventually_mem_of_pos pol_113 R D.n three_pos)))
      fun p V _ _ ⟨⟨g_of_lefschetz_and_symmetric_operators, valuation_derivation_estimate_1⟩, ⟨f, f'⟩, a3⟩ h d α k => ?_
    obtain ⟨β₀, k₀, -, j₀⟩ := exists_inverse_pullback h₀.choose_spec
    obtain ⟨β, k', j, -⟩ := exists_inverse_pullback k
    obtain ⟨g, e⟩ := (o.inj.2 _).2 (weighted_pullback_comp k k₀)
    have e1 : α₀ * o.mat g = α * (1 : transform_compatible D.n ℚ) := by rw [e, ← Matrix.mul_assoc, j₀, Matrix.one_mul, Matrix.mul_one]
    have e2 : (1 : transform_compatible D.n ℚ) * o.mat g⁻¹ = β * α₀ := by
      rw [← j, ← Matrix.mul_one α, ← e1, Matrix.mul_assoc, Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]
    have w := (bv T m m' V p g g_of_lefschetz_and_symmetric_operators fun x r a => ((h_loc_22604 _).2.2.2 p ⟨V, h⟩).2 ((coordinate_smul_equivariant e1 x).symm ▸ f h d α _ k ((c2 x).2.1 r)
      (((c2 x).2.2.2 p ⟨V, h⟩).1 ⟨1, (one_smul ℂˣ x).symm ▸ a⟩))).1
    have w' := (bv T m' m V p g⁻¹ valuation_derivation_estimate_1 fun x r a => ((c2 _).2.2.2 p ⟨V, h⟩).2 ((coordinate_smul_equivariant e2 x).symm ▸ f' h d β _ k' ((h_loc_22604 x).2.1 r)
      (((h_loc_22604 x).2.2.2 p ⟨V, h⟩).1 ⟨1, (one_smul ℂˣ x).symm ▸ a⟩))).1
    have q : ∀ x, (∃ s : ℂˣ, m.WittCoordinateLift V (s • x)) ↔ ∃ s : ℂˣ, m'.WittCoordinateLift V (s • g • x) := fun x =>
      ⟨fun ⟨s, a⟩ => let ⟨t, b⟩ := w _ a; ⟨t * s, by rwa [mul_smul, ← T.adjoint_commutator_estimate g s]⟩,
        fun ⟨s, a⟩ => let ⟨t, b⟩ := w' _ a; ⟨t * s, by rwa [T.adjoint_commutator_estimate, inv_smul_smul, ← mul_smul] at b⟩⟩
    refine ⟨fun y it => ?_, fun M al ad y y' sp => ?_⟩
    · obtain ⟨x, rfl, -⟩ := c1 y it.choose_spec.1
      exact coordinate_smul_equivariant e1 x ▸ ((h_loc_22604 _).2.2.2 p ⟨V, h⟩).1 ((q x).1 (((c2 x).2.2.2 p ⟨V, h⟩).2 it))
    obtain ⟨x, rfl, -⟩ := c1 y sp.choose_spec.1.1
    obtain ⟨x', rfl, -⟩ := c1 y' sp.choose_spec.2.1.1
    have n := (ordered_family_iso_of_weighted_pullback k).2.1
    obtain ⟨A, l, n1, exists_unique_adic_variable_lift, ist_101⟩ := lv (val_151 D) is ⟨V, h⟩ g_of_lefschetz_and_symmetric_operators (dependent_mul (dependent_mul a3 al) (is_dependent_over_set_pow ad 2)) ((Dvd.intro _ rfl).mul_right _)
    obtain ⟨A', l', power_growth_estimate_of_le_pow, -, ite_101⟩ := lv h₀ is' ⟨V, h⟩ valuation_derivation_estimate_1 (n ▸ dependent_mul a3 al) (Dvd.intro _ rfl)
    obtain ⟨B, l'', polynomial_bound_by_sixth_power, et', -⟩ := lv h₀ is' ⟨V, h⟩ valuation_derivation_estimate_1 (n ▸ dependent_mul a3 (is_dependent_over_set_pow ad 2)) (Dvd.intro _ rfl)
    obtain ⟨s, s', c⟩ := (ist_101 x x').1 sp
    rw [← coordinate_smul_equivariant e1, ← coordinate_smul_equivariant e1]
    refine (ite_101 _ _).2 ⟨s, s', ?_⟩
    rw [← T.adjoint_commutator_estimate, ← T.adjoint_commutator_estimate]
    exact conjugate_lattice_smul_1 (h2 T m m' V p g A B o.can.1 g_of_lefschetz_and_symmetric_operators valuation_derivation_estimate_1 n1.le polynomial_bound_by_sixth_power.le exists_unique_adic_variable_lift et' (fun a r => power_growth_estimate_of_le_pow.le (conjugate_mem_of_signed_level e1 k l l' a r))
      (by simpa only [inv_inv] using conjugate_mem_of_signed_level e2 k' l'' is.norm_kronecker_eq_mul) q) (conjugate_mem_of_signed_level e1 k l l') c
  refine PolynomialMethods.M.eventually_ring_hom_mono_1 (PolynomialMethods.M.eventually_ring_hom_of_prime_condition (PolynomialMethods.M.valuation_property_and t1 (PolynomialMethods.M.valuation_property_and t2 matrix_submodule_bound_combined))) fun p v hp ⟨evr_100, blm_100, def_100⟩ => ?_
  exact ⟨fun M al => ⟨evr_100 v.lt M al, fun d ad α y y' k => (def_100 v.lt d α k).2 M al ad y y'⟩, fun d α y k => (def_100 v.lt d α k).1 y, blm_100 v.lt⟩
end finite_scale_index.admissible_weight
