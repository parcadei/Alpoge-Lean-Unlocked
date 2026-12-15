import P.ArithmeticCompatibility_M34877
import P.ExistsMapOfAevalEqZeroIff_M05870
import P.TendstoOfFlatValuationTransfer_M97952

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace ArithmeticAlgebra.E
open Matrix Complex finite_scale_index finite_scale_index.L ArithmeticMatrix PolynomialMethods.K PolynomialMethods.AckermannBounds_1 ArithmeticMatrix.ProjectiveVarieties_1
open ArithmeticMatrix.S hiding normalized_vector_mem_succ GeneratedDegreeBound exists_primitive_root_decomposition
open PolynomialMethods (A is_dependent_over_set GradedFractionGenerators mem_succ_of_bounded_iteration)
variable {s : Sc} {n m : ℕ} {D : ApproximateRootTranslations n} {L' : IntegralLieBracket m} {α : Matrix (Fin m) (Fin n) ℚ} {β : Matrix (Fin n) (Fin m) ℚ} {y : complex_coordinate_condition n ℝ}

theorem eq_zero_of_split_orthogonality (a : SplitLieQuotient D L' α β) (h : PrincipalPartBasis D y) {d : complex_coordinate_condition n ℚ} (d0 : d ∈ G D ℚ 0) (q : α *ᵥ d = 0)
    (k : (local_matrix_subgroup D ℚ - β * α)ᵀ *ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ d = 0) : d = 0 := by
  have c : ∀ z ∈ G D ℚ 0, α *ᵥ z = 0 → derivation_valuation_bound_mono ℝ z ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ derivation_valuation_bound_mono ℝ d = 0 := fun z p q => by
    have := congrArg (dotProduct z) k
    rw [dotProduct_mulVec, vecMul_transpose, sub_mulVec, ← mulVec_mulVec, q, (zero_grade_matrix_actions p).1, mulVec_zero, sub_zero] at this
    rw [← filtration_base_change, rational_cast_mul_vec]
    simpa [dotProduct, ArithmeticMatrix.derivation_valuation_bound_mono] using congrArg (Rat.cast : ℚ → ℝ) this
  exact funext fun i => Rat.cast_eq_zero.1 (congrFun (a.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (d := derivation_valuation_bound_mono ℝ d) h (map_mem_generated_group (Rat.castHom ℝ) d0)
    ((rational_cast_mul_vec α d).trans (funext fun i => by simp [q])) (c D.w (wei_121 (R := ℚ)) (a.localize_at_element (R := ℚ))) (c d d0 q)) i)
theorem exists_bounded_lie_section [u : EvenHeightInequalities s D.L 0] [BoundedProjectionData ℚ s D.w 0] [ScaleDominates s m 0] [BoundedProjectionData ℚ s α 0] [BoundedProjectionData ℚ s β 20] (a : SplitLieQuotient D L' α β) (h : PrincipalPartBasis D y) :
    ∃ β', BoundedProjectionData ℚ s β' 50 ∧ SplitLieQuotient D L' α β' ∧ ∀ x z, ad D.L ℚ (β' *ᵥ x) *ᵥ β' *ᵥ z = β' *ᵥ ad L' ℚ x *ᵥ z := by
  have := u.dim
  have prime_dvd_of_deriv_eq_zero_of_residue_eq_zero := @eq_zero_of_split_orthogonality _ _ _ _ _ _ _ a h
  have bracket_quadratic_form_le : α * (local_matrix_subgroup D ℚ - β * α) = 0 := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc, a.inv, Matrix.one_mul]; exact sub_eq_zero.2 (a.mul_local_matrix_subgroup_eq_self (R := ℚ))
  have definable_formula_exists_arrays : local_matrix_subgroup D ℚ * (local_matrix_subgroup D ℚ - β * α) = local_matrix_subgroup D ℚ - β * α := by rw [mul_sub, ← Matrix.mul_assoc, a.exi_122, twisted_sum_commutes_on_vector]
  have eva_104 : (local_matrix_subgroup D ℚ - β * α)ᵀ * (local_matrix_subgroup D ℚ - β * α)ᵀ = (local_matrix_subgroup D ℚ - β * α)ᵀ := by
    rw [← transpose_mul, sub_mul, definable_formula_exists_arrays, Matrix.mul_assoc, bracket_quadratic_form_le, Matrix.mul_zero, sub_zero]
  have : BoundedProjectionData ℚ s (local_matrix_subgroup D ℚ - β * α) 24 := ⟨exists_uniform_bound_of_small_sq_integral s _⟩
  generalize local_matrix_subgroup D ℚ - β * α = Q at *
  have q0 : ∀ v, Q *ᵥ v ∈ G D ℚ 0 ∧ α *ᵥ Q *ᵥ v = 0 := fun v =>
    ⟨by rw [← definable_formula_exists_arrays, ← mulVec_mulVec]; exact local_matrix_mul_vec_mem _, by rw [mulVec_mulVec, bracket_quadratic_form_le, zero_mulVec]⟩
  obtain ⟨N, _, definable_exists_finite_coefficient_data, d⟩ : ∃ N, BoundedProjectionData ℚ s N 30 ∧ Qᵀ * scaled_mul_mem_filtration D.L ℚ * Q = Qᵀ * N ∧ ∀ v, Q *ᵥ v = 0 → v ⬝ᵥ N *ᵥ v = v ⬝ᵥ v :=
    ⟨Qᵀ * scaled_mul_mem_filtration D.L ℚ * Q + (1 - Qᵀ), ⟨exists_uniform_bound_of_small_sq_integral s _⟩, by linear_combination (norm := noncomm_ring) eva_104 * (1 - scaled_mul_mem_filtration D.L ℚ * Q), fun v e => by
      simp [add_mulVec, sub_mulVec, ← mulVec_mulVec, e, dotProduct_mulVec v Qᵀ, vecMul_transpose]⟩
  replace d : N * N⁻¹ = 1 := mul_nonsing_inv _ (Ne.isUnit fun e => by
    obtain ⟨v, v0, e⟩ := exists_mulVec_eq_zero_iff.2 e
    refine v0 (dotProduct_self_eq_zero.1 ((d v (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (q0 v).1 (q0 v).2 ?_)).symm.trans (by rw [e, dotProduct_zero])))
    rw [mulVec_mulVec, mulVec_mulVec, definable_exists_finite_coefficient_data, ← mulVec_mulVec, e, mulVec_zero])
  have a' : SplitLieQuotient D L' α ((1 - Q * N⁻¹ * Qᵀ * scaled_mul_mem_filtration D.L ℚ) * β) := ⟨by simp [← Matrix.mul_assoc, Matrix.mul_sub, bracket_quadratic_form_le, a.inv],
    by simp [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul, definable_formula_exists_arrays, a.exi_122], a.ker, a.hom⟩
  refine ⟨_, ⟨exists_uniform_bound_of_small_sq_integral s _⟩, a', fun x z => sub_eq_zero.1 (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (sub_mem (ad_mem_add_grade (j := 0) (k := 0) (a'.image_mem_zero_grade x) (a'.image_mem_zero_grade z)) (a'.image_mem_zero_grade _)) ?_ ?_)⟩
  · rw [← rat_matrix_base_change_self α, ← rat_matrix_base_change_self (_ * β), mulVec_sub, a'.fixed_vector_theta_identity, a'.inverse_matrix_action_cancel_1, a'.inverse_matrix_action_cancel_1, a'.inverse_matrix_action_cancel_1, sub_self]
  rw [mulVec_sub, mulVec_sub, sub_eq_zero]
  refine .trans (dotProduct_eq _ 0 fun v => ?_) ?_
  · rw [dotProduct_comm, dotProduct_mulVec, vecMul_transpose, ← neg_inj, ← ad_skew_adjoint, ad_mul_vec_eq_neg_swap, ← rat_matrix_base_change_self (_ * β),
      (a.exists_finite_level_transforms (q0 v).1).1 (q0 v).2 _ (a'.image_mem_zero_grade x)]
    simp
  · rw [← mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, show Qᵀ * scaled_mul_mem_filtration D.L ℚ * (1 - Q * N⁻¹ * Qᵀ * scaled_mul_mem_filtration D.L ℚ) = 0 by
      linear_combination (norm := noncomm_ring) -(definable_exists_finite_coefficient_data * N⁻¹ + Qᵀ * d) * Qᵀ * scaled_mul_mem_filtration D.L ℚ - eva_104 * scaled_mul_mem_filtration D.L ℚ, zero_mulVec]

theorem local_orbit_comparison (x : EmbeddingWeightHypotheses) {F : ℕ → ℕ} (γ : GradedFractionGenerators F) : matrix_growth_condition_1 (mem_succ_of_bounded_iteration F) := by
  intro n D μ₀ h₀ g r B 𝔲 e f R ⟨cont_diff_at_smul_fderiv_apply, admissible_polynomial_family_estimate, ⟨sd, _⟩, c1, c2, _⟩
  obtain ⟨y₀, v, t, h, wed_100, ht, rfl⟩ := id h₀
  obtain ⟨s, b, l⟩ : ∃ s : Sc, s.R = R ∧ s.arithmetic_function_family_of_intertwining 60 ≤ mem_succ_of_bounded_iteration F R := ⟨coordinate_row_pairing sd.1, rfl, generated_subring_le γ (by omega) R⟩
  subst b
  obtain ⟨u, _⟩ := height_estimate_of_quartic_duplication (s := s) cont_diff_at_smul_fderiv_apply le_rfl
  have := u.dim
  have : ScaleDominates s B.D.n 0 := ⟨sd.2.1.1⟩
  have : BoundedProjectionData ℚ s e.α 0 := exists_uniform_residue_bound c1
  have : ∀ i, BoundedProjectionData ℚ s (theta_polynomial_criterion e (Pi.single i 1)) 0 := fun i => exists_uniform_residue_bound fun _ _ => c2 i _ _
  have curve_point_vanishing_of_fiber_hypotheses : ∀ z, BoundedProjectionData ℚ s z 56 → ∀ i j, PolynomialMethods.HeightAxioms (mem_succ_of_bounded_iteration F s.R) (theta_polynomial_criterion e z i j) := fun z _ i j => by
    have := graded_fraction_filtration_bound box_parametrization_principle.arithmetic_valuation_condition_holds (is_dependent_over_set_mono_1 (exists_bounded_projective_scaling s 60 (q := (∑ k, z k • theta_polynomial_criterion e (Pi.single k 1)) i j)) l)
    simp only [← map_smul, ← map_sum, ← pi_eq_sum_univ'] at this
    exact ⟨Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le this.2), this.1⟩
  have : BoundedProjectionData ℚ s (e.α * e.αᵀ) 2 := ⟨exists_uniform_bound_of_small_sq_integral s _⟩
  have : BoundedProjectionData ℚ s (local_matrix_subgroup D ℚ * (e.αᵀ * (e.α * e.αᵀ)⁻¹)) 20 := ⟨exists_uniform_bound_of_small_sq_integral s _⟩
  obtain ⟨β, _, a, hm⟩ := exists_bounded_lie_section (s := s) (L' := B.D.L) (α := e.α) (β := local_matrix_subgroup D ℚ * (e.αᵀ * (e.α * e.αᵀ)⁻¹)) ⟨by
    obtain ⟨c, hc⟩ := valuation_bound_of_derivation_stability e
    rw [← Matrix.mul_assoc, exists_polynomial_circuit_coefficients fun _ => (rational_kernel_iff_ad_zero e).2, ← Matrix.mul_assoc]
    exact mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 (PosDef.mul_conjTranspose_self _ fun p q o => by
      simpa [hc] using congrArg (· ᵥ* c) o).isUnit), by rw [← Matrix.mul_assoc, twisted_sum_commutes_on_vector], fun _ => rational_kernel_iff_ad_zero e, fun z => (e.exists_integral_commutator_expansion z).2.1⟩ h
  have k : ∀ y ∈ val_166 D y₀, twisted_mul_iterate D y v t ∈ prime_quotient_substitution_relations D (twisted_mul_iterate D y₀ v t) ∧ (e.σ (twisted_mul_iterate D y v t)).2 = minpoly_eq_of_monic_irreducible ℝ e.α *ᵥ y := fun y q => by
    have m := (analytic_action_orthogonality h wed_100 ht).2 ⟨y, q, v, wed_100, t, ht, rfl⟩
    refine ⟨m, funext fun i => ofReal_injective (congrFun ((derivation_tower_empty_tail e m).2.1.trans (?_ : _ = block_mem_lie_algebra_iff _)) i)⟩
    rw [mulVec_smul, ← a.mul_local_matrix_subgroup_eq_self (R := ℂ), ← mulVec_mulVec, (iterate_mul_ad_formula (val_166.integral_factor_of_commuting_transform q) wed_100 ht).1, mulVec_sub, mulVec_smul, mulVec_smul, a.localize_at_element, complexify_mul_vec_1,
      ← map_rational_transform ofRealHom]
    rw [smul_zero, sub_zero, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul]; rfl
  obtain ⟨m, o'⟩ := k y₀ (mem_connectedComponentIn h)
  obtain ⟨y, q, o, -⟩ := a.exists_theta_mem_mul_with_smul_identity h ((connectedComponentIn_eq (o' ▸ (derivation_tower_empty_tail e m).1.2)).le (mem_connectedComponentIn B.D.mem))
  obtain ⟨μ, m, o⟩ : ∃ μ ∈ prime_quotient_substitution_relations D (twisted_mul_iterate D y₀ v t), (e.σ μ).2 = B.D.y₀ := ⟨_, (k y q).1, (k y q).2.trans o⟩
  have exists_integral_commutator_expansion := fun p q => (coordinate_components_linear_combination e x h₀ p q).1.symm
  have cont_diff_at_smul_fderiv_apply : ∀ {k} (M : Matrix (Fin n) (Fin k) ℚ) (c : complex_coordinate_condition k ℚ), ∑ i, c i • theta_polynomial_criterion e (M *ᵥ Pi.single i 1) = theta_polynomial_criterion e (M *ᵥ c) := fun M c => by
    simp only [← map_smul, ← map_sum, ← mulVec_smul, ← mulVec_sum, ← pi_eq_sum_univ']
  have z0 : ∀ p, (local_matrix_subgroup D ℚ - β * e.α) *ᵥ p ∈ G D ℚ 0 := fun p => by
    rw [sub_mulVec, ← mulVec_mulVec]; exact sub_mem (local_matrix_mul_vec_mem p) (a.image_mem_zero_grade _)
  have map_zeta_ratio_inv_action : ∀ p, ∀ q ∈ G D ℚ 0, theta_polynomial_criterion e ((local_matrix_subgroup D ℚ - β * e.α) *ᵥ p) * theta_polynomial_criterion e q = theta_polynomial_criterion e q * theta_polynomial_criterion e ((local_matrix_subgroup D ℚ - β * e.α) *ᵥ p) := fun p q o => by
    rw [← sub_eq_zero, exists_integral_commutator_expansion, e.inj.2.2.2 _ (z0 p) (by
      rw [sub_mulVec, mulVec_sub, mul_vec_projection, mulVec_mulVec, ← Matrix.mul_assoc, a.inv, Matrix.one_mul, sub_self]) q o, map_zero]
  refine ⟨n, ⟨fun i => theta_polynomial_criterion e (β *ᵥ Pi.single i 1), fun i => theta_polynomial_criterion e ((local_matrix_subgroup D ℚ - β * e.α) *ᵥ Pi.single i 1), ad_intertwine_mul_vec μ, is_admissible_matrix.local_component_lifting (e.σ μ).1,
    Fintype.linearIndependent_iff.2 fun c o => congrFun (?_ : c = 0), fun i j => ?_, fun _ => (translated_form_symmetric e x _).2.1, fun _ => (translated_form_symmetric e x _).2.1,
    fun _ => ⟨fun _ => map_zeta_ratio_inv_action _ _ (a.image_mem_zero_grade _), fun _ => map_zeta_ratio_inv_action _ _ (z0 _)⟩, (derivation_tower_empty_tail e m).1.1.2, (((x.G.f.coefficient_norm_1 g).1 _ (derivation_tower_empty_tail e m).1.1.2).2.2.2.2 _).2 (eq_of_rat_linear_forms fun φ => ?_)⟩,
    (le_of_add_le_left admissible_polynomial_family_estimate).trans ((s.up (i := 0)).trans l), (o097893 s _ _).trans l, fun i => curve_point_vanishing_of_fiber_hypotheses _ ⟨exists_uniform_bound_of_small_sq_integral s _⟩, fun i => curve_point_vanishing_of_fiber_hypotheses _ ⟨exists_uniform_bound_of_small_sq_integral s _⟩⟩
  · rw [cont_diff_at_smul_fderiv_apply] at o
    have := congrArg (e.α *ᵥ ·) (f (β *ᵥ c - exists_ring_maps_with_nilpotent_images D ℚ (β *ᵥ c) • D.w) (sub_mem (S := Submodule ℚ _) (a.image_mem_zero_grade c) ((G D ℚ 0).smul_mem _ wei_121)) ?_)
    · simpa [mulVec_sub, mulVec_smul, localize_at_element e, a.inv] using this
    rintro p (q | q) <;> rw [ad_sub_1, ad_smul_of_comm_ring, sub_mulVec, smul_mulVec, show ad D.L ℚ D.w *ᵥ p = _ from q]
    · have i : _ ∈ G D ℚ 1 := sub_mem (ad_mem_add_grade (j := 0) (k := 1) (a.image_mem_zero_grade c) q) ((G D ℚ 1).smul_mem (exists_ring_maps_with_nilpotent_images D ℚ (β *ᵥ c)) q)
      rw [Nat.cast_one, one_smul]
      refine e.inj.2.1 _ ((pow_ratio_bounds_of_mul_eq e x i).trans ?_) (mul_vec_eq_zero_of_higher_grade e i)
      rw [rat_matrix_base_change_self, ← measure_estimate_of_continuous_graph e x h₀ _ (matrix_actions_of_mem_middle q).1, o]
      simpa using (scale_common_denominator x 0 0 0 0 0).symm
    · rw [refinement_smul_identity (nhds_within_eq_of_generation_bounds h) _ q, smul_smul, mul_comm, Nat.cast_ofNat, sub_self]
  · rw [exists_integral_commutator_expansion, hm, ← cont_diff_at_smul_fderiv_apply]
    simp [ad, Pi.single_apply]
  · have p : ∀ {k} (c : complex_coordinate_condition k ℝ) (M : Fin k → SiegelGeometry.upper_half_plane_relation g ℚ), (∑ i, c i • minpoly_eq_of_monic_irreducible ℝ (M i)).map φ = ∑ i, (φ ∘ c) i • M i := fun c M =>
      (map_sum φ.mapMatrix _ _).trans (Finset.sum_congr rfl fun i _ => map_smul_rat_matrix φ _ _)
    refine .trans ?_ (map_theta_polynomial (e := e) x m φ).symm
    rw [Matrix.map_add _ φ.map_add, Finset.smul_sum]
    simp only [smul_smul]
    refine (congrArg₂ _ (p ((2 : ℝ) • B.D.y₀) _) (p _ _)).trans ?_
    rw [cont_diff_at_smul_fderiv_apply, cont_diff_at_smul_fderiv_apply, ← o, ← matrix_mul_vec_eq_twice_component e m, map_sum_mul_of_mem_subfield, ← map_add, sub_mulVec, mulVec_mulVec, add_sub_cancel, (coordinate_components_invariant_1 e x _).1]
end ArithmeticAlgebra.E
