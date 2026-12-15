import P.ExistsResidueSpecialization_M45429

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.LocalMatrixAlgebraData
open Matrix finite_scale_index.L finite_scale_index.polynomial_differentiation_condition_1 finite_scale_index.polynomial_differentiation_condition_1.A finite_scale_index.polynomial_differentiation_condition_1.U finite_scale_index.is_adjoint_weight_basis.Int_101 Submodule
open analytic_matrix_data.MatrixNorms (ind_102 base_point_mem_1 completion_limit_of_lie_relations has_deriv_at_linear_exp_action)
open W (matrix_sequence_congruence bifiltration_and_deriv_compatibility_of_over aeval_eq_zero_iff_of_prime_relation valuative_differential_condition bounded_presentation_embedding rational_matrix_bound_2 determinant_product_equations WronskianValuationBounds GermExpressionBound ThetaLevelHypotheses BoundedCentralizerWitness SubspaceDivisorData)
open N.A (ApproximateQuadraticForm LocalProjectiveCoordinates approximate_quadratic_form_smul_diag)
open N.monodromy_comparison_condition (valuation_specialization_of_integral_generator coordinate_field_condition_matrix quotient_mk_eq_of_eventually_eq)
open NormedSpace (exp)
open scoped N.monodromy_comparison_condition
section
variable {D₀ H₀ D H : IsHypersurfacePresentation} {t₀ : transform_compatible D₀.n ℚ} {φ₀ : Matrix (Fin D₀.n) (Fin H₀.n) ℚ} {h_loc_16503 : Matrix (Fin H₀.n) (Fin D₀.n) ℚ} {c₀ : complex_coordinate_condition D₀.n ℝ}
  {q : ℚ} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {l π : transform_compatible D.n ℚ} {N X : ℕ} {φ : Matrix (Fin D.n) (Fin H.n) ℚ}
  {ψ : Matrix (Fin H.n) (Fin D.n) ℚ}
theorem symmetric_matrix_zero_of_invariant_zero {n : ℕ} : Function.Injective (cartier_operator_of_perfect_field (n := n)) := fun _ _ e => funext fun i => Rat.cast_injective (congrFun e i)
theorem exists_common_matrix_denominator {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℚ) : ∃ N, rational_matrix_bound_2 N A := ⟨_, _, Finset.prod_pos fun p _ => (A p.1 p.2).pos, le_rfl,
  fun i j => Finset.dvd_prod_of_mem (fun p : Fin a × Fin b => (A p.1 p.2).den) (Finset.mem_univ (i, j))⟩
theorem subalgebra_compatible_of_orthogonal {a b : ℕ} {A : Matrix (Fin a) (Fin b) ℚ} {k : ℕ} (p : 0 < k) (l : k ≤ N) (h : ∀ x, ∃ y, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero y = (k : ℚ) • A *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero x) :
    rational_matrix_bound_2 N A := projection_denominator_iff.2 ⟨k, p, l, fun i j => let ⟨y, e⟩ := h (Pi.single j 1)
  Subring.mem_bot.2 ⟨y i, (congrFun e i).trans (by rw [residue_operator_single_one]; simp)⟩⟩
theorem trace_projected_ad_mul_ad (h : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) (e : ψ * φ = 1) (q : ℚ) (u v) :
    ((1 - q • (φ * ψ)) * ad D.L ℚ (φ *ᵥ u) * ad D.L ℚ (φ *ᵥ v)).trace = u ⬝ᵥ (φᵀ * scaled_mul_mem_filtration D.L ℚ * φ - q • scaled_mul_mem_filtration H.L ℚ) *ᵥ v := by
  rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
    dot_killing_mul_vec_eq_trace_2, dot_killing_mul_vec_eq_trace_2, sub_mul, sub_mul, trace_sub, one_mul, smul_mul_assoc, smul_mul_assoc, trace_smul, Matrix.mul_assoc φ,
    Matrix.mul_assoc φ, trace_mul_comm φ, Matrix.mul_assoc _ _ φ, ← h, ← Matrix.mul_assoc, Matrix.mul_assoc ψ, ← h, ← Matrix.mul_assoc, e, one_mul]
theorem trace_ad_mul_ad_eq_dot_product (A B : transform_compatible D.n ℚ) (u v) : (1 * ad D.L ℚ (A *ᵥ u) * ad D.L ℚ (B *ᵥ v)).trace = u ⬝ᵥ (Aᵀ * scaled_mul_mem_filtration D.L ℚ * B) *ᵥ v := by
  rw [one_mul, ← dot_killing_mul_vec_eq_trace_2, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose]
variable (Y : ScaledAdjointPair_1 D₀ H₀ t₀ φ₀ h_loc_16503 c₀ q)
section
include Y
theorem ScaledAdjointPair_1.exists_denominator_dual_derivation_basis : ∀ ω ∈ matrix_sequence_congruence D₀, ω * (φ₀ * h_loc_16503) = φ₀ * h_loc_16503 * ω := fun ω w => by
  obtain ⟨ω', w', e⟩ := Y.S.exists_common_valuation_denominator.1 ω w
  rw [← Matrix.mul_assoc, e, Matrix.mul_assoc, Matrix.mul_assoc, exists_spanning_families_of_power_bound Y.q0.ne' Y.p (Int_101.conjugate_commutation_criterion w).scaled_mul_mem_filtration (Int_101.conjugate_commutation_criterion w').scaled_mul_mem_filtration e]
theorem ScaledAdjointPair_1.bounded_complexity_polynomial_locus : ∃ R : ℕ, c₀ ∈ span ℝ (integral_matrix_candidates D₀ t₀ R) := by
  have : c₀ ∈ derivation_residue_set (finite_scale_index.N.monodromy_comparison_condition.exists_subst_hom_preserving_constant (hypersurface_coefficient_family D₀ t₀)) := mem_real_span_of_rational_duals.2 fun f => ⟨(lifted_matrix_mul_vec _ _).trans (congrArg cartier_operator_of_perfect_field ((linear_map_comp_rat_mul_vec f _ _).symm.trans (congrArg _ Y.map_ring_bifiltration_exp_mul_exp))),
    fun a e => is_term_fintype_sum (ad_mem_of_mem_derivation_residue (W := ⊥) (fun a e => (real_ad_rat _ a).trans ((congrArg cartier_operator_of_perfect_field ((linear_map_ad_mul_vec f c₀ a).symm.trans (congrArg _ (Y.bracket_eq_zero_of_fixed
      ((lifted_matrix_mul_vec _ a).trans (congrArg cartier_operator_of_perfect_field e)))))).trans (funext fun i => by simp [cartier_operator_of_perfect_field]))) a (eq_of_small_weighted_congruence e))⟩
  clear Y
  induction this using span_induction with
  | zero => exact ⟨0, zero_mem _⟩
  | smul _ _ _ a => exact a.imp fun _ => smul_mem _ _
  | add _ _ _ _ a b => exact let ⟨i, a⟩ := a; let ⟨j, b⟩ := b; ⟨_, add_mem (candidate_span_mono (le_max_left i j) a) (candidate_span_mono (le_max_right i j) b)⟩
  | mem _ a =>
    obtain ⟨z, a, rfl⟩ := a
    obtain ⟨k, com_109, -, e⟩ := rational_cast_mul_vec_eq (exists_common_matrix_denominator (diagonal z)).choose_spec
    exact ⟨_, (smul_mem_iff _ (Nat.cast_ne_zero.2 com_109.ne' : (k : ℝ) ≠ 0)).1 (subset_span ⟨(e 1).imp fun y e => (congrArg cartier_operator_of_perfect_field e).trans
      (funext fun i => by simp [cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, mulVec_diagonal]), smul_mem _ _ a, Nat.le_ceil _⟩)⟩
end
variable (tt : t₀ * t₀ = 1) (s₀ : valuative_differential_condition D₀) (s : valuative_differential_condition D) (b : bounded_presentation_embedding D₀ D ι N X) (xl : IntegralMatrixLift ι l t₀) (tripotent_period_estimate : IntegralMatrixLift ι π (φ₀ * h_loc_16503))
include tt
theorem commuting_period_relation (v) : exists_positive_trace_ratio t₀ *ᵥ exists_positive_trace_ratio (1 + t₀) *ᵥ v = exists_positive_trace_ratio (1 + t₀) *ᵥ v := by rw [mulVec_mulVec, ← matrix_transform_mul_1, mul_add, mul_one, tt, add_comm]
include b xl
theorem transformed_vector_mem {a} (h : cartier_operator_of_perfect_field a ∈ hypersurface_coefficient_family D₀ t₀) : exists_positive_trace_ratio ι *ᵥ cartier_operator_of_perfect_field a ∈ hypersurface_coefficient_family D l := ⟨(trace_ratio_mul_vec_comp xl.1 _).trans (congrArg _ h.1), fun v e => by
  have := congrArg (exists_positive_trace_ratio · *ᵥ v) (IntegralMatrixLift.eq b ((IntegralMatrixLift.ad b a).mul (IntegralMatrixLift.tendsto_of_flat_valuation_transfer.add xl)) (IntegralMatrixLift.tendsto_of_flat_valuation_transfer.smul 0) (mul_add_eq_iff_of_lt (minpoly_eq_of_monic_irreducible fun u => by
    rw [matrix_transform_mul_1, ← mulVec_mulVec, ← ad_rat_cast_2, real_matrix_map_smul, Rat.cast_zero, zero_smul, zero_mulVec]; exact is_term_fintype_sum (h.2 _ (commuting_period_relation tt u)))))
  simp only [matrix_transform_mul_1, ← mulVec_mulVec, ← ad_rat_cast_2, ← lifted_matrix_mul_vec, real_matrix_map_smul] at this
  rw [matrix_transfer_add, add_mulVec, trace_ratio_one, one_mulVec, e, Rat.cast_zero, zero_smul, zero_mulVec, ← two_smul ℝ v, mulVec_smul] at this
  exact is_term_fintype_sum ((smul_eq_zero_iff_right two_ne_zero).1 this)⟩
include Y
theorem involution_and_ordered_iso : l * l = 1 ∧ D.OrderedFamilyIso D l := by
  have opposite_eigenvalues_mul_eq_one := IntegralMatrixLift.eq b (xl.mul xl) .tendsto_of_flat_valuation_transfer tt
  have lie_hom_of_commutator : SurjectiveParabolicLieEndomorphism D.L l := fun x => by simpa using IntegralMatrixLift.matrix_lift_compatibility b xl .tendsto_of_flat_valuation_transfer .tendsto_of_flat_valuation_transfer .tendsto_of_flat_valuation_transfer xl xl (fun x => by simpa using Y.i.2.2.1 x) x
  have m := b.2.2.2.1 _ (Y.pow_mul_mem_of_span_mul_le base_point_mem_1).1
  exact ⟨opposite_eigenvalues_mul_eq_one, exists_adjoin_coeffs_of_valuation_cover.2 (.of_mul_eq_one _ opposite_eigenvalues_mul_eq_one), rfl, lie_hom_of_commutator, fun y => completion_limit_of_lie_relations (g := exists_positive_trace_ratio l) (trace_ratio_intertwines_ad lie_hom_of_commutator) (g' := exists_positive_trace_ratio l) (by rw [← matrix_transform_mul_1, opposite_eigenvalues_mul_eq_one, trace_ratio_one]) m
    (Set.mem_of_eq_of_mem ((trace_ratio_mul_vec_comp xl.1 _).trans (congrArg _ (Y.pow_mul_mem_of_span_mul_le base_point_mem_1).2)) m)⟩
include tripotent_period_estimate in
theorem period_domain_galois_compatibility (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (sp : fib_100.tagged_matrix_inverse_separation_condition) : ∃ (H : IsHypersurfacePresentation) (φ : Matrix (Fin D.n) (Fin H.n) ℚ) (ψ : Matrix (Fin H.n) (Fin D.n) ℚ),
    φ * ψ = π ∧ ψ * φ = 1 ∧ rational_matrix_bound_2 1 φ ∧ (∀ k N (B : Matrix (Fin H.n) (Fin k) ℚ), rational_matrix_bound_2 N (φ * B) → rational_matrix_bound_2 N B) ∧
    (∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ ∧ ad D.L ℝ (exists_positive_trace_ratio ι *ᵥ c₀) *ᵥ cartier_operator_of_perfect_field (φ *ᵥ x) = 0) ∧
    exists_positive_trace_ratio φ *ᵥ H.y₀ = exists_positive_trace_ratio ι *ᵥ exists_positive_trace_ratio φ₀ *ᵥ H₀.y₀ ∧ (fun x => aeval_eq_zero_iff_of_prime_relation φ x + exists_positive_trace_ratio ι *ᵥ c₀) '' H.X = ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l) := by
  have pf : φ₀ * h_loc_16503 * φ₀ = φ₀ := by rw [Matrix.mul_assoc, Y.coordinate_reduction_hom, Matrix.mul_one]
  have pp := IntegralMatrixLift.eq b (tripotent_period_estimate.mul tripotent_period_estimate) tripotent_period_estimate (by rw [← Matrix.mul_assoc, pf])
  have lp := IntegralMatrixLift.eq b (xl.mul tripotent_period_estimate) tripotent_period_estimate (by rw [← Matrix.mul_assoc, Y.coordinate_reduction_map])
  have coordinate_ratio_bound := IntegralMatrixLift.matrix_lift_compatibility b tripotent_period_estimate tripotent_period_estimate (IntegralMatrixLift.tendsto_of_flat_valuation_transfer.add xl) .tendsto_of_flat_valuation_transfer tripotent_period_estimate (IntegralMatrixLift.tendsto_of_flat_valuation_transfer.add xl) fun x => mul_add_eq_iff_of_lt (minpoly_eq_of_monic_irreducible fun v => by
    simp only [one_mul, matrix_transform_mul_1, ← mulVec_mulVec, ← ad_rat_cast_2, ← lifted_matrix_mul_vec]
    rw [ad_mul_vec_eq_neg_swap, show ad D₀.L ℝ _ *ᵥ _ = _ from Y.lie_bracket_matrix_intertwine (commuting_period_relation tt v) _, ← mulVec_neg, Y.intertwine_and_conjugate_hom])
  have automorphy_factor_ne_zero_of_iso : ∀ v ∈ LinearMap.range π.mulVecLin, ∀ a, l *ᵥ a = a → ad D.L ℚ v *ᵥ a ∈ LinearMap.range π.mulVecLin := by
    rintro _ ⟨u, rfl⟩ a e
    have := congrArg (· *ᵥ a) (coordinate_ratio_bound u)
    simp only [← mulVec_mulVec, add_mulVec, one_mulVec, e, ← two_smul ℚ a, mulVec_smul] at this
    exact ⟨_, smul_right_injective _ two_ne_zero this⟩
  have ad_intertwine_mul_vec : ∀ v ∈ derivation_residue_set (LinearMap.range π.mulVecLin), ∀ a, exists_positive_trace_ratio l *ᵥ a = a → ⁅a, v⁆ ∈ derivation_residue_set (LinearMap.range π.mulVecLin) := fun v m a e =>
    lie_skew a v ▸ neg_mem (ad_mem_of_rational_generators (fun v m a e => rational_cast_mem_real_span (automorphy_factor_ne_zero_of_iso v m a e)) v m a (eq_of_small_weighted_congruence e))
  have fr : ∀ v ∈ derivation_residue_set (LinearMap.range π.mulVecLin), exists_positive_trace_ratio l *ᵥ v = v := fun v m => by
    obtain ⟨u, rfl⟩ := mem_range_residue_iff.1 m
    rw [mulVec_mulVec, ← matrix_transform_mul_1, lp]
  obtain ⟨x₀, x1, deformed_anticommutator, cubic_parameter_bound⟩ : ∃ x ∈ D.X, exists_positive_trace_ratio l *ᵥ x = x ∧ x = exists_positive_trace_ratio ι *ᵥ exists_positive_trace_ratio φ₀ *ᵥ H₀.y₀ + exists_positive_trace_ratio ι *ᵥ c₀ :=
    ⟨_, b.2.2.2.1 _ (Y.pow_mul_mem_of_span_mul_le base_point_mem_1).1, (trace_ratio_mul_vec_comp xl.1 _).trans (congrArg _ (Y.pow_mul_mem_of_span_mul_le base_point_mem_1).2), mulVec_add _ _ _⟩
  have prime_dvd_of_deriv_eq_zero_of_residue_eq_zero : exists_positive_trace_ratio ι *ᵥ c₀ ∈ hypersurface_coefficient_family D l := (span_le (p := (hypersurface_coefficient_family D l).comap (exists_positive_trace_ratio ι).mulVecLin)).2 (by
    rintro _ ⟨⟨_, rfl⟩, a, -⟩; exact transformed_vector_mem tt b xl a) Y.bounded_complexity_polynomial_locus.choose_spec
  generalize exists_positive_trace_ratio ι *ᵥ c₀ = c at cubic_parameter_bound prime_dvd_of_deriv_eq_zero_of_residue_eq_zero
  have exists_spanning_field_generators : D.lie_subspace_compatible (LinearMap.range π.mulVecLin) x₀ := ⟨x1, fun v m a k => automorphy_factor_ne_zero_of_iso v m a (symmetric_matrix_zero_of_invariant_zero ((lifted_matrix_mul_vec _ _).symm.trans (fr _ (rational_cast_mem_real_span k)))),
    fun v m => ad_intertwine_mul_vec _ (rational_cast_mem_real_span m) _ deformed_anticommutator⟩
  have mU : ∀ ω ∈ matrix_sequence_congruence D, ∀ a, ω *ᵥ ι *ᵥ φ₀ *ᵥ a ∈ LinearMap.range π.mulVecLin := fun ω w a =>
    ⟨_, (tripotent_period_estimate.aeval_preserves_congruence w _).trans (by rw [mulVec_mulVec a, pf])⟩
  have aev_100 : D.aev_100 (LinearMap.range π.mulVecLin) = _ := le_antisymm (span_le.2 fun _ ⟨u, p, v, r, e⟩ => e ▸ exists_spanning_field_generators.2.1 u p v r) (by
    rintro _ ⟨v, rfl⟩
    refine gen b (P := (D.aev_100 _).comap π.mulVecLin) (fun ω w x => show π *ᵥ _ ∈ D.aev_100 _ from ?_) v
    rw [tripotent_period_estimate.aeval_preserves_congruence w, ← mulVec_mulVec]
    refine (span_le (p := (D.aev_100 _).comap (ω.mulVecLin ∘ₗ ι.mulVecLin ∘ₗ φ₀.mulVecLin))).2 ?_ ((derivation_top_eq_top Y.S.hom.1).ge (mem_top (x := h_loc_16503 *ᵥ x)))
    rintro _ ⟨u, -, v, -, rfl⟩
    refine subset_span ⟨_, mU ω w u, _, mU 1 con_100 v, show ω *ᵥ ι *ᵥ φ₀ *ᵥ _ = _ from ?_⟩
    rw [mulVec_mulVec v, (Y.S.hom.2.2 u).1, ← mulVec_mulVec, mulVec_mulVec _ ι, b.2.2.1, ← mulVec_mulVec, (Int_101.conjugate_commutation_criterion w).ad, one_mulVec,
      ← mulVec_mulVec])
  obtain ⟨H, Φ, ist_101, ite_101, ite_102, fou_104⟩ := Top.IntegralMatrices_2.exists_injective_intertwiner count_le_succ_height_mul_pi sp exists_spanning_field_generators aev_100
  have log_104 := (Top.IntegralMatrices_2.map_frobenius_matrix_equation ite_102).trans (LinearMap.range_eq_map _).symm
  have inj : Function.Injective (finite_type_countable_fibre_relations Φ).mulVec := LinearMap.ker_eq_bot.1 (Top.IntegralMatrices_2.ker_mul_vec_eq_bot ist_101)
  choose f e using fun j => log_104.le ⟨Pi.single j 1, rfl⟩
  have e1 : finite_type_countable_fibre_relations Φ * (of f)ᵀ = π := Matrix.ext fun i j => (congrFun (e j) i).trans (by simp)
  have h := Top.IntegralMatrices_2.map_mul_ad_eq_ad_mul ite_101 ℚ
  have m : ∀ u, exists_positive_trace_ratio (finite_type_countable_fibre_relations Φ) *ᵥ u ∈ derivation_residue_set (LinearMap.range π.mulVecLin) := fun u => log_104 ▸ mem_range_residue_iff.2 ⟨u, rfl⟩
  have mem_prime_ideal_iff_dvd : exists_positive_trace_ratio ι *ᵥ exists_positive_trace_ratio φ₀ *ᵥ H₀.y₀ ∈ derivation_residue_set (LinearMap.range π.mulVecLin) := mem_range_residue_iff.2 ⟨_, (trace_ratio_mul_vec_comp tripotent_period_estimate.1 (exists_positive_trace_ratio φ₀ *ᵥ H₀.y₀)).trans
    (by rw [mulVec_mulVec H₀.y₀ (exists_positive_trace_ratio (φ₀ * h_loc_16503)), ← matrix_transform_mul_1, pf])⟩
  have frame_residual : exists_positive_trace_ratio (finite_type_countable_fibre_relations Φ) *ᵥ H.y₀ = exists_positive_trace_ratio ι *ᵥ exists_positive_trace_ratio φ₀ *ᵥ H₀.y₀ := (sub_eq_zero.1 (Top.IntegralMatrices_2.eq_zero_of_mem_both_residue_sets sp exists_spanning_field_generators aev_100 (sub_mem mem_prime_ideal_iff_dvd (m H.y₀))
    (mem_centralizer_iff_ad_mul_vec_eq_zero.2 fun v k => by
      obtain ⟨u, rfl⟩ := mem_range_residue_iff.1 (log_104 ▸ k :)
      refine (add_zero _).symm.trans ((congrArg _ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.2 _ (fr _ k)).symm).trans ((mulVec_add _ _ _).symm.trans
        (is_term_fintype_sum ((mulVec_mulVec _ _ _).trans ?_))))
      rw [sub_add_eq_add_sub, ← cubic_parameter_bound, Top.IntegralMatrices_2.representation_cast_eq, fou_104, zero_mulVec]))).symm
  have ex : ∀ v, exp (ad D.L ℝ (exists_positive_trace_ratio (finite_type_countable_fibre_relations Φ) *ᵥ v)) *ᵥ x₀ = exists_positive_trace_ratio (finite_type_countable_fibre_relations Φ) *ᵥ exp (ad H.L ℝ v) *ᵥ H.y₀ + c := fun v => by
    rw [cubic_parameter_bound, mulVec_add, ← frame_residual, exp_mul_vec_intertwine (trace_ratio_intertwines_ad h v), sub_eq_zero.1 (fib_100.MatrixNorm_1.exp_div_mem_ball (V := ⊥) (fun _ z => by
      rw [(mem_bot ℝ).1 z, mulVec_zero]; rfl) (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.2 _ (fr _ (m v))))]
  refine ⟨H, finite_type_countable_fibre_relations Φ, _, e1, analytic_growth_of_local_bounds inj (minpoly_eq_of_monic_irreducible fun u => ?_), aeval_mul_pow_mem_int_range _, fun k N B d => ?_, fun x => ⟨h x, lifted_matrix_mul_vec _ x ▸ is_term_fintype_sum (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.2 _ (fr _ (m _)))⟩,
    frame_residual, Set.Subset.antisymm ?_ fun x a => ?_⟩
  · obtain ⟨w, k⟩ := log_104.ge ⟨u, rfl⟩
    rw [← Matrix.mul_assoc, e1, Matrix.mul_one, ← mulVec_mulVec, ← show π *ᵥ w = finite_type_countable_fibre_relations Φ *ᵥ u from k, mulVec_mulVec, pp]
  · obtain ⟨k, com_109, shifted_commutator_sandwich_eq_zero, d⟩ := rational_cast_mul_vec_eq d
    refine subalgebra_compatible_of_orthogonal com_109 shifted_commutator_sandwich_eq_zero fun x => ?_
    obtain ⟨y, d⟩ := d x
    rw [← mulVec_mulVec, ← mulVec_smul] at d
    obtain ⟨z, rfl⟩ := (ite_102 y).1 (log_104.ge ⟨_, d.symm⟩)
    exact ⟨z, inj (Eq.trans (funext fun i => by simp [finite_scale_index.prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, mulVec, dotProduct]) d)⟩
  · rintro _ ⟨y, k, rfl⟩
    obtain ⟨v, -, rfl, -⟩ := exists_polynomial_inverse_family base_point_mem_1 k
    exact ⟨(ex v ▸ exp_ad_mem _ x1 :), (mulVec_add _ _ _).trans (congrArg₂ _ (fr _ (m _)) prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.1)⟩
  obtain ⟨v, p, rfl, k⟩ := exists_polynomial_inverse_family x1 a.1
  have shifted_commutator_sandwich_eq_zero : ⁅x₀, v⁆ ∈ derivation_residue_set (LinearMap.range π.mulVecLin) := by
    have := k _ (finite_family_of_ordered_iso_1 (involution_and_ordered_iso Y tt b xl).2) a.2 deformed_anticommutator
    rw [← lie_skew, cubic_parameter_bound, lie_add, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.2 v this, add_zero, ← frame_residual]
    exact neg_mem (ad_intertwine_mul_vec _ (m _) _ this)
  obtain ⟨u, rfl⟩ := mem_range_residue_iff.1 (log_104 ▸ (show -⁅x₀, ⁅x₀, v⁆⁆ = v by
    linear_combination (norm := module) (-2⁻¹ : ℝ) • ((auxiliary_minor_bound D).exists_rational_intertwiner_of_weight_vanishing x₀ v).symm.trans p) ▸ neg_mem (ad_intertwine_mul_vec _ shifted_commutator_sandwich_eq_zero _ deformed_anticommutator) :)
  exact ⟨_, exp_ad_mem u base_point_mem_1, (ex u).symm⟩
end
variable {D₀ H₀ D H : IsHypersurfacePresentation} {t₀ : transform_compatible D₀.n ℚ} {φ₀ : Matrix (Fin D₀.n) (Fin H₀.n) ℚ} {h_loc_16503 : Matrix (Fin H₀.n) (Fin D₀.n) ℚ} {c₀ : complex_coordinate_condition D₀.n ℝ}
  {q : ℚ} {ι : Matrix (Fin D.n) (Fin D₀.n) ℚ} {l π : transform_compatible D.n ℚ} {N X : ℕ} {φ : Matrix (Fin D.n) (Fin H.n) ℚ}
  {ψ : Matrix (Fin H.n) (Fin D.n) ℚ}
theorem real_mul_vec_injective_of_full_rank {a b : ℕ} {A : Matrix (Fin a) (Fin b) ℚ} (h : A.rank = b) : Function.Injective (exists_positive_trace_ratio A).mulVec :=
  Top.IntegralMatrices_2.real_mul_vec_injective_of_full_rank (LinearMap.ker_eq_bot.2 (exi_111.1 h))
theorem exists_uniform_etale_bound (Y : ScaledAdjointPair_1 D₀ H₀ t₀ φ₀ h_loc_16503 c₀ q) (tt : t₀ * t₀ = 1) (s₀ : valuative_differential_condition D₀) (s : valuative_differential_condition D) (b : bounded_presentation_embedding D₀ D ι N X) (xl : IntegralMatrixLift ι l t₀)
    (tripotent_period_estimate : IntegralMatrixLift ι (φ * ψ) (φ₀ * h_loc_16503)) (e2 : ψ * φ = 1)
    (hm : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ ∧ ad D.L ℝ (exists_positive_trace_ratio ι *ᵥ c₀) *ᵥ cartier_operator_of_perfect_field (φ *ᵥ x) = 0)
    (frame_residual : exists_positive_trace_ratio φ *ᵥ H.y₀ = exists_positive_trace_ratio ι *ᵥ exists_positive_trace_ratio φ₀ *ᵥ H₀.y₀) (prime_degree_bounds_map_cast_int_matrix : (fun x => aeval_eq_zero_iff_of_prime_relation φ x + exists_positive_trace_ratio ι *ᵥ c₀) '' H.X = ThetaLevelHypotheses D (bifiltration_and_deriv_compatibility_of_over l)) :
    ScaledAdjointPair_1 D H l φ ψ (exists_positive_trace_ratio ι *ᵥ c₀) q ∧ φ * (ψ * ι * φ₀) = ι * φ₀ ∧
      ∀ N' X' : ℕ, rational_matrix_bound_2 N' (ψ * ι * φ₀) → |(scaled_mul_mem_filtration H.L ℤ).det| ≤ X' → bounded_presentation_embedding H₀ H (ψ * ι * φ₀) N' X' := by
  have f1 : ∀ u, ψ *ᵥ φ *ᵥ u = u := fun u => by rw [mulVec_mulVec, e2, one_mulVec]
  have inj : Function.Injective φ.mulVec := Function.LeftInverse.injective f1
  have pf : φ * ψ * φ = φ := by rw [Matrix.mul_assoc, e2, Matrix.mul_one]
  have spe_100 : φ * (ψ * ι * φ₀) = ι * φ₀ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, tripotent_period_estimate.1, Matrix.mul_assoc, Matrix.mul_assoc, Y.coordinate_reduction_hom, Matrix.mul_one]
  have k : φᵀ * scaled_mul_mem_filtration D.L ℚ * φ = q • scaled_mul_mem_filtration H.L ℚ := sub_eq_zero.1 (exists_endomorphism_of_transcendence_basis fun u v => by
    have := trace_vanishing_transfer b s₀ s (IntegralMatrixLift.tendsto_of_flat_valuation_transfer.fg_adjoin_and_is_transcendence_basis (tripotent_period_estimate.smul q)) tripotent_period_estimate tripotent_period_estimate (fun x y => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, trace_projected_ad_mul_ad (fun x => (Y.S.hom.2.2 x).1) Y.coordinate_reduction_hom, Y.k]; simp) (φ *ᵥ u) (φ *ᵥ v)
    rw [mulVec_mulVec, mulVec_mulVec, pf, trace_projected_ad_mul_ad (fun x => (hm x).1) e2] at this
    simpa using this)
  have p : q • scaled_mul_mem_filtration H.L ℚ * ψ = φᵀ * scaled_mul_mem_filtration D.L ℚ := by
    have := congrArg (φᵀ * ·) (exists_endomorphism_of_transcendence_basis (B := 0) fun u v => (trace_ad_mul_ad_eq_dot_product _ _ u v).symm.trans ((trace_vanishing_transfer b s₀ s .tendsto_of_flat_valuation_transfer tripotent_period_estimate (IntegralMatrixLift.tendsto_of_flat_valuation_transfer.fg_adjoin_and_is_transcendence_basis tripotent_period_estimate) (fun x y => by
      rw [trace_ad_mul_ad_eq_dot_product, transpose_mul, Matrix.mul_assoc h_loc_16503ᵀ, ← Y.p, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_sub, ← Matrix.mul_assoc h_loc_16503, Y.coordinate_reduction_hom]
      simp) u v).trans (by simp)))
    simp only [← Matrix.mul_assoc, ← transpose_mul, pf, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_zero, k] at this
    exact (sub_eq_zero.1 this).symm
  have c1 : ∀ ω ∈ matrix_sequence_congruence D, ω * φ = φ * (ψ * ω * φ) := fun ω w => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← tripotent_period_estimate.2 ω w, Matrix.mul_assoc, pf]
  have c2 : ∀ ω ∈ matrix_sequence_congruence D, ψ * ω * φ ∈ matrix_sequence_congruence H := fun ω w z => analytic_growth_of_local_bounds inj (by
    rw [← Matrix.mul_assoc, ← c1 ω w, Matrix.mul_assoc, (hm z).1, ← Matrix.mul_assoc, w, ← Matrix.mul_assoc φ, (hm z).1,
      Matrix.mul_assoc _ φ, ← c1 ω w, Matrix.mul_assoc])
  generalize ψ * ι * φ₀ = ι' at spe_100
  have finite_prime_condition_of_max_valuation_diff : ∀ u, φ *ᵥ ι' *ᵥ u = ι *ᵥ φ₀ *ᵥ u := fun u => by rw [mulVec_mulVec, spe_100, mulVec_mulVec]
  have hg : ∀ P : RootCorootAxioms H.n, (∀ ω ∈ matrix_sequence_congruence D, ∀ x, (ψ * ω * φ) *ᵥ ι' *ᵥ x ∈ P) → ∀ v, v ∈ P := fun P h v =>
    f1 v ▸ gen b (P := P.comap ψ.mulVecLin) (fun ω w x => show ψ *ᵥ _ ∈ P by
      rw [← f1 (ψ *ᵥ _), mulVec_mulVec _ φ, tripotent_period_estimate.aeval_preserves_congruence w, ← mulVec_mulVec, ← finite_prime_condition_of_max_valuation_diff]
      simpa only [← mulVec_mulVec] using h ω w _) (φ *ᵥ v)
  have eval_eq_zero_of_aeval_eq_zero_of_indep : ∀ N' X' : ℕ, rational_matrix_bound_2 N' ι' → |(scaled_mul_mem_filtration H.L ℤ).det| ≤ X' → bounded_presentation_embedding H₀ H ι' N' X' := fun N' X' d o => ⟨d,
    exi_111.2 fun u v e => exi_111.1 Y.S.hom.2.1 (exi_111.1 b.2.1 (by rw [← finite_prime_condition_of_max_valuation_diff, ← finite_prime_condition_of_max_valuation_diff]; exact congrArg _ e)), fun x => analytic_growth_of_local_bounds inj (by
      rw [← Matrix.mul_assoc, spe_100, Matrix.mul_assoc, (Y.S.hom.2.2 x).1, ← Matrix.mul_assoc, b.2.2.1, ← Matrix.mul_assoc φ, (hm _).1,
        Matrix.mul_assoc _ φ, spe_100, finite_prime_condition_of_max_valuation_diff, Matrix.mul_assoc]), fun y m => by
      obtain ⟨y', m', e⟩ := prime_degree_bounds_map_cast_int_matrix.ge ⟨b.2.2.2.1 _ (Y.pow_mul_mem_of_span_mul_le m).1, (trace_ratio_mul_vec_comp xl.1 _).trans (congrArg _ (Y.pow_mul_mem_of_span_mul_le m).2)⟩
      exact (real_mul_vec_injective_of_full_rank (exi_111.2 inj) ((add_right_cancel (e.trans (mulVec_add _ _ _))).trans (by
        change exists_positive_trace_ratio ι *ᵥ _ = exists_positive_trace_ratio φ *ᵥ exists_positive_trace_ratio ι' *ᵥ y
        rw [mulVec_mulVec, mulVec_mulVec, ← matrix_transform_mul_1, ← matrix_transform_mul_1, spe_100])) ▸ m' :), o,
    fun v _ => hg _ (fun ω w x => subset_span (by exact ⟨_, x, c2 ω w, rfl⟩)) v⟩
  have curve_point_vanishing_of_fiber_hypotheses : ∀ ω' ∈ matrix_sequence_congruence H, ∃ ω ∈ matrix_sequence_congruence D, ω * φ = φ * ω' := fun ω' w' => by
    have b' := eval_eq_zero_of_aeval_eq_zero_of_indep _ _ (exists_common_matrix_denominator ι').choose_spec (Int.natCast_natAbs _).ge
    obtain ⟨x, σ, x0, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := exists_branched_fibers_and_pullback Y.S.hom.1
    obtain ⟨t, t1, t2, -⟩ := (Int_101.ext Y.S.hom.1 s1).choose_spec H ι' _ _ b'
    obtain ⟨ω, w, e⟩ := hg (((coordinate_sublattice_2 D).toSubmodule.map (ψ.mulVecLin ∘ₗ toLin'.toLinearMap.flip (φ *ᵥ ι' *ᵥ x))).comap t.mulVecLin)
      (fun ω w z => by
      obtain ⟨α, a, a1⟩ := mul_vec_eq_zero_of_det_ne_zero z
      obtain ⟨α', a', a2⟩ := Y.S.exists_common_valuation_denominator.2 α a
      obtain ⟨β, a, a3⟩ := commute_of_centralizer s₀ b a'
      refine ⟨_, exists_uniform_bound_of_small_sq_integral.2 (coeff_mul_sub_extremes_mem w a), show ψ *ᵥ (ω * β) *ᵥ _ = t *ᵥ _ from ?_⟩
      rw [IntegralMatrixLift.aeval_preserves_congruence ⟨t1, t2⟩ (c2 ω w), ← a1, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, finite_prime_condition_of_max_valuation_diff, finite_prime_condition_of_max_valuation_diff, mulVec_mulVec _ β, ← a3,
        mulVec_mulVec x φ₀, ← a2, ← mulVec_mulVec, ← mulVec_mulVec]) (ω' *ᵥ ι' *ᵥ x)
    have k := combine_coordinate_families w' (c2 ω (exists_uniform_bound_of_small_sq_integral.1 w))
    refine ⟨ω, exists_uniform_bound_of_small_sq_integral.1 w, (c1 ω (exists_uniform_bound_of_small_sq_integral.1 w)).trans (congrArg _ (sub_eq_zero.1 (lift_unique_of_jacobian b' (fun _ u => (Int_101.conjugate_commutation_criterion u).commute_local_parameter_pow (Int_101.conjugate_commutation_criterion k)) (by simp)
      ((ad_annihilates_of_nilpotent_projection Y.S.hom.1 (fun z => ⟨_, by rw [Matrix.mul_assoc, b'.2.2.1, ← Matrix.mul_assoc, k, Matrix.mul_assoc]⟩) x0 ?_).trans
        (Matrix.zero_mul _).symm))).symm)⟩
    rw [← mulVec_mulVec, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_eq_zero]
    exact (e.trans ((IntegralMatrixLift.aeval_preserves_congruence ⟨t1, t2⟩ w' x).trans (by rw [s2]))).symm
  refine ⟨⟨⟨⟨⟨fun e => Y.S.hom.1.1 (real_mul_vec_injective_of_full_rank Y.S.hom.2.1 (real_mul_vec_injective_of_full_rank b.2.1 (by simp only [← frame_residual, e, mulVec_zero]))), fun U h => ?_⟩, exi_111.2 inj, hm⟩,
    prime_degree_bounds_map_cast_int_matrix, ⟨fun ω w => ⟨_, c2 ω w, c1 ω w⟩, curve_point_vanishing_of_fiber_hypotheses⟩, q, Y.q0, k⟩, (involution_and_ordered_iso Y tt b xl).2, Y.q0, k, p⟩, spe_100, eval_eq_zero_of_aeval_eq_zero_of_indep⟩
  obtain ⟨ρ, r1, r2, add_le_mul_add_div⟩ := proj_comp_smul_add (V := U) fun w m k => symmetric_matrix_zero_of_invariant_zero ((pairing_radical_eq_zero ⟨base_point_mem_1, fun x _ => h x, fun x m => ad_mem_of_rational_generators (U := ⊤)
    (fun a _ x m => rational_cast_mem_real_span (h a x m)) _ mem_derivation_residue_set_top _ (rational_cast_mem_real_span m)⟩ _ (rational_cast_mem_real_span m) (real_pairing_zero_of_rat_pairing_zero k)).trans (funext fun _ => Rat.cast_zero.symm))
  obtain ⟨ω, w, e⟩ := curve_point_vanishing_of_fiber_hypotheses ρ fun z => (add_le_mul_add_div _ (-ad H.L ℚ z) (by rw [transpose_ad_mul_eq_neg_mul_ad, mul_neg]) fun u m =>
    ⟨h z u m, by rw [neg_mulVec]; exact neg_mem (h z u m)⟩).symm
  replace e : ∀ u, ω *ᵥ φ *ᵥ u = φ *ᵥ ρ *ᵥ u := fun u => by rw [mulVec_mulVec, e, mulVec_mulVec]
  refine (eq_or_ne ω 0).imp (fun z => eq_bot_iff.2 fun u m => inj ?_) fun z => eq_top_iff.2 fun u _ =>
    inj (eq_zero_of_commuting_and_kernel s w z (by rw [e, e, r2 _ (r1 u)]) : φ *ᵥ ρ *ᵥ u = φ *ᵥ u) ▸ r1 u
  rw [← r2 u m, ← e, z, zero_mulVec, mulVec_zero]

end finite_scale_index.is_adjoint_weight_basis.LocalMatrixAlgebraData
