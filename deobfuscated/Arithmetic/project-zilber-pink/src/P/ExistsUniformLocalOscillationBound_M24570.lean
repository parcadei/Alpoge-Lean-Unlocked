import P.ExistsNonzeroMinorAndLargerVanish_M81994
import P.ExistsFixedTripotentOfIdempotent_M84990
import P.TransferDerivationBounds_M59510
import P.ExistsBoundedConjugateCocharacter_M64289
import P.NormTorusMapApply_M99163
import P.TrdegOfIndependentCoordinatePolynomial_M92900

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.matrix_analytic_at.has_scaled_derivative_denominators
open Matrix Complex finite_scale_index ArithmeticMatrix.ZeroFreePolydisc
open SiegelGeometry (upper_half_plane_relation WittCoordinateLift PlaceSpecialization complex_of_rooted_direction_system number_field_evaluation_estimate)
open SiegelGeometry.holds_for_admissible_forms (sym scalar_tower_polynomial_comparison)
open is_admissible_matrix (theta_coordinate_value_pow_four_transform bounded_aeval_of_common_denominator is_projective_tensor_power IteratedIdealBounds spe_100 exists_nonzero_twisted_power_sum local_component_lifting elliptic_quotient_parameter is_semisimple_ad_of_commuting idempotent_glue_mul is_admissible_complex_matrix exi_110)
open is_admissible_matrix.subfield_descent (FourierJacobiConditions period_function_space_2 MonodromySubspaceConditions exists_bounded_conjugate_cocharacter exists_galois_equivariant_injection)
variable {n g r M k : ℕ} {𝔲 : is_admissible_matrix.Sub r} {D : ApproximateRootTranslations n} {ρ : complex_coordinate_condition n ℚ →ₗ[ℚ] upper_half_plane_relation (g + r) ℚ} {T : WittCoordinateLift (g + r)} {μ₀ μ s : complex_coordinate_condition n ℂ}
  {m m' : IteratedIdealBounds r ℚ} {f : WittCoordinateLift (g + r) → ℂ}

def bounded_ideal_neighborhood (𝔲 : is_admissible_matrix.Sub r) (m₀ : IteratedIdealBounds r ℚ) (d : ℕ) : Set (IteratedIdealBounds r ℚ) := {m | m.IsSymm ∧ ∀ S ∈ 𝔲, (m * S).trace = d * (m₀ * S).trace}
theorem monodromy_conditions_of_ideal_neighborhood : MonodromySubspaceConditions (bounded_ideal_neighborhood 𝔲 m) := ⟨⟨isSymm_zero, fun S _ => by simp⟩, fun i j a h b h' => ⟨h.1.add h'.1, fun S s => by
  rw [Matrix.add_mul, trace_add, h.2 S s, h'.2 S s, Nat.cast_add, add_mul]⟩⟩
def reindex_sigma_of_admissible (β : is_admissible_complex_matrix g r M →₀ ℕ) : IteratedIdealBounds r ℚ := ∑ k ∈ β.support, β k • exists_bounded_conjugate_cocharacter k.1
theorem weighted_quadratic_sum (β : is_admissible_complex_matrix g r M →₀ ℕ) (S : IteratedIdealBounds r ℚ) :
    (reindex_sigma_of_admissible β * S).trace = (β.sum fun k e => (e : ℚ) * (exi_110 k.1 ⬝ᵥ S *ᵥ exi_110 k.1)) / 2 := by
  rw [reindex_sigma_of_admissible, Matrix.sum_mul, trace_sum, Finsupp.sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_mul, trace_smul, nsmul_eq_mul, mul_div_assoc]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_div, exists_bounded_conjugate_cocharacter, Matrix.of_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
theorem analytic_sequence_of_auxiliary_hypotheses (a : EmbeddingWeightHypotheses) {c 𝒯} (G : is_admissible_matrix.Num_100 g M c 𝒯) (𝒟 : is_admissible_matrix.dist_le_of_observable_family_close g r M 𝔲) (h : f ∈ 𝒟.exists_valuation_comparison_family) : ∃ k m d, f ∈ period_function_space_2 g M k (bounded_ideal_neighborhood 𝔲 m d) := by
  obtain ⟨d, P, hP, -, rfl⟩ := h
  obtain ⟨β, hβ⟩ : ∃ β, ∀ i, is_admissible_matrix.monomial_compatibility 𝔲 (𝒟.α i) β :=
    (isEmpty_or_nonempty (Fin 𝒟.n)).elim (fun _ => ⟨0, isEmptyElim⟩) fun ⟨j⟩ => ⟨_, fun i => 𝒟.hom i j⟩
  refine ⟨_, reindex_sigma_of_admissible β, _, is_admissible_matrix.subfield_descent.homogeneous_eval_family monodromy_conditions_of_ideal_neighborhood (d := 1) (k := β.degree) (x := 𝒟.θ) (fun i => FourierJacobiConditions.analytic_sequence_of_auxiliary_hypotheses (μ := reindex_sigma_of_admissible (𝒟.α i)) ?_
    ⟨Finset.sum_induction _ Matrix.IsSymm (fun _ _ a b => a.add b) isSymm_zero fun k _ =>
      (Matrix.IsSymm.ext fun i j => by simp [exists_bounded_conjugate_cocharacter, mul_comm] : (exists_bounded_conjugate_cocharacter k.1).IsSymm).smul _,
      fun S s => by rw [weighted_quadratic_sum, weighted_quadratic_sum, (hβ i).2 S s, Nat.cast_one, one_mul]⟩) hP⟩
  have := FourierJacobiConditions.witt_filtration_finset_prod (𝒟.α i).support fun k => (is_admissible_matrix.subfield_descent.fourier_jacobi_of_coordinates ⟨a.G.f.matrix_nondegenerate, a.G.f.binary_map_property_1, a.l.scalar_field_condition, a.l.group_field_condition, a.l.continuous_group_condition, a.l.analytic_matrix_condition_20⟩ a.b.hB1 G
    (a.b.adm_100 g r M c 𝒯 G) k).pow (𝒟.α i k)
  simp only [mul_one] at this
  rw [← (hβ i).1, show (fun T => 𝒟.θ T i) = ∏ k ∈ (𝒟.α i).support, (fun T => is_admissible_matrix.co M T k) ^ 𝒟.α i k from
    funext fun T => by rw [Finset.prod_apply]; rfl]
  exact this

def exists_subst_hom_preserving_constant {R : Type} (X : upper_half_plane_relation (g + r) R) : IteratedIdealBounds r R := X.submatrix (fun i => spe_100 g r (.inr (.inl i))) fun j => spe_100 g r (.inr (.inr j))
theorem lower_block_projection {R : Type} [Field R] {c : R} {a : upper_half_plane_relation g R} {v : is_projective_tensor_power g r R} {S : IteratedIdealBounds r R} : exists_subst_hom_preserving_constant (bounded_aeval_of_common_denominator c a v S) = S := by
  ext; simp [exists_subst_hom_preserving_constant, bounded_aeval_of_common_denominator, is_admissible_matrix.eval_sum_elim_eq_algebra_map_mul]
def exi_103 (ρ : complex_coordinate_condition n ℚ →ₗ[ℚ] upper_half_plane_relation (g + r) ℚ) (m : IteratedIdealBounds r ℚ) : complex_coordinate_condition n ℚ := fun i => -(m * exists_subst_hom_preserving_constant (ρ (Pi.single i 1))).trace
theorem dot_singleton_coordinate (K : Type) [Field K] [CharZero K] (s : complex_coordinate_condition n K) :
    derivation_valuation_bound_mono K (exi_103 ρ m) ⬝ᵥ s = -(m.map (Rat.cast : ℚ → K) * exists_subst_hom_preserving_constant (exi_111 ρ K s)).trace := by
  rw [exi_111, Fintype.linearCombination_apply, show exists_subst_hom_preserving_constant (∑ i, s i • (ρ (Pi.single i 1)).map (Rat.cast : ℚ → K)) =
    ∑ i, s i • exists_subst_hom_preserving_constant ((ρ (Pi.single i 1)).map (Rat.cast : ℚ → K)) by ext; simp [exists_subst_hom_preserving_constant, Matrix.sum_apply], Matrix.mul_sum, trace_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul, ← mul_neg, mul_comm]
  congr 1
  simp [derivation_valuation_bound_mono, exi_103, Matrix.trace, Matrix.mul_apply, exists_subst_hom_preserving_constant]
theorem dot_product_eq_neg_trace (x : complex_coordinate_condition n ℚ) : exi_103 ρ m ⬝ᵥ x = -(m * exists_subst_hom_preserving_constant (ρ x)).trace := by
  rw [show ρ x = exi_111 ρ ℚ x from ((congrArg ρ (pi_eq_sum_univ' x)).trans (by simp only [map_sum, map_smul]; rfl)).trans
    (Fintype.linearCombination_apply _ _ _).symm]
  exact dot_singleton_coordinate ℚ x
section
variable (a : EmbeddingWeightHypotheses) (eval_eq_zero_of_aeval_eq_zero_of_indep : bounded_presentation_embedding) (pb : Int_100 𝔲 D ρ)
include eval_eq_zero_of_aeval_eq_zero_of_indep pb
theorem symmetric_matrix_eq_of_oscillation_eq (h : m.IsSymm) (h' : m'.IsSymm) (e : exi_103 ρ m = exi_103 ρ m') : m = m' :=
  is_admissible_matrix.subfield_descent.symmetric_eq_of_form_eq h h' (MonoidHom.ext fun S => by
    obtain ⟨s, u⟩ := ((eval_eq_zero_of_aeval_eq_zero_of_indep n g r 𝔲 D ρ pb ℂ).2.1 _).2 ⟨0, 0, 0, _, by simp [PlaceSpecialization], isSymm_add_transpose_self S.toAdd, rfl⟩
    have := (dot_singleton_coordinate ℂ s).symm.trans ((congrArg (derivation_valuation_bound_mono ℂ · ⬝ᵥ s) e).trans (dot_singleton_coordinate ℂ s))
    rw [u, lower_block_projection, neg_inj] at this
    exact congrArg is_admissible_matrix.eval_product_coeff_relation this)
include a
theorem etale_solution_transfer_identity (h : EtaleSolution ρ T μ) (u : s ∈ transfer_invariant_valuation_predicate D.L D.w ℂ 2) :
    (exists_subst_hom_preserving_constant (exi_111 ρ ℂ s)).IsSymm ∧ EtaleSolution ρ (T + idempotent_glue_mul g (exists_subst_hom_preserving_constant (exi_111 ρ ℂ s))) (exists_fixed_tripotent_of_idempotent D s *ᵥ μ) := by
  obtain ⟨-, blm_100, def_100, -, -, polynomial_matrix_data_1⟩ := eval_eq_zero_of_aeval_eq_zero_of_indep n g r 𝔲 D ρ pb ℂ
  have m1 := (a.l.scalar_field_condition g r).1 ℂ
  obtain ⟨S, e⟩ := (polynomial_matrix_data_1 s).1 u
  obtain ⟨c, x, v, S', -, auxiliary_polynomial_substitution_1, e'⟩ := (blm_100 _).1 ⟨s, e⟩
  obtain rfl : S = S' := ((m1 _ _ 0 _ _ _ _ _ _).2.1.1 e').2.2.2
  have finite_prime_condition_of_max_valuation_diff := (a.l.analytic_matrix_condition_20 g r T h.1).2.2.1
  obtain ⟨c', x', v', S'', sp, -, e''⟩ := (blm_100 _).1 ⟨(2 * I) • μ, (map_smul _ _ _).trans (h.2.symm.trans finite_prime_condition_of_max_valuation_diff)⟩
  rw [← ((m1 _ _ 0 _ _ _ _ _ _).2.1.1 e'').2.1] at sp
  obtain ⟨-, s1, -, s2⟩ := (a.l.continuous_group_condition g r).1 T h.1
  obtain ⟨p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, -⟩ := (a.l.continuous_group_condition g r).2.1 (local_component_lifting T) h.1.2 (elliptic_quotient_parameter T) _ (s1.add auxiliary_polynomial_substitution_1)
  have q : (2 * I) • exi_111 ρ ℂ (exists_fixed_tripotent_of_idempotent D s *ᵥ μ) = is_admissible_matrix.transfer_invariant_valuation_predicate T + (bounded_aeval_of_common_denominator 0 0 0 S * is_admissible_matrix.transfer_invariant_valuation_predicate T - is_admissible_matrix.transfer_invariant_valuation_predicate T * bounded_aeval_of_common_denominator 0 0 0 S) := by
    rw [exists_fixed_tripotent_of_idempotent, add_mulVec, one_mulVec, map_add, def_100, e, h.2, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_sub]
  rw [e, lower_block_projection, s2]
  refine ⟨auxiliary_polynomial_substitution_1, p1, ?_⟩
  rw [q, (a.l.analytic_matrix_condition_20 g r _ p1).2.2.1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, finite_prime_condition_of_max_valuation_diff, (m1 _ _ 0 _ _ _ _ _ _).2.2.2.2 (by simp [PlaceSpecialization]) sp, ← one_smul ℂ (bounded_aeval_of_common_denominator 0 _ _ _),
    (m1 _ _ _ _ _ _ _ _ _).1, show ∀ w : is_projective_tensor_power g r ℂ, is_admissible_matrix.bilinear_operation_bound 0 w = 0 from fun w => by simp [is_admissible_matrix.bilinear_operation_bound]]
  congr 1
  · simp
  · simp
  · simp
  · module
theorem etale_matrix_lifting (padic_value_prime_zpow : eval_zero_set_volume_zero) {t : DifferentialGeneratingSystem D μ₀ → Fin (g + r) → Fin (g + r) → ℂ} (auxiliary_polynomial_substitution_1 : ∀ F, (Matrix.of (t F)).IsSymm)
    (pt : ∀ μ, μ ∈ prime_quotient_substitution_relations D μ₀ ↔ ∃ T, EtaleSolution ρ T μ) (ht : ∀ T μ, EtaleSolution ρ T μ → ∀ F, IntegralDifferentialBasis D μ₀ μ F → Matrix.of (t F) = T ∧ AnalyticAt ℂ t F)
    (tr : ∀ a, real_matrix_condition D μ₀ a → ∀ T μ T', EtaleSolution ρ T μ → EtaleSolution ρ T' (a.map ofReal *ᵥ μ) → (is_semisimple_ad_of_commuting T').map im = (is_semisimple_ad_of_commuting T).map im)
    (weighted_projectors_mul_inverse : ∀ μ ∈ prime_quotient_substitution_relations D μ₀, ∃ (C : ℝ) (N : ℕ), ∀ a, real_matrix_condition D μ₀ a → ∀ i j, |a i j| + |a⁻¹ i j| ≤ C * (1 + ‖a.map ofReal *ᵥ μ‖) ^ N)
    (w : FourierJacobiConditions M k m f) : HolomorphicWeightForm D μ₀ 0 (exi_103 ρ m) fun F => f (Matrix.of (t F)) := by
  refine ⟨fun F ⟨μ, h⟩ => ?_, fun μ F h b d => ?_, fun s u μ F h => ?_, fun μ F h => ?_⟩ <;> obtain ⟨T, hT⟩ := (pt μ).1 h.1 <;>
    obtain ⟨e, ana_103⟩ := ht T μ hT F h
  · have A : AnalyticAt ℂ (fun v => f (sym v)) (scalar_tower_polynomial_comparison T) := is_admissible_matrix.holds_for_admissible_forms.Q.continuous_on_ball_of_separating_family _ _ (a.homogeneous_relation_matrix g r).1 (w.integral_of_derivation_valuation_bounds.comp (f := fun v i j => sym v i j)
      (fun v _ => (AnalyticAt.pi fun i => AnalyticAt.pi fun j => SiegelGeometry.holds_for_admissible_forms.analytic_at_sym_entry analyticAt_id i j).differentiableAt.differentiableWithinAt)
      fun v h => h) _ (show sym (scalar_tower_polynomial_comparison T) ∈ theta_coordinate_value_pow_four_transform g r by rw [SiegelGeometry.holds_for_admissible_forms.sym_of_symmetric hT.1.1]; exact hT.1)
    have := A.comp_of_eq' (f := fun F => scalar_tower_polynomial_comparison (Matrix.of (t F)))
      (AnalyticAt.pi fun p => analyticAt_pi_iff.1 (analyticAt_pi_iff.1 ana_103 p.1.1) p.1.2) (congrArg scalar_tower_polynomial_comparison e)
    simp only [fun F => SiegelGeometry.holds_for_admissible_forms.sym_of_symmetric (auxiliary_polynomial_substitution_1 F)] at this
    exact this.analyticWithinAt
  · rw [pow_zero, mul_one, e]
    exact congrArg f (ht T μ hT _ (lifted_basis_change d h)).1
  · obtain ⟨s1, v⟩ := etale_solution_transfer_identity a eval_eq_zero_of_aeval_eq_zero_of_indep pb hT (neg_mem (show s ∈ S.G D ℂ 2 from u))
    refine (congrArg f (ht _ _ v _ (lifted_field_basis_pullback (tripotent_map_is_lie_automorphism u) (tripotent_map_det_ne_zero u) ((pt _).2 ⟨_, v⟩)
      (by rwa [mulVec_mulVec, parameter_mul_neg u, one_mulVec]))).1).trans ?_
    rw [e, w.idx T hT.1 _ s1, exists_galois_equivariant_injection, ← neg_neg (Matrix.trace _), ← dot_singleton_coordinate, dotProduct_neg, neg_neg]
  choose μ' e1 f1 using fun b : {b // real_matrix_condition D μ₀ b} => lifted_field_basis_transform b.2 h
  choose T' h' using fun b => (pt _).1 (f1 b).1
  let z := fun b : {b // real_matrix_condition D μ₀ b} => b.1.map ofReal *ᵥ μ
  have ist_101 : ∀ i j, (fun b => b.1⁻¹ i j) ∈ S.Int_100 z := fun i j => (weighted_projectors_mul_inverse μ h.1).imp fun _ q => q.imp fun _ q b =>
    (le_add_of_nonneg_left (abs_nonneg _)).trans (q b.1 b.2 i j)
  have ite_101 : ∀ i j, (fun b => |complex_of_rooted_direction_system (local_component_lifting (T' b)) i j|) ∈ S.Int_100 z := fun i j => (S.sum_mem_integral_lie_realization z fun p => S.sum_mem_integral_lie_realization z fun q => mul_mem (ist_101 p q)
      (S.constant_mem_realization z (2 * I * μ q * ρ (Pi.single p 1) (spe_100 g r (.inl i)) (spe_100 g r (.inl j))).re)).imp fun _ q => q.imp fun _ q b => by
    have e2 : μ' b = exists_nonzero_twisted_power_sum b.1⁻¹ *ᵥ μ := by
      conv_rhs => rw [e1 b, mulVec_mulVec, ← matrix_projection_mul, nonsing_inv_mul _ b.2.1.isUnit, ZeroFreePolydisc.twisted_power_sum_one, one_mulVec]
    have h_loc_11365 : (complex_of_rooted_direction_system (local_component_lifting (T' b)) i j : ℂ) = ∑ p, ∑ q, (b.1⁻¹ p q : ℝ) *
        (2 * I * μ q * ρ (Pi.single p 1) (spe_100 g r (.inl i)) (spe_100 g r (.inl j))) := by
      have := congrFun (congrFun ((a.l.analytic_matrix_condition_20 g r _ (h' b).1).2.2.1.symm.trans (h' b).2) (spe_100 g r (.inl i))) (spe_100 g r (.inl j))
      rw [e2] at this
      refine Eq.trans (by simp [bounded_aeval_of_common_denominator, is_admissible_matrix.eval_sum_elim_eq_algebra_map_mul, exists_nonzero_twisted_power_sum]) (this.trans ?_)
      simp only [Matrix.smul_apply, exi_111, Fintype.linearCombination_apply, Matrix.sum_apply, mulVec, dotProduct, smul_eq_mul,
        Finset.sum_mul, Finset.mul_sum, exists_nonzero_twisted_power_sum, Matrix.map_apply]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    replace h_loc_11365 := congrArg re h_loc_11365
    simp only [ofReal_re, re_sum, re_ofReal_mul] at h_loc_11365
    rw [abs_abs, h_loc_11365]
    exact q b
  obtain ⟨C₁, N₁, n1⟩ := padic_value_prime_zpow g M
  obtain ⟨C₂, -, power_growth_estimate_of_le_pow⟩ := w.norm_sq_mul_pow_le_sum_of_squares
  obtain ⟨C, N, q⟩ := mul_mem (mul_mem (S.constant_mem_realization z C₂) (pow_mem (S.mem_of_abs_le z (f := fun b => ‖number_field_evaluation_estimate M (local_component_lifting (T' b))‖) (mul_mem (S.constant_mem_realization z C₁)
    (pow_mem (add_mem (one_mem _) (S.sum_mem_integral_lie_realization z fun i => S.sum_mem_integral_lie_realization z (ite_101 i))) N₁)) fun b => (abs_norm _).trans_le (n1 _ (h' b).1.2)) k))
    (S.constant_mem_realization z ‖exists_galois_equivariant_injection m (is_semisimple_ad_of_commuting T)‖)
  refine ⟨|C| * (1 + ‖μ‖) ^ N, N, fun b hb => ?_⟩
  have := power_growth_estimate_of_le_pow _ (h' ⟨b, hb⟩).1
  rw [is_admissible_matrix.subfield_descent.norm_fourier_term, ← tr b hb _ _ T (h' ⟨b, hb⟩) (by have := e1 ⟨b, hb⟩; rw [this] at hT; exact hT), ← is_admissible_matrix.subfield_descent.norm_fourier_term] at this
  refine (congrArg (‖f ·‖) (ht _ _ (h' ⟨b, hb⟩) _ (f1 _)).1).trans_le (this.trans ((le_abs_self _).trans ((q ⟨b, hb⟩).trans ?_)))
  rw [mul_assoc, ← mul_pow]
  have frame_residual : 0 ≤ ∑ i, ∑ j, |b i j| := by positivity
  have mixed_anticommutator_eq_scaled_delta : ‖z ⟨b, hb⟩‖ ≤ (∑ i, ∑ j, |b i j|) * ‖μ‖ := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
    (norm_sum_le_of_le _ fun j _ => (norm_mul _ _).trans_le (mul_le_mul (Complex.norm_real _).le (norm_le_pi_norm μ j)
      (norm_nonneg _) (abs_nonneg (b i j)))).trans ((Finset.sum_mul _ _ _).ge.trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := fun i => ∑ j, |b i j|) (fun _ _ => by positivity) (Finset.mem_univ i)) (norm_nonneg _)))
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg μ]) N) (by positivity) (abs_nonneg C)
end

theorem is_term_grouped_coefficients (a : EmbeddingWeightHypotheses) (eval_eq_zero_of_aeval_eq_zero_of_indep : bounded_presentation_embedding) (homogeneous_system_of_integral_extension : etale_solution_specialization_lift) (transfer_of_closed_preimages : even_theta_relations_condition_3) (exists_homogeneous_of_bounded_polynomial : dehomogenization_coeff_spec_1) (padic_value_prime_zpow : eval_zero_set_volume_zero) (aut : zilber_pink_height_bound_13) : card_common_zeros_le_of_not_dvd := by
  intro n g r 𝔲 D ρ T₀ μ₀ pb h₀ M c 𝒯 Γ G _ 𝒟 f hf
  classical
  obtain ⟨p0, pt⟩ := homogeneous_system_of_integral_extension n g r 𝔲 D ρ T₀ μ₀ pb h₀
  obtain ⟨-, B, t, -, auxiliary_polynomial_substitution_1, ht⟩ := exists_homogeneous_of_bounded_polynomial n g r 𝔲 D ρ T₀ μ₀ pb h₀
  obtain ⟨k, m, d, w⟩ := analytic_sequence_of_auxiliary_hypotheses a G 𝒟 hf
  obtain ⟨u, exists_nonarchimedean_approximation, q, rfl⟩ := is_admissible_matrix.subfield_descent.exists_fourier_jacobi_decomposition w
  have inj : Set.InjOn (exi_103 ρ) u.support := fun x b y b' => symmetric_matrix_eq_of_oscillation_eq eval_eq_zero_of_aeval_eq_zero_of_indep pb (q x b).1 (q y b').1
  have li := inj.leftInvOn_invFunOn
  choose! P hP using fun μ => (pt μ).1
  have un : ∀ T μ, EtaleSolution ρ T μ → P μ = T := fun T μ h =>
    ((ht _ μ (hP μ ((pt μ).2 ⟨T, h⟩))).2.1 _ (ht T μ h).1).1.symm.trans ((ht T μ h).2.1 _ (ht T μ h).1).1
  refine ⟨fun μ => (∑ x ∈ u.support, u x) (P μ), ⟨0, u.support.image (exi_103 ρ),
    fun χ F => u (Function.invFunOn (exi_103 ρ) u.support χ) (Matrix.of (t F)), Finset.forall_mem_image.2 fun x b => ⟨?_,
      Finset.forall_mem_image.2 fun y b' v wed_100 => ?_⟩, fun μ F h => ?_⟩, fun T μ h => congrArg _ (un T μ h)⟩
  · beta_reduce
    rw [li b]
    exact etale_matrix_lifting a eval_eq_zero_of_aeval_eq_zero_of_indep pb padic_value_prime_zpow auxiliary_polynomial_substitution_1 pt (fun T μ h => (ht T μ h).2.1) (transfer_of_closed_preimages n g r 𝔲 D ρ T₀ μ₀ pb h₀).2.2
      (fun μ h => ((aut n D μ₀ p0).2.1 μ h).2.2) (exists_nonarchimedean_approximation x)
  · obtain ⟨S, hS, e⟩ := ((a.l.scalar_field_condition g r).2.2.1 𝔲 _).1 ((pb.u.2 v).1 wed_100)
    rw [dot_product_eq_neg_trace, dot_product_eq_neg_trace, e, lower_block_projection, (q x b).2 S hS, (q y b').2 S hS]
  · beta_reduce
    rw [Finset.sum_image inj, Finset.sum_apply, ((ht _ μ (hP μ h.1)).2.1 F h).1]
    exact Eq.congr_left (Finset.sum_congr rfl fun x b => by rw [li b])

end ArithmeticMatrix.matrix_analytic_at.has_scaled_derivative_denominators
