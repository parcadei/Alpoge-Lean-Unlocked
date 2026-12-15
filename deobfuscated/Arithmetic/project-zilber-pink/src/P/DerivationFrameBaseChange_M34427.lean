import P.UniformBoundOfProjectiveGenerators_M55092
import P.ExistsEmbeddingTranscendentalImage_M45664

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.integral_polynomial_hypothesis.coordinate_norm_bound_1
open Matrix NumberField Module L finitary_prime_condition.MatrixAction B Filter Topology
open multivariate_polynomial_analytic_hypothesis (Pad_200 pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition Ari_100 SiegelGeneratorStep)
open E (Equ_100 embedded_point_condition complex_linear_map_of_rational conjugate_orbit_condition subfield_descent_with_bounds intermediate_field_boundedness)
open indexed_polynomial_row hiding PadicComplexValuation GeneralPosition_1 WeightFiltrationSplitting
open indexed_polynomial_row.R (valuation_le_one_of_aut norm_embedding_le_mul_height_of_ne_zero witt_level_representation_bound linear_map_mem_of_span mul_vec_mem_of_span commutator_mem_of_ad_mem ex_mem_closed_unit_ball complexify_quadratic_matrix_mul_vec theta_data_image complexify_fixed_by_automorphism)
open finitary_prime_condition (Val SeparatingLevelCoordinates PadicComplexValuation exists_homogeneous_polynomial_over_algebra)
open finite_scale_index.LT (rational_to_complex_linear ad_complexification_1 complexify_ad_mul_vec_2)
open polynomial_differentiation_condition_1 (com_124)
open scoped IntermediateField
section
variable {n m : ℕ} {L : IntegralLieBracket n} {l : ℕ} [Fact l.Prime]
theorem fixed_of_pow_fixed_near_one {R : Type} [CommRing R] {g : transform_compatible n R} {b} (e : g *ᵥ b = b) (j : ℕ) : g ^ j *ᵥ b = b := by
  induction j with
  | zero => rw [pow_zero, one_mulVec]
  | succ j h => rw [pow_succ, ← mulVec_mulVec, e, h]
theorem ad_mul_vec_eq_zero_of_fixed {g : transform_compatible n ℚ_[l]} {a b} (h : RationalMatrixFamilyBounds L g a) (e : g *ᵥ b = b) : ad L ℚ_[l] a *ᵥ b = 0 := h.elim fun _ t =>
  tendsto_nhds_unique (((continuous_id.matrix_mulVec continuous_const).tendsto _).comp t.2) (tendsto_const_nhds.congr fun j => by
    simp [smul_mulVec, sub_mulVec, fixed_of_pow_fixed_near_one e])
theorem complex_coordinate_lift (κ : ℚ_[l] →+* ℂ) (a : complex_coordinate_condition n ℚ) : κ ∘ coordinate_lift_mul_vec a = rational_to_complex_linear n a := funext fun _ => map_ratCast κ _
theorem ad_map_eq_zero_iff (κ : ℚ_[l] →+* ℂ) {a b : complex_coordinate_condition n ℚ_[l]} : ad L ℂ (κ ∘ a) *ᵥ (κ ∘ b) = 0 ↔ ad L ℚ_[l] a *ᵥ b = 0 := by
  rw [← map_matrix_ad, ← finitary_prime_condition.MatrixAction.map_matrix_mul_vec]
  exact ⟨fun h => funext fun i => (map_eq_zero κ).1 (congrFun h i), fun h => h ▸ funext fun _ => map_zero κ⟩
theorem mem_extended_kernel_of_ad_eq_zero {t : complex_coordinate_condition n ℚ} {b} (h : ad L ℂ (rational_to_complex_linear n t) *ᵥ b = 0) : b ∈ exists_uniform_bound_of_small_sq_integral (LinearMap.ker (ad L ℚ t).mulVecLin) :=
  mem_cell_iff_scaled_bounds.2 fun φ => funext fun i => by
    simpa [ad_complexification_1, mulVec, dotProduct, ← Rat.smul_def] using congrArg φ (congrFun h i)
theorem bracket_eq_zero_on_extensions {V W : RootCorootAxioms n} (h : ∀ a ∈ V, ∀ b ∈ W, ad L ℚ a *ᵥ b = 0) : ∀ a ∈ exists_uniform_bound_of_small_sq_integral V, ∀ b ∈ exists_uniform_bound_of_small_sq_integral W, ad L ℂ a *ᵥ b = 0 := fun a u b v =>
  (linear_map_mem_of_span (S := ⊥)).2 (fun _ u => (congrArg _ u).trans (map_zero _)) (commutator_mem_of_ad_mem (W' := ⊥) h a u b v)
end
theorem commute_of_commute_padic_limit {X : ℝ} {a b e f : ℕ} (x : 2 ≤ X) (a0 : 0 < a) (exi_122 : 0 < b) (p : Real.log a ≤ X ^ e) (q : Real.log b ≤ X ^ f) :
    Real.log (a * b : ℕ) ≤ X ^ (e + f + 1) := by
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
  exact abs_add_abs_le_pow_succ x p q
theorem log_nat_le_pow {X : ℝ} (x : 2 ≤ X) (c : ℕ) : Real.log c ≤ X ^ c := (Real.log_le_self c.cast_nonneg).trans (nat_cast_le_self_indexed_pow x c)
theorem analytic_composition_bound {a X : ℝ} (h : a ≤ X) : a ≤ X ^ 1 := h.trans_eq (pow_one X).symm
variable {D : IsHypersurfacePresentation} {S : DerivationEmbeddingInvariance}
theorem derivation_frame_base_change (mixed_monomial_reconstruction : adjoint_centralizer_inclusions) (uniform_bounds_of_certificates : algebraic_ratio_approximation) {y U t B} (g : BoundedCentralizerWitness D y U t B) (m : conjugate_orbit_condition D (map_aeval_eq_zero_of_ker_le D U)) {A a b : complex_coordinate_condition D.n ℂ} (r : BoundedProductRing D (map_aeval_eq_zero_of_ker_le D U) A)
    (p : ad D.L ℂ A *ᵥ a = 0) (q : ad D.L ℂ A *ᵥ b = 0) (p' : ad D.L ℂ (rational_to_complex_linear _ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)) *ᵥ a = 0)
    (q' : ad D.L ℂ (rational_to_complex_linear _ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)) *ᵥ b = 0) : ad D.L ℂ a *ᵥ b = 0 := by
  obtain ⟨s1, s2, -⟩ := uniform_bounds_of_certificates D U y g.eventually_common_zero_condition.1.1
  obtain ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := mixed_monomial_reconstruction D U y A s1 m r
  obtain ⟨s, hs, c, hc, rfl⟩ := Submodule.mem_sup.1 (determinant_product_equations_of_fintype a (map_zeta_ratio_inv_action a p))
  rw [mulVec_add, ad_mul_vec_eq_neg_swap, bracket_eq_zero_on_extensions (fun a u b v => mem_matrix_centralizer_iff.1 v a u) s hs.1 _ (ex_mem_closed_unit_ball (s2.ge g.block_perturbation_estimate.1.1)), neg_zero, zero_add] at p'
  rw [ad_add_3, add_mulVec, map_zeta_ratio_inv_action b q s hs, zero_add]
  exact bracket_eq_zero_on_extensions g.block_perturbation_estimate.2.2 c (map_inf_eq_inf.ge ⟨s2 ▸ hc, mem_extended_kernel_of_ad_eq_zero p'⟩) b (mem_extended_kernel_of_ad_eq_zero q')
theorem subalgebra_compatible_of_orthogonal {U : RootCorootAxioms D.n} {N N' : ℕ} (o : 0 < N') (q : ℚ) (e : q * N = N') (h : ∀ a, ∃ b b', prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b' = q • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b ∧ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b ∈ U ∧
    ∀ x ∈ U, ((N : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a - prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b) ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ x = 0) : D.subalgebra_compatibility U N' := ⟨o, fun a => by
  obtain ⟨b, b', f, u, k⟩ := h a
  exact ⟨b', f ▸ U.smul_mem q u, fun x v => by rw [f, ← e, mul_smul, ← smul_sub, smul_dotProduct, k x v, smul_zero]⟩⟩
theorem level_correspondence_compatibility_1 (gen : product_locus_dimension_bound_1) (mixed_monomial_reconstruction : adjoint_centralizer_inclusions) (weierstrass_invariants_and_torsion_mem : local_number_field_bound_1) (log : polynomial_relation_condition_18) (h_loc_9632 : chart_index_and_discriminant_condition) (uniform_bounds_of_certificates : algebraic_ratio_approximation) (base_bound_of_witness : finitary_prime_condition.kernel_generator_valuation_condition_1) : valuation_and_frame_transfer S := fun x ty D U₀ s cr => by
  obtain ⟨r₀, _, r2, exi_138⟩ := x.transcendence_basis_specialization_step.1 D U₀ s
  obtain ⟨_, _, _, _, _, _, _, _, d⟩ := cr
  obtain ⟨c, c', -, transcendence_basis_specialization_step⟩ := x.transcendence_basis_specialization_step.2.2.1 x.ar.1 D (admissible_of_hypersurface_root s) ⟨by_contra fun e => d.cut.exists_limit_polynomial_system.1.1 (funext fun i => absurd i.pos e),
    d.cut.exists_limit_polynomial_system.1.2⟩ r₀ r2
  obtain ⟨b, adjoin_image_eq_top_of_base_change⟩ := gen D
  obtain ⟨w⟩ := (base_bound_of_witness r₀).1
  refine ⟨(1 + (1 * b + 1) + 1) * c' + 6 * r₀ + 1, r₀, by omega, fun y hy k η U t B i o g => ?_⟩
  intro X
  have m := (ty D U y g.eventually_common_zero_condition.1).1
  obtain ⟨g1, ⟨N, n1, power_growth_estimate_of_le_pow⟩, -⟩ := adjoin_image_eq_top_of_base_change y U t B g m
  have n0 := power_growth_estimate_of_le_pow.1
  obtain ⟨r, k₁, _, tendsto_inv_pow_at_top_zero, mul_mem_both, coordinate_bound_of_growth, scaled_product_le, h⟩ := transcendence_basis_specialization_step y k η _ t ((B + 1) * N) (exi_138 y i.1 hy) i o g1 (subalgebra_compatible_of_orthogonal (by positivity) (B + 1) (by simp) fun a =>
    (power_growth_estimate_of_le_pow.2 a).imp fun b h => ⟨((B : ℤ) + 1) • b, funext fun _ => by simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero], h⟩) fun j => (g.block_perturbation_estimate.2.1 j).trans (by
      exact_mod_cast (Nat.le_succ B).trans (Nat.le_mul_of_pos_right _ n0))
  have eta_pos := o.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have constantZero_1 : (0 : ℝ) ≤ B := B.cast_nonneg
  have deformed_anticommutator : ∀ p : ℝ, 0 ≤ p → 2 ≤ X + p := fun p q => by simp only [X]; linarith
  have hX : ∀ p : ℝ, 0 ≤ p → (finrank ℚ k + η + ((B + 1) * N : ℕ) + 2 + p) ^ c' ≤ (X + p) ^ ((1 + (1 * b + 1) + 1) * c') := fun p q =>
    pow_bound_of_le (le_of_eq_of_le (by push_cast; ring) (abs_add_abs_le_pow_succ (deformed_anticommutator p q) (analytic_composition_bound (a := finrank ℚ k + η + 2 + p) (by simp only [X]; linarith)) (mul_le_pow_add_of_le (deformed_anticommutator p q)
      (le_trans (a := (N : ℝ)) (by exact_mod_cast n1) (pow_bound_of_le (analytic_composition_bound (a := B + 2) (by simp only [X]; linarith)) b))
        (analytic_composition_bound (a := B + 1) (by simp only [X]; linarith))))) c'
  have x0 := deformed_anticommutator 0 le_rfl
  have h0 := hX 0 le_rfl
  rw [add_zero] at x0
  rw [add_zero, add_zero] at h0
  refine ⟨r * (6 * r₀), k₁, by positivity, commute_of_commute_padic_limit x0 tendsto_inv_pow_at_top_zero (by omega) (mul_mem_both.trans h0) (log_nat_le_pow x0 _), inferInstance,
    coordinate_bound_of_growth.trans (Nat.mul_le_mul_right _ (by nlinarith)), fun q O σ p n => (h_loc_9632 k₁).2 q O σ p fun e => n ((scaled_product_le q p (Int.natCast_dvd.2 e)).mul_right _),
    fun k' R p v σ d l cp e n cn integral_matrix_hypotheses_of_growth => ?_⟩
  obtain ⟨γ, hγ⟩ := R.ex σ
  obtain ⟨A, hA⟩ := (log _ _ r₀ _ ⟨_, D.mem⟩ (mem_level_three_of_related R r₀ σ)).1
  obtain ⟨E, f, z, u, 𝔱, δ₀, δ, a1, -, a2, a3⟩ := h p v γ cp (mt (·.mul_right _) n) (fun a j => e ▸ mem_stabilizer_iff_1.1 σ.2 a (l j)) (e ▸ hγ)
    ((mem_level_iff_period_congruence (by omega) hγ).1 cn) (weierstrass_invariants_and_torsion_mem D r₀ (R.ϱ r₀ σ) γ t (fun j => by simpa using (R.lim σ γ hγ r₀).2 (r₀ ^ j) (by positivity))
      fun a a' p q p' q' => (ad_map_eq_zero_iff w.κ).1 (derivation_frame_base_change mixed_monomial_reconstruction uniform_bounds_of_certificates g m ((integral_matrix_hypotheses_of_growth.2 r₀ w A (fun e => n (e ▸ (dvd_mul_left r₀ 6).mul_left r)) hA).2 U g.eventually_common_zero_condition.1)
        ((ad_map_eq_zero_iff _).2 (ad_mul_vec_eq_zero_of_fixed hA p)) ((ad_map_eq_zero_iff _).2 (ad_mul_vec_eq_zero_of_fixed hA q)) (complex_coordinate_lift w.κ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) ▸ (ad_map_eq_zero_iff _).2 p') (complex_coordinate_lift w.κ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) ▸ (ad_map_eq_zero_iff _).2 q')))
  exact ⟨E, z, u, 𝔱, δ₀, ⟨lt_prime_of_factorial_dvd v n ((dvd_mul_right 6 r₀).mul_left r), r₀, γ, c, f, δ, e ▸ hγ, a1, a3⟩,
    (a2.trans (hX p p.cast_nonneg)).trans (pow_le_pow_right₀ (one_le_two.trans (deformed_anticommutator p p.cast_nonneg)) (by omega))⟩
end finite_scale_index.integral_polynomial_hypothesis.coordinate_norm_bound_1
