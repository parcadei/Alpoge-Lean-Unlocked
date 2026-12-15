import P.ExistsUniformTraceBound_M85016
import P.ExistsWitnessOfEquivPullbacks_M12435
import P.ExistsBoundedEliminantOfInvariantFamil_M35441

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.is_adjoint_weight_basis.NumberFieldLinearAlgebra
open Matrix Finset int_102 finite_scale_index.L finite_scale_index.Top.U Polynomial NumberField Filter
open W (aeval_eq_zero_iff_of_prime_relation bifiltration_and_deriv_compatibility_of_over matrix_sequence_congruence valuative_differential_condition bounded_presentation_embedding Pair rational_matrix_bound_2)
open polynomial_differentiation_condition_1 (quadratic_forms_eq_sum_embeddings ModularDivisibilityData measure_differentiability_condition)
open E.ArithmeticCoordinates_2 (eval_two_relation_of_algebraic_coefficients chain_matrix_conditions_iff_descends IntegralLieBracketBasis extend_integer_vector)
variable {F : Type} [Field F] [NumberField F] {b c d m Q i j : ℕ} {A : Matrix (Fin b) (Fin c) F}
variable (Q i A) in
def intertwiner_subalgebra : Prop := ∀ u v, (Q : F) ^ i * A u v ∈ integralClosure ℤ F
theorem intertwiner_subalgebra.mul {B : Matrix (Fin c) (Fin d) F} (h : intertwiner_subalgebra Q i A) (k : intertwiner_subalgebra Q j B) : intertwiner_subalgebra Q (i + j) (A * B) := fun u v => by
  rw [mul_apply, mul_sum]
  exact sum_mem fun l _ => by rw [pow_add, mul_mul_mul_comm]; exact mul_mem (h u l) (k l v)
theorem intertwiner_subalgebra.eval_extra_variable_mul {ρ : Fin b → transform_compatible m ℚ} (h : intertwiner_subalgebra Q i A) (k : ∀ l, intertwiner_subalgebra Q j (minpoly_eq_of_monic_irreducible F (ρ l))) (l) : intertwiner_subalgebra Q (i + j) (eval_extra_variable_mul F ρ (Aᵀ l)) := fun u v => by
  rw [eval_eq_sum_smul, Matrix.sum_apply, mul_sum]
  exact sum_mem fun l' _ => by rw [pow_add, Matrix.smul_apply, smul_eq_mul, mul_mul_mul_comm]; exact mul_mem (h l' l) (k l' u v)
theorem denominator_bound_of_dvd {A : Matrix (Fin b) (Fin c) ℚ} (h : ∀ u v, (A u v).den ∣ Q ^ i) : intertwiner_subalgebra Q i (minpoly_eq_of_monic_irreducible F A) := fun u v => by
  obtain ⟨k, e⟩ := h u v
  rw [← Nat.cast_pow, e, mul_comm _ k, Nat.cast_mul, mul_assoc, show (_ : F) * minpoly_eq_of_monic_irreducible F A u v = ((A u v).num : ℤ) by
    rw [← Rat.cast_intCast, ← Rat.den_mul_eq_num, Rat.cast_mul, Rat.cast_natCast]; rfl]
  exact mul_mem (natCast_mem _ _) (intCast_mem _ _)
theorem intertwiner_subalgebra.trdeg_of_independent_coordinate_polynomials (h : intertwiner_subalgebra Q i A) (u v) : ((Q ^ i : ℕ) : ℚ) * A.map (rational_trace F) u v ∈ (⊥ : Subring ℚ) := by
  obtain ⟨z, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace (L := ℚ) (h u v))
  exact Subring.mem_bot.2 ⟨z, e.trans (by rw [← Nat.cast_pow, ← Rat.cast_natCast]; exact pm _ _ _)⟩
theorem intertwiner_subalgebra.exi_145 {L : IntegralLieBracket b} {η : transform_compatible b F} {P : Matrix (Fin b) (Fin m) F} (l : IntegralLieBracketBasis L η P) (h : intertwiner_subalgebra Q i A) {B : Matrix (Fin m) (Fin c) ℚ}
    (e : P * minpoly_eq_of_monic_irreducible F B = η * A) (u v) :
    ((Q ^ i : ℕ) : ℚ) * B u v ∈ (⊥ : Subring ℚ) := by
  obtain ⟨Z, k⟩ := l.integer_matrix_extension_factor (of fun u v => ⟨_, h u v⟩)
  exact Subring.mem_bot.2 ⟨Z u v, congrFun₂ (l.vec_mul_injective_mul_representation (B := ((Q ^ i : ℕ) : ℚ) • B) (k.trans (by
    rw [show minpoly_eq_of_monic_irreducible F (_ • B) = (Q : F) ^ i • minpoly_eq_of_monic_irreducible F B from Matrix.ext fun _ _ => by simp [minpoly_eq_of_monic_irreducible], Matrix.mul_smul, e, ← Matrix.mul_smul]; rfl))) u v⟩
theorem evaluation_via_divx (A : Matrix (Fin b) (Fin c) ℚ) : ∀ᶠ N : ℕ in atTop, ∀ u v, (A u v).den ∣ N.factorial :=
  eventually_all.2 fun u => eventually_all.2 fun v => (eventually_ge_atTop _).mono fun _ => Nat.dvd_factorial (A u v).den_pos
theorem exists_eigenvector_of_left_eigenmatrix {A : transform_compatible b ℝ} {S : Matrix (Fin c) (Fin b) ℝ} {x : ℝ} (h : S * A = x • S) (n : S ≠ 0) : ∃ v ≠ 0, A *ᵥ v = x • v := by
  obtain ⟨u, hu⟩ := Function.ne_iff.1 n
  obtain ⟨v, a, e⟩ := exists_mulVec_eq_zero_iff.2 (exists_vecMul_eq_zero_iff.1 ⟨S u, hu, (congrFun (show S * (A - x • (1 : transform_compatible b ℝ)) = 0 by
    rw [Matrix.mul_sub, h, Matrix.mul_smul, Matrix.mul_one, sub_self]) u :)⟩)
  exact ⟨v, a, by rwa [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at e⟩
theorem integral_of_prime_tests {ω : F →+* transform_compatible b ℚ} (i : Function.Injective ω) {w : F} {Z : transform_compatible b ℤ} (e : multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le Z = ω w) : IsIntegral ℤ w :=
  ⟨Z.charpoly, Z.charpoly_monic, i (by
    rw [map_zero, ← map_zero (Int.castRingHom ℚ).mapMatrix, ← Z.aeval_self_charpoly]
    exact (aeval_algHom_apply ω.toIntAlgHom w _).symm.trans ((congrArg (aeval · Z.charpoly) e.symm).trans
      (aeval_algHom_apply (Int.castRingHom ℚ).mapMatrix.toIntAlgHom Z _)))⟩
theorem generated_in_degree_map (τ : F →+* ℝ) (h : A ≠ 0) : A.map τ ≠ 0 := fun e => h (Matrix.ext fun u v => (map_eq_zero τ).1 (congrFun₂ e u v))
theorem map_matrix_smul (τ : F →+* ℝ) (f : F) : (f • A).map τ = τ f • A.map τ := Matrix.ext fun _ _ => map_mul τ _ _

theorem norm_leading_coeff_mul_le (exists_finite_level_transforms : measure_differentiability_condition) (pushout_pushout : integral_differentiability_condition) : matrix_differential_condition_3 := fun D₀ m₀ ρ₀ h_loc_16503 a₀ z₀ y₀ t₀ e₀ exists_limit_polynomial_system pos n => by
  have p := exists_limit_polynomial_system.pair.1
  obtain ⟨s₀, -, -, h₀⟩ := exists_limit_polynomial_system.cut.exists_limit_polynomial_system
  have f₀ := fun i => (exists_limit_polynomial_system.cut.inv i).2.2.2
  have complex_linear_part_basis := fun i => (p.inv i).2.2.2.2.2.1
  obtain ⟨q, q0, hq⟩ := trace_eq_scaled_quadratic_form p h₀ f₀
  obtain ⟨B, hB⟩ := exists_bounded_integral_polynomial p pos exists_limit_polynomial_system.congruent_up_to_unit_transfer s₀.1
  obtain ⟨Z₀, int_109⟩ := Algebra.adjoin_mem_exists_aeval _ _ p.cm.2.2.2.2.2.1
  obtain ⟨N, ⟨⟨n1, power_growth_estimate_of_le_pow⟩, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube⟩, mixed_sum_le_cube, triple_mul_le_cube, continuity_condition_9⟩ := ((((eventually_all.2 fun k => evaluation_via_divx (ρ₀ k)).and (eventually_all.2 fun k => evaluation_via_divx (B k))).and
    ((eventually_all.2 fun k => evaluation_via_divx (e₀ k)).and (evaluation_via_divx h_loc_16503))).and ((evaluation_via_divx h_loc_16503⁻¹).and ((evaluation_via_divx a₀).and (evaluation_via_divx (scaled_mul_mem_filtration D₀.L ℚ)⁻¹)))).exists
  have is_compatible_lie_extension := N.factorial_pos
  generalize N.factorial = N at *
  obtain ⟨C₁, c1⟩ := smooth_bilinear_compact_bound (SiegelGeometry.number_field_prime_condition_16.exists_pos_quadratic_lower_bound_3 (local_approximation_bound.matrix_pos_def_of_mem h₀)) (of fun k l => (bifiltration_and_deriv_compatibility_of_over (ρ₀ k) * bifiltration_and_deriv_compatibility_of_over (ρ₀ l)).trace)
  obtain ⟨C₂, c2⟩ := smooth_bilinear_compact_bound (Q := 1) (SiegelGeometry.number_field_prime_condition_16.exists_pos_quadratic_lower_bound_3 .one) (bifiltration_and_deriv_compatibility_of_over a₀ * bifiltration_and_deriv_compatibility_of_over a₀)
  obtain ⟨prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, exists_finite_level_transforms⟩ := exists_finite_level_transforms n
  obtain ⟨_, _, -, pushout_pushout⟩ := pushout_pushout D₀ y₀ t₀ exists_limit_polynomial_system.cut n
  obtain ⟨coeff_add_2, exists_uniform_integral_span_bound⟩ := exists_uniform_integral_span_bound (n * n)
  choose matrix_reduction_of_auxiliary_bounds hct using fun i => Int_101.ext s₀ (exists_limit_polynomial_system.cut.inv i).2.2.1
  generalize hK : N + 1 + (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero + 1) * coeff_add_2 = K
  refine ⟨K * 20 + (matrix_reduction_of_auxiliary_bounds 0 + matrix_reduction_of_auxiliary_bounds 1 + C₁ + n * n * N ^ 2 * C₂ * m₀), q, fun D ι X t s₁ exi_145 b ex => ?_⟩
  generalize hc : K * 20 + (matrix_reduction_of_auxiliary_bounds 0 + matrix_reduction_of_auxiliary_bounds 1 + C₁ + n * n * N ^ 2 * C₂ * m₀) = c
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ {i j}, i ≤ j → (X + 2) ^ i ≤ (X + 2) ^ j := Nat.pow_le_pow_right (by omega)
  obtain ⟨exi_138, -, valuation_bound_weighted_family, exists_uniform_adjoint_residual_bound⟩ := pushout_pushout D ι X t s₁ exi_145 b ex
  obtain ⟨-, S, complex_transform, coordinate_weight_family⟩ := exists_finite_level_transforms D X exi_145 s₁ b.2.2.2.2.1
  obtain ⟨F, _, _, _, ω, -, hω⟩ := polynomial_differentiation_condition_1.AnalyticMatrixFamilies.exists_field_representation_of_commutant s₁ exi_138
  obtain ⟨ε, G, g⟩ := exists_convex_equivariant_parametrization s₀ b hω
  have h₁ := b.2.2.2.1 _ h₀
  obtain ⟨τ, h_loc_13142⟩ : ∃ τ : (F →ₐ[ℚ] ℂ) → F →+* ℝ, ∀ φ x, φ x = τ φ x := ⟨fun φ => (IsTotallyReal.complexEmbedding_isReal φ.toRingHom).embedding,
    fun φ x => (ComplexEmbedding.IsReal.coe_embedding_apply _ x).symm⟩
  have hτ : ∀ x, (rational_trace F x : ℝ) = ∑ φ, τ φ x := fun x => Complex.ofReal_injective (by
    simp only [Complex.ofReal_sum, ← h_loc_13142, Complex.ofReal_ratCast]; exact trace_eq_sum_embeddings ℂ (K := ℚ) (L := F) (x := x))
  obtain ⟨h_loc_16306, wei_121, tez_100, twm_100⟩ := hat (R := F) p
  obtain ⟨η, a2, hη⟩ := twm_100 ε g.c
  obtain ⟨j, -, hj⟩ := g.mul_mem_of_compatible_extension b s₀ wei_121
  have deriv_eq_sub_base_value : minpoly_eq_of_monic_irreducible F a₀ * minpoly_eq_of_monic_irreducible F a₀ * η = j • η := (commute_of_mem_adjoin rfl a2).trans (polynomial_estimate_of_height_data hB fun u =>
    (zero_free_polydisc_mul hη tez_100 u).symm.trans ((congrArg (eval_extra_variable_mul F ρ₀ <| · *ᵥ u) hj).trans (coefficient_power_mem_range hη j u)))
  have h_le_1167 : η * η = η := polynomial_estimate_of_height_data hB fun u => (zero_free_polydisc_mul hη hη u).symm.trans ((congrArg (eval_extra_variable_mul F ρ₀ <| · *ᵥ u) g.g.analytic_at_matrix_of).trans (hη u))
  have h_le_3278 : ∀ k, η * minpoly_eq_of_monic_irreducible F (ρ₀ k) = eval_extra_variable_mul F ρ₀ (εᵀ k) := fun k => by rw [← eval_single_one, ← hη, mulVec_single_one]; rfl
  have h_loc_13048 : (D₀.n : ℚ) • η.map (rational_trace F) = (D.n : ℚ) • 1 := by
    rw [← mul_one (η.map _), ← hB, mul_sum, smul_sum, smul_sum]
    refine sum_congr rfl fun k _ => ?_
    have := fun l => congrFun₂ (g.exists_product_coeff_of_bounded_degree b s₀ s₁) l k
    rw [← mul_assoc, ← map_mul_rational_matrix_1, h_le_3278, map_linear_combination_matrix, ← smul_mul_assoc, ← smul_mul_assoc, smul_sum]
    simp only [Matrix.smul_apply, map_apply, smul_eq_mul, one_apply] at this
    simp [smul_smul, this]
  have := nontrivial_of_ne _ _ exists_limit_polynomial_system.pair.2
  have n0 := Nat.cast_ne_zero (R := ℚ).2 (Int_101.valuation_eq_uniformizer_pow_2 s₀).ne'
  have eta_pos : η ≠ 0 := fun e => smul_ne_zero (Nat.cast_ne_zero.2 (Int_101.valuation_eq_uniformizer_pow_2 s₁).ne') one_ne_zero (h_loc_13048.symm.trans (by simp [e]))
  have period_function_space : G ≠ 0 := fun e => eta_pos (polynomial_estimate_of_height_data hB fun u => (hη u).symm.trans (by simp [← g.i, e]))
  have h_loc_11183 : ∀ σ : F →+* ℝ, bifiltration_and_deriv_compatibility_of_over a₀ * bifiltration_and_deriv_compatibility_of_over a₀ * η.map σ = σ j • η.map σ := fun σ => by
    rw [← map_matrix_smul, ← deriv_eq_sub_base_value, Matrix.map_mul, Matrix.map_mul, map_rational_matrix_eq]; rfl
  have polynomial_family_relation_of_det_bound := fun σ => exi_106 p pos exists_limit_polynomial_system.pair.2 (h_loc_11183 σ) (generated_in_degree_map σ eta_pos)
  have φ₀ : F →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have : Nonempty (Fin D.n) := ⟨⟨0, Int_101.valuation_eq_uniformizer_pow_2 s₁⟩⟩
  have fr : Module.finrank ℚ F ≤ n * n := (LinearMap.finrank_le_finrank_of_injective (f := ω.toRatAlgHom.toLinearMap) ω.injective).trans (by
    simpa [Module.finrank_matrix] using Nat.mul_le_mul exi_145 exi_145)
  obtain ⟨Δ, s, d0, d1, cod, s0, is_term_sum, exists_subst_hom_preserving_constant, pr⟩ := exists_uniform_integral_span_bound F (ω.toRatAlgHom.toLinearMap ⁻¹' (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le '' S)) ((X + 2) ^ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero + 1) : ℕ) (N ^ 2 * j) fr
    (by exact_mod_cast (show 2 ≤ (X + 2) ^ 1 by simp).trans (exists_uniform_valuation_bound_of_is_algebraic (by omega)))
    (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 is_compatible_lie_extension.ne')) fun e => (polynomial_family_relation_of_det_bound (τ φ₀)).ne (by rw [e, map_zero])) (fun f _ => by
      rw [← Submodule.apply_mem_span_image_iff_mem_span (f := ω.toRatAlgHom.toLinearMap) ω.injective, Set.image_preimage_eq_of_subset
        (f := ω.toRatAlgHom.toLinearMap)
        fun w m => (hω w).1 (complex_transform.le (Submodule.subset_span m))]
      exact complex_transform.ge ((hω _).2 ⟨f, rfl⟩)) fun w ⟨A, m, e⟩ => ⟨integral_of_prime_tests ω.injective e, fun φ => by
      obtain ⟨v, v0, k⟩ := exists_eigenvector_of_left_eigenmatrix ((map_intertwining_relation (τ φ) (g.exists_integral_adjoint_separator w)).trans (by rw [← Matrix.map_mul, Matrix.smul_mul, Matrix.one_mul, map_matrix_smul])) (generated_in_degree_map _ period_function_space)
      have := coordinate_weight_family A m _ h₁ v
      rw [show A.map Int.cast = bifiltration_and_deriv_compatibility_of_over (ω w) from (Matrix.ext fun _ _ => (Rat.cast_intCast _).symm).trans (congrArg bifiltration_and_deriv_compatibility_of_over e), k, quadratic_forms_eq_sum_embeddings, mulVec_smul,
        smul_dotProduct, dotProduct_smul, smul_smul] at this
      have := le_of_mul_le_mul_right this ((local_approximation_bound.matrix_pos_def_of_mem h₁).dotProduct_mulVec_pos v0)
      rw [h_loc_13142, Complex.norm_real]
      exact abs_le_of_sq_le_sq ((pow_two _).trans_le (this.trans (by rw [← Nat.cast_pow, ← pow_mul]; exact_mod_cast exists_uniform_valuation_bound_of_is_algebraic (by omega)))) (by positivity)⟩
  obtain ⟨m, P, -, lt⟩ := E.ArithmeticCoordinates_2.exists_kernel_vector_or_bounded_multiplier (L := ⟨0, by simp, by simp⟩) (chain_matrix_conditions_iff_descends.2 fun x => by simp [ad]) h_le_1167
  have lq : ScaledAdjointPair_1 η P := ⟨lt.exists_base_coordinates_of_galois_stable_line, lt.inj, lt.exists_projected_preimage⟩
  have commute_of_commute_minpoly := fun A (h : Commute A (minpoly_eq_of_monic_irreducible F a₀)) => show Commute A η from commute_of_mem_adjoin h (mem_adjoin_of_mem_adjoin_square a2)
  choose ρ hρ using fun k => lq.ex (commute_of_commute_minpoly _ (commute_eval_extra_variable_base_change p (Gᵀ k)))
  obtain ⟨a, ha⟩ := lq.ex (commute_of_commute_minpoly _ ((Commute.refl _).smul_left (s * N)))
  have V : ScaledAdjointWitness ε G ρ₀ a₀ η P (s * N) j ρ a := ⟨lq, a2, hη, deriv_eq_sub_base_value, hρ, ha, mul_ne_zero s0 (Nat.cast_ne_zero.2 is_compatible_lie_extension.ne'), eta_pos, by
    rwa [mul_pow, mul_assoc]⟩
  choose e he using fun i => lq.ex (V.cartier_operator_of_perfect_field (complex_linear_part_basis i))
  obtain ⟨a', directional_valuation_bounds, ha'⟩ := V.up (Algebra.self_mem_adjoin_singleton _ _)
  have hz := fun Z φ => canonical_height_estimate_of_hypotheses.1 (aeval_pair_mem_1 (canonical_height_estimate_of_hypotheses.2 ((map_intertwining_relation (τ φ) ha').trans (congrArg (· * _) (map_rational_matrix_eq _ _))) :) Z :)
  have hz₀ := fun φ => (hz Z₀ φ).trans (congrArg (· * P.map (τ φ)) int_109)
  have ht := fun i => g.exists_ring_maps_with_nilpotent_images b (ex i).1 (ex i).2 (exists_limit_polynomial_system.cut.inv i).2.2.1
  have h_mem_911 : ∀ x y, (minpoly_eq_of_monic_irreducible F x, y) ∈ CanonicalAnticommutationRelations P → D₀.n * y.trace = D.n * x.trace := fun x y h => by
    rw [lq.trdeg_of_independent_coordinate_polynomials h, AddMonoidHom.map_trace (rational_trace F), map_rational_matrix_mul, ← smul_eq_mul, ← trace_smul, ← mul_smul_comm, h_loc_13048, mul_smul_comm, mul_one, trace_smul,
      smul_eq_mul]
  have pp := V.exi_114 hτ p g he ht f₀ (polynomial_family_relation_of_det_bound (τ φ₀)) hz₀ (Algebra.adjoin_le (Set.singleton_subset_iff.2 (base_change_mem_adjoin directional_valuation_bounds)) (aeval_mem_adjoin_singleton _ _))
    h₀ h₁ (fun i => ⟨(exists_uniform_adjoint_residual_bound i).1, (exists_uniform_adjoint_residual_bound i).2.1, (ex i).2, (exists_uniform_adjoint_residual_bound i).2.2.1⟩) valuation_bound_weighted_family (mul_left_cancel₀ n0 (by
      rw [h_mem_911 _ _ (he 0), h_mem_911 _ _ (he 1), trace_eq_rank_of_idempotent_1 (p.inv 0).2.2.2.1, trace_eq_rank_of_idempotent_1 (p.inv 1).2.2.2.1, p.cross.1]))
  have d := V.det p
  obtain ⟨r, tendsto_inv_pow_at_top_zero, r1, r2⟩ := b.1
  generalize hQ : N * r * Δ = Q
  have fin : ∀ i ≤ 20, ∀ A : transform_compatible m ℚ, (∀ u v, ((Q ^ i : ℕ) : ℚ) * A u v ∈ (⊥ : Subring ℚ)) → rational_matrix_bound_2 ((X + 2) ^ c) A := fun i l A h =>
    Int_101.projection_denominator_iff.2 ⟨_, by rw [← hQ]; positivity, (Nat.pow_le_pow_left (show Q ≤ (X + 2) ^ K by
      rw [← hQ, ← hK, pow_add, pow_succ, pow_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Int_101.translated_subobject_le _ _) (by omega)) (by exact_mod_cast d1)) _).trans
      ((pow_mul _ _ _).symm.trans_le (exists_uniform_valuation_bound_of_is_algebraic ((Nat.mul_le_mul_left _ l).trans (by omega)))), h⟩
  have iN : ∀ {b} {A : transform_compatible b ℚ}, (∀ u v, (A u v).den ∣ N) → intertwiner_subalgebra Q 1 (minpoly_eq_of_monic_irreducible F A) := fun h => denominator_bound_of_dvd fun u v =>
    (h u v).trans ⟨r * Δ, by rw [← hQ, pow_one, mul_assoc]⟩
  have finite_configuration_data : ∀ {b c} {A : Matrix (Fin b) (Fin c) F}, (∀ w, ∀ Z ∈ S, multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le Z = ω w → ∀ u v, (r : ℚ) * (w • A).map (rational_trace F) u v ∈ (⊥ : Subring ℚ)) →
      intertwiner_subalgebra Q 1 A := fun {_ _ A} h u v => by
    have := cod (r * A u v) fun w ⟨Z, m, e⟩ => (Subring.mem_bot.1 (h w Z m e u v)).imp fun z e => by
      rw [e, mul_left_comm, ← Rat.cast_natCast]; exact pm _ _ _
    convert mul_mem (natCast_mem _ N) (show _ ∈ integralClosure ℤ F from this) using 1
    rw [← hQ]; push_cast; ring
  have cl : ∀ {b c} {ψ : transform_compatible b ℚ} (A : Matrix (Fin b) (Fin c) F), ψ.det ≠ 0 → minpoly_eq_of_monic_irreducible F ψ⁻¹ * (minpoly_eq_of_monic_irreducible F ψ * A) = A := fun A h => by
    rw [← Matrix.mul_assoc, ← map_rational_matrix_mul_1, nonsing_inv_mul _ h.isUnit, matrix_invariant_one, Matrix.one_mul]
  have h_mem_2255 := (iN continuity_condition_9).mul (finite_configuration_data (A := minpoly_eq_of_monic_irreducible F (scaled_mul_mem_filtration D₀.L ℚ) * G) fun w Z _ e u v => by
    have k : minpoly_eq_of_monic_irreducible F (scaled_mul_mem_filtration D₀.L ℚ) = scaled_mul_mem_filtration D₀.L F := Matrix.ext fun _ _ => Rat.cast_intCast _
    rw [g.g.exists_dual_coordinate_expansion (k ▸ analytic_matrix_data.MatrixNorms.ind_102.scaled_mul_mem_filtration fun x => (chain_matrix_conditions_iff_descends.1 g.c x).symm) (C := ω w * ι) (by
      rw [map_rational_matrix_mul_1, ← Matrix.mul_assoc, g.o, Matrix.smul_mul, g.i]), ← g.scaled_mul_mem_filtration, ← e]
    simp only [mul_apply, transpose_apply, mul_sum, sum_mul, ← mul_assoc, mul_right_comm (r : ℚ)]
    refine sum_mem fun _ _ => sum_mem fun l _ => mul_mem (mul_mem ?_ (intCast_mem _ _)) (intCast_mem _ _)
    obtain ⟨k, e⟩ := r2 l u
    rw [e, mul_comm _ k, Nat.cast_mul, mul_assoc, Rat.den_mul_eq_num]
    exact mul_mem (natCast_mem _ _) (intCast_mem _ _))
  rw [cl _ (killing_det_ne_zero D₀.mem)] at h_mem_2255
  have h_loc_3930 : intertwiner_subalgebra Q 5 η := fun u v => by
    rw [← mul_one η, ← matrix_invariant_one, ← hB, polynomial_map_sum, mul_sum, Matrix.sum_apply, mul_sum]
    refine sum_mem fun k _ => ?_
    rw [map_rational_matrix_mul_1, ← mul_assoc η, h_le_3278, ← g.i]
    exact (((h_mem_2255.mul (denominator_bound_of_dvd (i := 1) fun u v => (r2 u v).trans ⟨N * Δ, by rw [← hQ]; ring⟩)).eval_extra_variable_mul (fun l => iN (n1 l)) k).mul (iN (power_growth_estimate_of_le_pow k))) u v
  obtain ⟨O, hO⟩ := lt.int
  have h_loc_202 : intertwiner_subalgebra Q 0 (O.map (extend_integer_vector F)) := fun u v => by rw [pow_zero, one_mul]; exact (O u v).2
  have h_loc_9411 : intertwiner_subalgebra Q 5 P := hO ▸ h_loc_3930.mul h_loc_202
  have exi_145 : ∀ i A B, (A, B) ∈ CanonicalAnticommutationRelations P → Commute A η → intertwiner_subalgebra Q i A → ∀ u v, ((Q ^ i : ℕ) : ℚ) * B u v ∈ (⊥ : Subring ℚ) := fun i A B h c k =>
    (k.mul h_loc_202).exi_145 lt ((partial_derivative_relations.1 h).trans (by rw [hO, ← Matrix.mul_assoc, c.eq, Matrix.mul_assoc]))
  have valuation_det_le_of_span : ∀ x : Algebra.adjoin ℚ (insert a₀ (Set.range ρ₀)), a₀ * x = x * a₀ := fun x => Algebra.commute_of_mem_adjoin_of_forall_mem_commute x.2
    (by rintro _ (rfl | ⟨k, rfl⟩); exacts [rfl, (p.lie k k).2.2])
  choose κ hκ using fun x => lq.ex (V.cartier_operator_of_perfect_field (valuation_det_le_of_span x))
  refine ⟨m, ρ, exists_valuation_comparison_family P h_loc_16503, a, _, e, ⟨⟨s₁, h₁, b.2.2.2.2.1.trans (by exact_mod_cast (show X ≤ (X + 2) ^ 1 by simp).trans (exists_uniform_valuation_bound_of_is_algebraic (by omega))),
    fun i => (exists_uniform_adjoint_residual_bound i).2.2.1⟩, ⟨pp, (V.exists_adjoin_coeffs_of_valuation_cover p (polynomial_family_relation_of_det_bound (τ φ₀))).1, ?_⟩, fun x h k => ?_, fun i x h k => ?_, ⟨fun k => fin 3 (by omega) _
      (exi_145 _ _ _ (hρ k) (commute_of_commute_minpoly _ (commute_eval_extra_variable_base_change p _)) (h_mem_2255.eval_extra_variable_mul (fun l => iN (n1 l)) k)), fin 11 (by omega) _
      (((show intertwiner_subalgebra Q 5 Pᵀ from fun u v => h_loc_9411 v u).mul (iN eight_mul_sq_le_add_three_cube)).mul h_loc_9411).trdeg_of_independent_coordinate_polynomials, fin 2 (by omega) _ ?_, Int_101.projection_denominator_iff.2 ⟨_, one_pos, le_rfl,
      exi_145 0 _ _ ha (commute_of_commute_minpoly _ ((Commute.refl _).smul_left _)) fun u v => ?_⟩, ?_, fun i => ⟨?_, fin 1 (by omega) _
      (exi_145 _ _ _ (he i) (V.cartier_operator_of_perfect_field (complex_linear_part_basis i)) (iN (polynomial_bound_by_sixth_power i)))⟩⟩, q0, fun i v h f => ?_, fun v => ?_⟩,
    ⟨⟨⟨⟨κ, lq.paired_splitting_comparison (hκ 1) one_pair_mem matrix_invariant_one⟩, fun x y => lq.paired_splitting_comparison (hκ _) (zero_free_polydisc_mul (hκ x) (hκ y)) (map_rational_matrix_mul_1 _ _)⟩, lq.paired_splitting_comparison (hκ 0) quotient_eq_zero_iff_eventually_zero matrix_lift_zero,
      fun x y => lq.paired_splitting_comparison (hκ _) (zero_free_polydisc_add (hκ x) (hκ y)) (map_add (exists_ring_realization_of_stabilizer F) _ _)⟩, fun r => lq.paired_splitting_comparison (A' := algebraMap ℚ _ r) (hκ _) (algebraMap_mem (CanonicalAnticommutationRelations P) r)
      ((exists_ring_realization_of_stabilizer F).commutes r)⟩, fun x => ⟨lq.adjoint_commutator_estimate (hκ x) ha ((Commute.map (valuation_det_le_of_span x).symm (exists_ring_realization_of_stabilizer F)).smul_right _), fun ⟨k, com_109, shifted_commutator_sandwich_eq_zero, h⟩ => fin 0 (by omega) _
      (exi_145 _ _ _ (hκ x) (V.cartier_operator_of_perfect_field (valuation_det_le_of_span x)) (denominator_bound_of_dvd fun u v => (h u v).trans (le_antisymm shifted_commutator_sandwich_eq_zero com_109).dvd)), fun k h => lq.paired_splitting_comparison (hκ x) (V.generator_pair_mem_relations p g k) (congrArg _ h),
      fun i h => lq.paired_splitting_comparison (hκ x) (he i) (congrArg _ h), fun y h => exists_spanning_families_of_power_bound (hκ x) (hκ y) ((map_rational_matrix_mul_1 _ᵀ _).symm.trans ((congrArg _ h).trans (map_rational_matrix_mul_1 _ _))),
      fun h => ?_⟩, ?_⟩
  · have J := fun φ => canonical_height_estimate_of_hypotheses.1 (exp_pair_mem_1 (coefficient_power_mem_range (canonical_height_estimate_of_hypotheses.2 (V.J (y := aeval_eq_zero_iff_of_prime_relation ι y₀) (y₀ := y₀) p (τ φ) (hz₀ φ)) :) (Real.pi / 2)) :)
    simp only [g.exists_algebraic_specialization_unit] at J
    exact .of_dotProduct_mulVec_pos ((trace_form_intertwining_sum hτ J).symm ▸ isSelfAdjoint_sum _ fun φ _ => isHermitian_conjTranspose_mul_mul _ pos.1 :
      IsHermitian (_ * coordinate_exponent_2 ρ _ _)) fun v n => dot_product_pos_of_intertwining hτ d J n fun φ => pos.dotProduct_mulVec_pos
  · obtain ⟨C, u, w, l⟩ := V.exists_prime_le_of_derivative_det_not_mem h
    obtain ⟨B, m, h⟩ := V.up (mem_of_linear_tests (Algebra.adjoin F {minpoly_eq_of_monic_irreducible F a₀}).toSubmodule fun φ => base_change_mem_adjoin (exists_limit_polynomial_system.congruent_up_to_unit_transfer _ (map_decomposition_coeff φ w) fun i =>
      l _ _ (V.generator_pair_mem_relations p g i) (p.lie i i).2.2 (Commute.sum_right _ _ _ fun i _ => Commute.smul_right (k i) _) φ))
    exact lq.paired_splitting_comparison h u rfl ▸ m
  · obtain ⟨C, u, w, l⟩ := V.exists_prime_le_of_derivative_det_not_mem h
    exact lq.adjoint_commutator_estimate u (he i) (mem_of_linear_tests (LinearMap.eqLocus (.mulRight F (minpoly_eq_of_monic_irreducible F (e₀ i))) (.mulLeft F (minpoly_eq_of_monic_irreducible F (e₀ i)))) fun φ => Commute.map
      (exists_limit_polynomial_system.exists_common_valuation_denominator i _ (map_decomposition_coeff φ w) fun y f => l _ _ (V.real_imag_entry_realizations p g y) (Commute.sum_right _ _ _ fun i _ => Commute.smul_right (p.lie i i).2.2 _)
        (k _ (by rw [mulVec_mulVec, (ex i).1, ← mulVec_mulVec, f])) φ) (exists_ring_realization_of_stabilizer F))
  · have := (iN mixed_sum_le_cube).mul (finite_configuration_data (A := minpoly_eq_of_monic_irreducible F h_loc_16503 * (P * minpoly_eq_of_monic_irreducible F (exists_valuation_comparison_family P h_loc_16503)⁻¹)) fun w Z m e u v => by
      obtain ⟨C, k⟩ := lq.exists_rational_functional_and_solution (w • 1 : transform_compatible m₀ F)
      have := intertwiner_subalgebra.exi_145 (Q := 1) (i := 0) lt (fun u v => by
        rw [pow_zero, one_mul, Matrix.smul_apply, one_apply]; split_ifs
        exacts [mul_mem (integral_of_prime_tests ω.injective e) (one_mem _), mul_mem (integral_of_prime_tests ω.injective e) (zero_mem _)]) k v u
      rw [← Matrix.mul_assoc, ← Matrix.smul_mul, map_mul_rational_matrix_1, lq.exists_dual_coordinate_expansion (V.uniform_bound_self_adjoint_integral_matrix p) (k.trans (by rw [mul_smul_comm, mul_one])),
        mul_nonsing_inv_cancel_right _ _ d.isUnit]
      exact mul_mem (natCast_mem _ _) (by simpa using this))
    rw [cl _ p.cm.2.1] at this
    exact this.exi_145 lt (by rw [← Matrix.mul_assoc, lq.fix])
  · rw [pow_zero, one_mul, Matrix.smul_apply, smul_eq_mul, mul_assoc]
    exact mul_mem is_term_sum (by simpa using denominator_bound_of_dvd (F := F) (Q := N) (i := 1) (by simpa using triple_mul_le_cube) u v)
  · rw [lq.trdeg_of_independent_coordinate_polynomials V.directional_valuation_bounds, smul_mul_assoc, one_mul, trace_smul, trace_eq_rank_of_idempotent_1 h_le_1167, ← Rat.cast_le (K := ℝ), Rat.cast_neg, hτ, ← sum_neg_distrib]
    refine (sum_le_card_nsmul _ _ (((X + 2) ^ (K * 2) * (N ^ 2 * C₂ * m₀) : ℕ) : ℝ) fun φ _ => ?_).trans ?_
    · obtain ⟨v, wed_100⟩ := not_forall.1 (mt ext_iff_mulVec.2 (generated_in_degree_map (τ φ) eta_pos))
      have k := c2 (η.map (τ φ) *ᵥ v)
      have l := PosDef.one.dotProduct_mulVec_pos (zero_mulVec v ▸ wed_100)
      rw [star_trivial, one_mulVec] at l
      rw [mulVec_mulVec, h_loc_11183, smul_mulVec, dotProduct_smul, smul_eq_mul, abs_mul, one_mulVec, abs_of_pos l, abs_of_neg (polynomial_family_relation_of_det_bound _)] at k
      have shifted_commutator_sandwich_eq_zero := exists_subst_hom_preserving_constant φ
      rw [h_loc_13142, Complex.norm_real, Real.norm_eq_abs, ← Nat.cast_pow, ← pow_mul] at shifted_commutator_sandwich_eq_zero
      have mul_106 := pow_le_pow_left₀ (abs_nonneg _) (shifted_commutator_sandwich_eq_zero.trans (Nat.cast_le.2 (exists_uniform_valuation_bound_of_is_algebraic (show _ ≤ K by omega)))) 2
      have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : (η.rank : ℝ) ≤ m₀ := Nat.cast_le.2 η.rank_le_width
      have := (polynomial_family_relation_of_det_bound (τ φ)).le
      rw [smul_eq_mul, map_mul, map_mul, map_pow, map_mul, map_natCast, map_natCast, mul_pow, ← sq_abs (τ φ s), mul_assoc, mul_assoc, ← mul_neg,
        ← mul_neg, ← neg_mul, pow_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow N, mul_assoc]
      exact mul_le_mul mul_106 (mul_le_mul_of_nonneg_left (mul_le_mul (le_of_mul_le_mul_right k l) ad_mul_vec_eq_inclusion_mul_ad_mul_projection (by positivity) (by positivity)) (by positivity))
        (mul_nonneg (by positivity) (mul_nonneg (by linarith) (by positivity))) (by positivity)
    · rw [nsmul_eq_mul, Rat.cast_natCast, ← Nat.cast_mul, Nat.cast_le, card_univ, AlgHom.card, mul_left_comm]
      refine (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ fr).trans (Int_101.translated_subobject_le _ X))).trans ((pow_add _ _ _).symm.trans_le (exists_uniform_valuation_bound_of_is_algebraic ?_))
      rw [← mul_assoc, ← mul_assoc]; omega
  · obtain ⟨t', u, w, l⟩ := hct i D ι X X b
    exact Int_101.lift_unique_of_jacobian b w (ex i).2 (u.trans (ex i).1.symm) ▸ Int_101.matrix_condition_mono l (exists_uniform_valuation_bound_of_is_algebraic (by fin_cases i <;> simp <;> omega))
  · rw [quadratic_forms_eq_sum_embeddings, pairing_eq_of_polynomial_constraint ((mem_positive_part_iff_1 h₁).1 h)]
    exact V.homogeneous_dehomogenization_bound hτ p g he ht f₀ (fun k => by rw [g.exists_algebraic_specialization_unit]; exact hq i) h f
  · have := V.trdeg_quotient_ker_of_independent_vars hτ p g (b := 1) (B := 1) (matrix_invariant_one (R := F) ▸ one_pair_mem) (Commute.one_right _) v
    simp only [rational_transform_eq, map_one, mul_one] at this
    rw [this, (g.quadratic_forms_eq_sum_embeddings hτ).2, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun φ _ => ((congrArg _ ?_).trans_le (c1 _)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((Int_101.translated_subobject_le _ X).trans (exists_uniform_valuation_bound_of_is_algebraic (by omega)))) (Int_101.quadratic_form_nonneg_of_mem h₀ _)))
    generalize G.map (τ φ) *ᵥ v = u
    rw [optional_sum_weight, pow_two, sum_mul_sum]
    simp only [smul_mul_smul_comm, trace_sum, trace_smul, dotProduct, mulVec, of_apply, mul_sum, smul_eq_mul, mul_assoc, mul_comm (trace _)]
  · obtain rfl : κ x = a' := lq.paired_splitting_comparison (hκ x) ha' (congrArg _ h)
    exact ⟨directional_valuation_bounds, fun Z k => cancel_mapped_family hτ d fun φ => (hz₀ φ).trans (k ▸ (hz Z φ).symm)⟩
  · have := h_mem_911 1 1 (matrix_invariant_one (R := F) ▸ one_pair_mem)
    rw [trace_one, trace_one, Fintype.card_fin, Fintype.card_fin, mul_comm, mul_comm (D.n : ℚ)] at this
    exact_mod_cast this

end finite_scale_index.is_adjoint_weight_basis.NumberFieldLinearAlgebra
