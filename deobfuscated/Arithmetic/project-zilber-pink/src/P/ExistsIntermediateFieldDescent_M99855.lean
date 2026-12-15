import P.TendstoOfFlatValuationTransfer_M53612
import P.FiniteComparisonData_M80093
import P.EquivariantDomainMap_M96860
import P.OrthogonalRelationExpansion_M41650
import P.HomogeneousSumEqModIffAevalEq_M31669
import P.ExistsGeometricBoundOfGenerators_M57893

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.H
open Polynomial Finset Matrix IsHypersurfacePresentation finite_scale_index.L

theorem projection_sum_smul_eq_self : ThetaLevelHypotheses := fun _ h => IntermediateField.mem_bot.1 (has_prescribed_valuation_exponents.orthogonal_relation_expansion ⊥ fun σ _ => h σ)
variable {n : ℕ} {L : IntegralLieBracket n} {S : Finset ℂ} {P : ℚ[X]}
theorem ad_base_change (K : Type) [Field K] [CharZero K] (x : complex_coordinate_condition n ℚ) : quadratic_form_eq_neg_trace K (ad L ℚ x) = ad L K (algebraMap ℚ K ∘ x) := by
  ext; simp [ad, Matrix.sum_apply, Rat.smul_def]
theorem integral_of_integer_matrix (A : transform_compatible n ℤ) : IsIntegral ℤ (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le A) :=
  map_isIntegral_int (Int.castRingHom ℚ).mapMatrix (Algebra.IsIntegral.isIntegral A)
theorem exi_145 {K : Type} [Field K] [Algebra ℚ K] [Algebra K ℂ] {x r : K} (h : aeval (algebraMap K ℂ x) P = algebraMap K ℂ r) :
    aeval x P = r := (algebraMap K ℂ).injective ((aeval_algebraMap_apply ℂ x P).symm.trans h)
theorem bounded_ratio_multiplier_of_joint_hypotheses {t : complex_coordinate_condition n ℚ} (h : satisfies_spectral_condition S (ad L ℚ t)) (m : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S → aeval (a + b) P = aeval a P * aeval b P) :
    SurjectiveParabolicLieEndomorphism L (aeval (ad L ℚ t) P) := fun x => injective_rational_matrix_extension (K := ℂ) (by
  have E := fun {v b} e => rat_aeval_mul_vec_of_eigenvector (K := ℂ) (A := ad L ℚ t) (v := v) (b := b) e P
  rw [map_mul, map_mul, ad_base_change ℂ x, ad_base_change ℂ (_ *ᵥ x), ← complexification_mul_vec_rat]
  generalize quadratic_form_eq_neg_trace ℂ (aeval (ad L ℚ t) P) = g at E
  refine h.ext (f := LinearMap.mulLeft ℂ g ∘ₗ matrix_to_derivation_polynomial L ℂ) (f' := LinearMap.mulRight ℂ g ∘ₗ matrix_to_derivation_polynomial L ℂ ∘ₗ toLin' g) (fun a map_tensor_action_1 u map_partial_sum => ?_) _
  refine Matrix.ext_of_mulVec_single fun i => h.ext (f := toLin' (g * ad L ℂ u)) (f' := toLin' (ad L ℂ (g *ᵥ u) * g))
    (fun b combine_algebra_blocks v ev => ?_) _
  have e : quadratic_form_eq_neg_trace ℂ (ad L ℚ t) *ᵥ ad L ℂ u *ᵥ v = (a + b) • ad L ℂ u *ᵥ v := by
    rw [ad_base_change] at map_partial_sum ev ⊢
    rw [exists_section_derivative_matrix, map_partial_sum, ev, ad_smul_of_comm_ring, smul_mulVec, mulVec_smul, add_smul]
  rw [toLin'_apply, toLin'_apply, ← mulVec_mulVec, ← mulVec_mulVec, E e, E map_partial_sum, E ev, ad_smul_of_comm_ring, smul_mulVec, mulVec_smul, smul_smul]
  by_cases z : ad L ℂ u *ᵥ v = 0
  · rw [z, smul_zero, smul_zero]
  · rw [m a map_tensor_action_1 b combine_algebra_blocks (h.pow_mul_mem_of_span_mul_le e z)])
theorem separable_minpoly_ad_of_mul_vec_eq_zero {y : complex_coordinate_condition n ℝ} (h : y ∈ homogeneous_system_of_integral_extension L) {t : complex_coordinate_condition n ℚ} (e : ad L ℝ y *ᵥ cartier_operator_of_perfect_field t = 0) : (minpoly ℚ (ad L ℚ t)).Separable := by
  refine minpoly_separable_of_commute (fiber_matrix_pos_def h) ?_ (Commute.refl _).neg_right
  have c := ad_mul_vec_eq_commutator (L := L) y (cartier_operator_of_perfect_field t)
  rw [e, ad_zero_2] at c
  rw [show quadratic_form_eq_neg_trace ℝ (ad L ℚ t) = ad L ℝ (cartier_operator_of_perfect_field t) from ad_base_change ℝ t, finite_type_of_open_fiber_point, mul_neg, ← mul_assoc, transpose_ad_mul_eq_neg_mul_ad, affine_map_intertwines, two_smul]
  linear_combination (norm := noncomm_ring) 2 * (scaled_mul_mem_filtration L ℝ * (ad L ℝ y * c + c * ad L ℝ y))

theorem exists_aeval_compatible_specialization (weighted_projectors_mul_inverse : has_prescribed_valuation_exponents.field_extension_polynomial_condition) : bounded_witness_of_ad_mul_vec_eq_zero := fun D => by
  classical
  obtain ⟨c, hc⟩ := exists_quartic_duplication_matrix projection_sum_smul_eq_self (D.n + 1)
  obtain ⟨C, hC⟩ := (Set.finite_range fun i => ∑ j, ∑ k, (D.L.c k i j).natAbs).bddAbove
  refine ⟨(C + 1 + 1) * (2 * (D.n + 1) * (D.n + 1) + c), fun y hy t B hB e => ?_⟩
  have eT : ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) = multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le (ad D.L ℤ t) := by
    ext; simp only [ad, multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply]; simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]
  have specialize_coefficients : quadratic_form_eq_neg_trace ℝ (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)) *ᵥ y = (0 : ℝ) • y := by
    rw [show quadratic_form_eq_neg_trace ℝ (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)) = ad D.L ℝ (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)) from ad_base_change ℝ _, ad_mul_vec_eq_neg_swap, e, neg_zero, zero_smul]
  have h := (spectral_condition_of_separable_minpoly (separable_minpoly_ad_of_mul_vec_eq_zero (connectedComponentIn_subset _ _ hy) e)).mono (subset_insert 0 _)
  have st : RationalBoxApproximation (insert 0 (polynomial_relation_of_integral (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)))) := fun σ b => by rw [mem_insert, mem_insert, rational_box_approximation_of_relation σ b, map_eq_zero]
  have cd := (card_insert_le 0 _).trans (Nat.succ_le_succ (polynomial_relation_card_le (A := ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t))))
  have z := mem_insert_self 0 (polynomial_relation_of_integral (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)))
  have hS : ∀ b ∈ insert 0 (polynomial_relation_of_integral (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t))), IntegerEigenvalueFiltration b ∧ ‖b‖ ≤ (C * B : ℕ) := fun b m => by
    rcases mem_insert.1 m with rfl | m
    · exact ⟨isIntegral_zero, norm_zero.trans_le (Nat.cast_nonneg _)⟩
    obtain ⟨v, v0, ev⟩ := exists_trace_eigenvector m
    refine ⟨factorial_smul_is_integral (eT ▸ integral_of_integer_matrix _) ev v0, norm_eigenvalue_le_1 (fun i => ?_) (Nat.cast_nonneg _) ev v0⟩
    refine le_trans ?_ (Nat.cast_le.2 (Nat.mul_le_mul_right B (hC ⟨i, rfl⟩)))
    rw [sum_mul, Nat.cast_sum, ad_base_change]
    refine sum_le_sum fun j _ => ?_
    rw [sum_mul, Nat.cast_sum, ad, Matrix.sum_apply]
    refine norm_sum_le_of_le _ fun k _ => ?_
    have : |(t k : ℝ)| ≤ B := by exact_mod_cast hB k
    simpa [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Nat.cast_natAbs, mul_comm] using mul_le_mul_of_nonneg_left this (abs_nonneg (D.L.c k i j : ℝ))
  generalize insert 0 (polynomial_relation_of_integral (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t))) = S at h st cd z hS
  obtain ⟨F, W, eventually_zero_of_wronskian_eq_zero, wronskian_linear_combination_eventually, constraint_indicator_product, joint_observable_filtration, binary_cubic_value_1, dedekind_weierstrass_of_integrality⟩ := hc S _ cd st z hS
  obtain ⟨d, d0, dl, hd⟩ := h.den projection_sum_smul_eq_self st (R := C * B) cd one_pos (fun i j => by simpa [eT, multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le] using integer_eigenvalue_filtration _) (by simpa using hS)
  have fixed_subfield : F 0 = 1 := mul_left_cancel₀ (joint_observable_filtration 0).1 (by rw [← binary_cubic_value_1 0 z 0 z (by rwa [add_zero]), add_zero, mul_one])
  obtain ⟨P, hP⟩ := exists_polynomial_on_weight_spaces projection_sum_smul_eq_self st (Set.injOn_id _) (fun _ _ _ => rfl) fun σ b _ => constraint_indicator_product σ b
  obtain ⟨Q, hQ⟩ := exists_polynomial_on_weight_spaces projection_sum_smul_eq_self st (F := fun b => (F b)⁻¹) (Set.injOn_id _) (fun _ _ _ => rfl) fun σ b _ => by rw [map_inv₀, constraint_indicator_product]
  simp only [id] at hP hQ
  have ist_101 : aeval (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)) Q * aeval (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)) P = 1 := (map_mul _ _ _).symm.trans
    ((h.eq fun b m => by rw [map_mul, map_one, hP b m, hQ b m, inv_mul_cancel₀ (joint_observable_filtration b).1]).trans (map_one _))
  have ite_101 := mul_eq_one_comm.1 ist_101
  have hm := bounded_ratio_multiplier_of_joint_hypotheses h fun a map_tensor_action_1 b combine_algebra_blocks m => by rw [hP a map_tensor_action_1, hP b combine_algebra_blocks, hP _ m, binary_cubic_value_1 a map_tensor_action_1 b combine_algebra_blocks m]
  have exists_map_of_commuting_action : ∀ P : ℚ[X], aeval (0 : ℂ) P = 1 → exists_positive_trace_ratio (aeval (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)) P) *ᵥ y = y := fun P h =>
    (rat_aeval_mul_vec_of_eigenvector specialize_coefficients P).trans (by rw [exi_145 (r := 1) (by rwa [map_zero, map_one]), one_smul])
  have exists_continuous_polynomial_divided_difference : ∀ P : ℚ[X], (∀ b ∈ S, IntegerEigenvalueFiltration (W * aeval b P)) → ∀ i j, ((d * W : ℕ) * aeval (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)) P i j).den = 1 := fun P h i j => by
    obtain ⟨z, hz⟩ := hd ((W : ℚ) • aeval (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)) P) (fun b m => ⟨_, h b m, fun v e => by
      rw [map_smul, smul_mulVec, rat_aeval_mul_vec_of_eigenvector e, mul_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]⟩) i j
    rw [Nat.cast_mul, mul_assoc, ← show (z : ℚ) = d * (W * _) from hz, Rat.den_intCast]
  refine ⟨_, d * W, ?_, ⟨mul_pos d0 eventually_zero_of_wronskian_eq_zero, (weighted_projectors_mul_inverse D y hy _ hm (det_ne_zero_of_left_inverse ist_101) (exists_map_of_commuting_action P ((hP 0 z).trans fixed_subfield))).1.2.2, _,
    (weighted_projectors_mul_inverse D y hy _ (hm.exi_104 ite_101) (det_ne_zero_of_left_inverse ite_101) (exists_map_of_commuting_action Q (by rw [hQ 0 z, fixed_subfield, inv_one]))).1.2.2, ist_101, ite_101, fun i j =>
    ⟨exists_continuous_polynomial_divided_difference P (fun b m => hP b m ▸ (joint_observable_filtration b).2.1) i j, exists_continuous_polynomial_divided_difference Q (fun b m => hQ b m ▸ (joint_observable_filtration b).2.2) j i⟩⟩, aeval_mem_adjoin_singleton ℚ _,
    fun m m0 => ?_⟩
  · rw [pow_mul]
    refine ((Nat.mul_le_mul dl wronskian_linear_combination_eventually).trans_eq (pow_add _ _ _).symm).trans (Nat.pow_le_pow_left ?_ _)
    rw [pow_succ]; exact le_trans (by nlinarith) (Nat.mul_le_mul_right _ (translated_subobject_le _ B))
  obtain ⟨G, hG⟩ := exists_polynomial_on_weight_spaces projection_sum_smul_eq_self st (F := id) (dedekind_weierstrass_of_integrality m m0) (fun σ b _ => by rw [map_pow, constraint_indicator_product]) fun _ _ _ => rfl
  have h_loc_16674 : aeval (aeval (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)) P ^ m) G = ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t) := by
    rw [← map_pow, aeval_algHom_apply]
    exact (h.eq fun b combine_algebra_blocks => by rw [← aeval_algHom_apply, map_pow, hP b combine_algebra_blocks, aeval_X]; exact hG b combine_algebra_blocks).trans (aeval_X _)
  refine ⟨Set.mem_of_eq_of_mem h_loc_16674.symm (aeval_mem_adjoin_singleton ℚ _), fun a => ⟨fun e => ?_, fun e => ?_⟩⟩
  · rw [← h_loc_16674, polynomial_mul_vec_eigenvector (e.trans (one_smul ℚ a).symm), exi_145 (r := 0) (by simpa [fixed_subfield] using hG 0 z), zero_smul]
  · rw [← map_pow, polynomial_mul_vec_eigenvector (e.trans (zero_smul ℚ a).symm), exi_145 (r := 1) (by simp [hP 0 z, fixed_subfield]), one_smul]

theorem den (sp : has_prescribed_valuation_exponents.integer_polynomial_root_and_separation_bounds) (weighted_projectors_mul_inverse : has_prescribed_valuation_exponents.field_extension_polynomial_condition) : intermediate_field_polynomial_condition_5 := fun D => ⟨2 * D.n * D.n, fun 𝔱 x δ₀ δ N N' homogeneous_relation_matrix h₀ h ⟨is_compatible_lie_extension, _, A, _, hA, _⟩ l => by
  have a : ∀ δ, root_datum_compatible D 𝔱 δ → (minpoly ℚ δ).Separable ∧ ∀ b ∈ polynomial_relation_of_integral δ, ‖b‖ = 1 := fun δ h =>
    have := weighted_projectors_mul_inverse D x homogeneous_relation_matrix.1.1 δ h.1.1 h.2.1 ((mul_vec_mem_of_generators (W := LinearMap.eqLocus (toLin' (exists_positive_trace_ratio δ)) LinearMap.id)).2
      (fun a m => (lifted_matrix_mul_vec δ a).trans (congrArg cartier_operator_of_perfect_field (h.2.2 a m))) homogeneous_relation_matrix.1.2.2)
    ⟨this.2.1, fun b m => this.2.2.1 b (mem_rootSet.2 ⟨algebraic_independent_of_generation _, mem_polynomial_relation_iff_aeval_minpoly.1 m⟩)⟩
  have cont_diff_at_smul_fderiv_apply : ∀ {g : transform_compatible D.n ℚ} {v : complex_coordinate_condition D.n ℂ} {b : ℂ} (N : ℕ), quadratic_form_eq_neg_trace ℂ g *ᵥ v = b • v → quadratic_form_eq_neg_trace ℂ ((N : ℚ) • g) *ᵥ v = (N * b) • v :=
    fun N e => by rw [map_smul, smul_mulVec, e, mul_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  obtain ⟨s, u⟩ := a _ h₀
  obtain ⟨l1, exists_square_decomposition_of_quartic⟩ := exists_finite_coordinates_of_rel_prime s h₀.2.2 l
  refine ⟨s, fun a => ⟨l1 a, h₀.2.2 a⟩, fun exists_symplectic_action_with_shift i => ?_⟩
  obtain ⟨d, d0, dl, hd⟩ := (spectral_condition_of_separable_minpoly s).den projection_sum_smul_eq_self rational_box_approximation_of_relation (R := N) polynomial_relation_card_le is_compatible_lie_extension (fun i j => by
    have := congrArg (fun B : transform_compatible D.n ℚ => (B i j : ℂ)) hA
    simp only [multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] at this
    exact this ▸ integer_eigenvalue_filtration _) fun b m => by
      obtain ⟨v, v0, e⟩ := exists_trace_eigenvector m
      exact ⟨factorial_smul_is_integral (hA ▸ integral_of_integer_matrix A) (cont_diff_at_smul_fderiv_apply N e) v0, by rw [norm_mul, u b m, mul_one, Complex.norm_natCast]⟩
  obtain ⟨δ₁, -, pl, -⟩ := sp D 𝔱 x homogeneous_relation_matrix
  have c : δ * δ₀ = δ₀ * δ := by
    obtain ⟨P, rfl⟩ := pl δ h
    obtain ⟨Q, rfl⟩ := pl δ₀ h₀
    rw [← map_mul, ← map_mul, mul_comm]
  have k : ∀ b ∈ polynomial_relation_of_integral δ₀, ∃ a : ℂ, IntegerEigenvalueFiltration (N' * a) ∧ ‖a‖ = 1 ∧ ∀ v, quadratic_form_eq_neg_trace ℂ δ₀ *ᵥ v = b • v → quadratic_form_eq_neg_trace ℂ δ *ᵥ v = a • v := fun b m => by
    obtain ⟨r, hr⟩ := exists_square_decomposition_of_quartic δ c h.2.2 b m
    obtain ⟨v, v0, e⟩ := exists_trace_eigenvector m
    exact ⟨r, factorial_smul_is_integral i (cont_diff_at_smul_fderiv_apply N' (hr v e)) v0, (a δ h).2 r ((spectral_condition_of_separable_minpoly (a δ h).1).pow_mul_mem_of_span_mul_le (hr v e) v0), hr⟩
  choose Z int_109 using hd ((N' : ℚ) • δ) fun b m => (k b m).elim fun r hr => ⟨_, hr.1, fun v e => cont_diff_at_smul_fderiv_apply N' (hr.2.2 v e)⟩
  choose Z' hZ' using hd ((N' : ℚ) • δ⁻¹) fun b m => (k b m).elim fun r hr => ⟨N' * r⁻¹, by
    rw [Complex.inv_eq_conj hr.2.1, ← map_natCast (starRingEnd ℂ), ← map_mul]
    exact map_isIntegral_int _ hr.1, fun v e => cont_diff_at_smul_fderiv_apply N' (by
      rw [eq_inv_smul_iff₀ (norm_ne_zero_iff.1 (hr.2.1.trans_ne one_ne_zero)), ← mulVec_smul, ← hr.2.2 v e, mulVec_mulVec, ← map_mul,
        nonsing_inv_mul _ h.2.1.isUnit, map_one, one_mulVec])⟩
  refine ⟨d, dl, mul_pos d0 exists_symplectic_action_with_shift, h.2.1, of Z, of Z', Matrix.ext fun i j => (int_109 i j).trans ?_, Matrix.ext fun i j => (hZ' i j).trans ?_⟩ <;>
  simp [mul_assoc]⟩

end finite_scale_index.RankedValueSpace.H
