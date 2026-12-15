import P.CompressedLinearCombination_M29677
import P.ExistsIntegralAdjointSeparator_M92333

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition.Adj_101
open Matrix Module finite_scale_index.L finite_scale_index.Top.U NumberField finite_scale_index.E.ArithmeticCoordinates_2

theorem bilinear_zero_and_self : trace_decomposition_and_discriminant_integrality := by
  intro F _ _ _ D₀ ε s c id ε0 e2
  replace c := chain_matrix_conditions_iff_descends.2 c
  obtain ⟨m, P, hm, h⟩ := exists_kernel_vector_or_bounded_multiplier c id
  obtain ⟨L', l⟩ := h.exists_simple_lie_retract
  obtain ⟨ω, hω⟩ := h.exists_integral_adjoint_separator
  obtain ⟨ι, hι⟩ := h.integer_matrix_extension_factor (k := D₀.n) 1
  rw [Matrix.map_one _ (map_zero _) (map_one _), mul_one] at hι
  have pt := fun y (p : y ∈ homogeneous_system_of_integral_extension D₀.L) => h.field_range_le_of_ratios_generate l hι p
  have gen : ∀ f x, P *ᵥ Top.U.exists_homogeneous_polynomial_over_algebra F (ω f *ᵥ pairing_condition_of_abs_det_le ι *ᵥ x) = ε *ᵥ (f • Top.U.exists_homogeneous_polynomial_over_algebra F x) := fun f x => by
    rw [← rat_matrix_mul_vec_scalar_extension, ← rat_matrix_mul_vec_scalar_extension, mulVec_mulVec, hω, mulVec_mulVec, Matrix.smul_mul, hι, smul_mulVec, mulVec_smul]
  have bounded_polynomial_projection : ∀ x w, P *ᵥ Top.U.exists_homogeneous_polynomial_over_algebra F x = ε *ᵥ w → x = ∑ i, ω (w i) *ᵥ pairing_condition_of_abs_det_le ι *ᵥ Pi.single i 1 := fun x w q => h.eq_of_projected_substitution_eq (by
    rw [show Top.U.exists_homogeneous_polynomial_over_algebra F (∑ i, ω (w i) *ᵥ pairing_condition_of_abs_det_le ι *ᵥ Pi.single i 1) = ∑ i, Top.U.exists_homogeneous_polynomial_over_algebra F (ω (w i) *ᵥ pairing_condition_of_abs_det_le ι *ᵥ Pi.single i 1) from
      funext fun a => by simp only [Top.U.exists_homogeneous_polynomial_over_algebra, Finset.sum_apply, Rat.cast_sum], mulVec_sum, q, congrArg ε.mulVec (pi_eq_sum_univ' w),
      mulVec_sum]
    simp only [gen, substitution_single_one])
  have dq := fun x => bounded_polynomial_projection x (P *ᵥ Top.U.exists_homogeneous_polynomial_over_algebra F x) (by rw [mulVec_mulVec, h.exists_base_coordinates_of_galois_stable_line])
  have add_lt_of_lt_1 : ∀ x, P * minpoly_eq_of_monic_irreducible F (ad L' ℚ (pairing_condition_of_abs_det_le ι *ᵥ x)) = minpoly_eq_of_monic_irreducible F (ad D₀.L ℚ x) * P := fun x => by
    rw [← ad_base_change_1, l, ← rat_matrix_mul_vec_scalar_extension, mulVec_mulVec, hι, h.ad_projected_mul_eq, ad_base_change_1]
  have lie_hom_of_commutator : ∀ x, pairing_condition_of_abs_det_le ι * ad D₀.L ℚ x = ad L' ℚ (pairing_condition_of_abs_det_le ι *ᵥ x) * pairing_condition_of_abs_det_le ι := fun x => h.vec_mul_injective_mul_representation (by
    rw [map_rational_matrix_mul_1, map_rational_matrix_mul_1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, add_lt_of_lt_1, Matrix.mul_assoc _ P, hι, ← ad_base_change_1, chain_matrix_conditions_iff_descends.1 c])
  have ker := (s.2 (LinearMap.ker (pairing_condition_of_abs_det_le ι).mulVecLin) fun x y (e : pairing_condition_of_abs_det_le ι *ᵥ y = 0) => show pairing_condition_of_abs_det_le ι *ᵥ _ = 0 by
    rw [mulVec_mulVec, lie_hom_of_commutator, ← mulVec_mulVec, e, mulVec_zero]).resolve_right fun t => ε0 (by
      rw [← hι, ext_iff_mulVec.2 fun v => (show pairing_condition_of_abs_det_le ι *ᵥ v = 0 from t.ge (Submodule.mem_top (x := v))).trans (zero_mulVec v).symm,
        matrix_lift_zero, Matrix.mul_zero])
  have h_loc_22719 : ∀ (f : F) (A : transform_compatible m ℚ), P * minpoly_eq_of_monic_irreducible F A = f • P → A ∈ eval_two_relation_of_algebraic_coefficients L' ℚ := fun f A e => chain_matrix_conditions_iff_descends.2 fun z => h.vec_mul_injective_mul_representation (by
    rw [map_rational_matrix_mul_1, map_rational_matrix_mul_1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e, ← ad_base_change_1, Matrix.smul_mul, l, Matrix.mul_assoc, e, Matrix.mul_smul])
  have option_equiv_left_rename_some := fun f => h_loc_22719 f _ (hω f)
  have cn : ∀ ψ ∈ eval_two_relation_of_algebraic_coefficients L' ℚ, ∃ f, ω f = ψ := fun ψ a => by
    have b : P * minpoly_eq_of_monic_irreducible F (ψ * pairing_condition_of_abs_det_le ι) ∈ eval_two_relation_of_algebraic_coefficients D₀.L F := mem_of_commute_ad fun x => by
      rw [Matrix.mul_assoc, ← map_rational_matrix_mul_1, Matrix.mul_assoc, lie_hom_of_commutator, ← Matrix.mul_assoc ψ, chain_matrix_conditions_iff_descends.1 a, Matrix.mul_assoc, map_rational_matrix_mul_1,
        ← Matrix.mul_assoc, add_lt_of_lt_1, Matrix.mul_assoc]
    obtain ⟨t, q⟩ := e2 _ (chain_matrix_conditions_iff_descends.1 b)
    rw [← Matrix.mul_assoc, h.exists_base_coordinates_of_galois_stable_line, ← hι, ← Matrix.smul_mul, ← hω, Matrix.mul_assoc, ← map_rational_matrix_mul_1] at q
    refine ⟨t, ext_iff_mulVec.2 fun x => ?_⟩
    rw [dq x, mulVec_sum, mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mulVec_mulVec, mulVec_mulVec _ ψ, mul_comm_of_special_dimension (pt _ D₀.mem) (option_equiv_left_rename_some t) (option_equiv_left_rename_some _), mul_comm_of_special_dimension (pt _ D₀.mem) a (option_equiv_left_rename_some _), ← mulVec_mulVec,
      ← mulVec_mulVec, mulVec_mulVec _ ψ, h.vec_mul_injective_mul_representation q, ← mulVec_mulVec]
  obtain ⟨P₀, q⟩ := h.int
  choose O hO using fun f : 𝓞 F => h.integer_matrix_extension_factor (f • P₀)
  replace hO (f : 𝓞 F) : P * minpoly_eq_of_monic_irreducible F (pairing_condition_of_abs_det_le (O f)) = (f : F) • P := by
    rw [hO, q, ← Matrix.mul_smul]; exact congrArg _ (Matrix.ext fun _ _ => map_mul (extend_integer_vector F) _ _)
  have sum_imaginary_smul_eq {a b : ℕ} {A B : Matrix (Fin a) (Fin b) ℤ} (e : A.map (Int.castRingHom ℚ) = B.map (Int.castRingHom ℚ)) : A = B :=
    Matrix.map_injective Int.cast_injective e
  refine ⟨⟨m, L', _, pt _ D₀.mem⟩, P, ι, D₀.n * m, fun i => O (P₀ (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2),
    fun i => single (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 1, ⟨valuative_differential_of_division (fun z => s.1 ?_) fun a u z => ?_, hm,
    ⟨⟨1, one_pos, le_rfl, fun i k => (Rat.den_intCast _).dvd⟩, ?_, lie_hom_of_commutator, fun y a => maps_to_substitution_relations pt a, (Int.abs_eq_natAbs _).le,
      fun x _ => ?_⟩, h.bound l D₀.mem, fun a u => ?_⟩, ⟨sum_imaginary_smul_eq (h.vec_mul_injective_mul_representation ?_), fun i a _ => ⟨trivial, fun b _ => ?_⟩⟩, h.exists_base_coordinates_of_galois_stable_line,
    (congrArg _ (minpoly_eq_map_int ι).symm).trans hι, l, fun f => ⟨ω f, chain_matrix_conditions_iff_descends.1 (option_equiv_left_rename_some f), hω f⟩, Matrix.ext fun i k => ?_, fun i k => ?_⟩
  · have : D₀.y₀ ∈ derivation_residue_set ((⊥ : RootCorootAxioms m).comap (pairing_condition_of_abs_det_le ι).mulVecLin) := mem_residue_set_comap.2 ((show exists_positive_trace_ratio (pairing_condition_of_abs_det_le ι) *ᵥ D₀.y₀ = 0 from z) ▸ zero_mem _)
    rw [Submodule.comap_bot, ker] at this
    exact (mul_vec_mem_of_generators (W := ⊥)).2 (fun x a => by rw [(Submodule.mem_bot ℚ).1 a]; exact funext fun _ => Rat.cast_zero) this
  · obtain ⟨f, rfl⟩ := cn a u
    exact ⟨ω f⁻¹, by rw [← map_mul, mul_inv_cancel₀ fun q => z (by rw [q, map_zero]), map_one]⟩
  · exact (LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 ker)).trans (finrank_fin_fun ℚ)
  · rw [dq x]
    exact sum_mem fun i _ => Submodule.subset_span ⟨_, _, chain_matrix_conditions_iff_descends.1 (option_equiv_left_rename_some _), rfl⟩
  · obtain ⟨t, e⟩ := e2 _ (chain_matrix_conditions_iff_descends.1 (special_dimension_map_mem (R := F) (chain_matrix_conditions_iff_descends.2 u)))
    refine ⟨ω t, chain_matrix_conditions_iff_descends.1 (option_equiv_left_rename_some t), h.vec_mul_injective_mul_representation (A := pairing_condition_of_abs_det_le ι * a) (B := ω t * pairing_condition_of_abs_det_le ι) ?_⟩
    rw [map_rational_matrix_mul_1, map_rational_matrix_mul_1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hω, Matrix.smul_mul, hι, e]
  · have e (p : Fin D₀.n × Fin m) : P * minpoly_eq_of_monic_irreducible F ((Int.castRingHom ℚ).mapMatrix (O (P₀ p.1 p.2) * ι * single p.1 p.2 (1 : ℤ))) =
        ε * single p.1 p.2 (P₀.map (extend_integer_vector F) p.1 p.2) := by
      rw [RingHom.mapMatrix_apply, local_number_field_estimate, local_number_field_estimate, map_rational_matrix_mul_1, map_rational_matrix_mul_1, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      erw [hO, Matrix.smul_mul, hι]
      rw [Matrix.smul_mul, ← Matrix.mul_smul]
      refine congrArg _ (Matrix.ext fun a b => ?_)
      simp only [Matrix.smul_apply, minpoly_eq_of_monic_irreducible, map_apply, single, of_apply]
      split_ifs <;> simp
    rw [supported_monomial_degree_bound, matrix_invariant_one, Matrix.mul_one, ← RingHom.mapMatrix_apply, map_sum, polynomial_map_sum, Matrix.mul_sum]
    refine ((finProdFinEquiv.symm.sum_comp fun p => P * minpoly_eq_of_monic_irreducible F ((Int.castRingHom ℚ).mapMatrix
      (O (P₀ p.1 p.2) * ι * single p.1 p.2 (1 : ℤ)))).trans (Finset.sum_congr rfl fun p _ => e p)).trans ?_
    rw [← Matrix.mul_sum, Fintype.sum_prod_type]
    exact (congrArg _ (matrix_eq_sum_single _).symm).trans q.symm
  · rw [mulVec_mulVec, mulVec_mulVec]
    exact congrArg (· *ᵥ b) (sum_imaginary_smul_eq (by rw [local_number_field_estimate, local_number_field_estimate, valuation_bound_of_canonical_data]; exact chain_matrix_conditions_iff_descends.1 (h_loc_22719 _ _ (hO _)) _))
  · have := h.derivation_bound_of_galois l (Pi.single i 1) (Pi.single k 1)
    rw [substitution_single_one, substitution_single_one, ← vecMul_transpose P (Pi.single i 1), ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
      single_one_dotProduct, single_one_dotProduct, mulVec_single_one, mulVec_single_one] at this
    rw [← map_scaled_filtration (algebraMap ℚ ℂ), Matrix.sum_apply]
    exact ((congrArg (algebraMap ℚ ℂ) this).trans (trace_eq_sum_embeddings ℂ)).trans
      (Fintype.sum_equiv (RingHom.equivRatAlgHom F ℂ).symm _ _ fun _ => rfl)
  · obtain ⟨b, e⟩ := integral_finrank_mul_of_trace (t := (scaled_mul_mem_filtration D₀.L F *ᵥ P *ᵥ Top.U.exists_homogeneous_polynomial_over_algebra F (Pi.single k 1)) i) fun b => by
      obtain ⟨u, hu⟩ := h.exists_theta_mem_mul_with_smul_identity (Pi.single i b)
      rw [show extend_integer_vector F ∘ Pi.single i b = Pi.single i (b : F) from funext fun a => by
        by_cases q : a = i <;> simp [Pi.single_apply, q]] at hu
      exact ⟨u ⬝ᵥ (scaled_mul_mem_filtration L' ℤ).col k, by rw [← h.exists_dual_coordinate_expansion l hu, mulVec_single_one]; simp [dotProduct, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, scaled_mul_mem_filtration]⟩
    rw [substitution_single_one, mulVec_mulVec, mulVec_single_one] at e
    exact (show _ = (b : F) from e) ▸ b.isIntegral_coe

theorem number_field_condition_of_height_bound (hA : SiegelGeometry.F.zilber_pink_height_bound_13) : scaled_presentation_condition := field_bound_of_height_and_matrix hA bilinear_zero_and_self
end finite_scale_index.finitary_prime_condition.Adj_101
