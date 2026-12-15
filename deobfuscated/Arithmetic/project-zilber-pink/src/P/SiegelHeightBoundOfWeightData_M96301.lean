import P.EigenvalueValuationEqOfIntegralLeftMul_M05726

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.weight_submonoid.ValuationIntegrality_5
open Matrix Complex Polynomial finite_scale_index.L finite_scale_index.H finite_scale_index.H.AlgebraicFunctions
open finite_scale_index.N.IntermediateFieldIntegrality_2 (HeightGrowthBounds is_integral_nat_cast_complex_1)
open PolynomialMethods (A ContainsSpecialLinear_1)
open PolynomialMethods.NumberFieldPolynomials_5 (up exi_138 algebraic_relation_of_cofinite_specializations level_bound_mono)
variable {D : IsHypersurfacePresentation} {y : complex_coordinate_condition D.n ℝ}

set_option maxHeartbeats 800000 in
theorem siegel_height_bound_of_weight_data (weighted_projectors_mul_inverse : SiegelGeometry.F.zilber_pink_height_bound_13) (kf : PolynomialMethods.weight_submonoid.cyclotomic_lifting_and_integral_generator) (linear_dependence_of_minpoly_degree_bound : PolynomialMethods.weight_submonoid.valuation_extension_condition_17) {R N₀ : ℕ} (sd : PolynomialMethods.HeightGrowthBounds D R) (exists_residue_unit_generator : PolynomialMethods.AdjointGeneratingTriple.FilteredCoefficientConditions D R y) (is_compatible_lie_extension : 0 < N₀)
    (h_loc_457 : N₀ ≤ R) {K : Equ_100} [FiniteDimensional ℚ K] [IsGalois ℚ K] (rk : Module.finrank ℚ K ≤ A 9 R) (gram_pairing_constraint : I ∈ K)
    (dot_product_ad_eq : ∀ i, block_mem_lie_algebra_iff y i ∈ K) (θ : K) (t0 : PolynomialMethods.is_dependent_over_set (A 1 R) θ) (t1 : IsIntegral ℤ θ)
    (t2 : Function.Injective fun τ : K ≃ₐ[ℚ] K => (τ θ : ℂ)) : ∃ c ≤ A 60 R, ∀ Z N : ℕ, 2 ≤ Z →
    0 < N → N ≤ 2 ^ Z → ∃ (l q : ℕ) (O : ValuationSubring ℂ), l.Prime ∧ Z < l ∧ ¬ l ∣ N ∧ l ∣ q ∧ 0 < q ∧ q ≤ Z ^ c ∧
      O.valuation (l : ℂ) < 1 ∧ O.valuation (N₀ : ℂ) = 1 ∧ ∀ σ : ℂ ≃+* ℂ, ∃ g, DomainScaleBound D q g ∧ aeval_preserves_congruence D g y = y ∧
        (∀ i j, HeightGrowthBounds K q (intermediate_field_of_polynomial_hypotheses g i j)) ∧ (∀ v, (∀ σ : ℂ ≃+* ℂ, matrix_index_condition D y (σ ∘ v)) → ∃ l, HeightGrowthBounds K q l ∧ intermediate_field_of_polynomial_hypotheses g *ᵥ v = l • v) ∧
        Commute (intermediate_field_of_polynomial_hypotheses g) (D.complex_structure_intertwine y) ∧
        Module.End.IsSemisimple (toLinAlgEquiv' (intermediate_field_of_polynomial_hypotheses g)) ∧ ∃ π, ∃ H ∈ exists_invertible_matrix_of_embeddings _ O.toSubring, ∃ H' ∈ exists_invertible_matrix_of_embeddings _ O.toSubring, π ≠ 0 ∧
          O.valuation (σ π) < 1 ∧ H * H' = 1 ∧ intermediate_field_of_polynomial_hypotheses g = H * (exists_bounded_conjugate_cocharacter D y π).map σ ∧ intermediate_field_of_polynomial_hypotheses g⁻¹ = (exists_bounded_conjugate_cocharacter D y π⁻¹).map σ * H' ∧
          (D.exi_101 y).map σ ∈ exists_invertible_matrix_of_embeddings _ O.toSubring ∧ (D.pm y).map σ ∈ exists_invertible_matrix_of_embeddings _ O.toSubring := by
  have c := exists_residue_unit_generator.1
  have definable_vector_combination := sd.1
  have nR : D.n ≤ R := sd.2.1.1
  obtain ⟨s, sl, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := exists_conjugates_length_le_finrank weighted_projectors_mul_inverse c K gram_pairing_constraint dot_product_ad_eq
  replace sl := sl.trans rk
  have derivation_residue_set := exists_galois_restriction K
  have minpoly_eq_of_monic_irreducible := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ t1
  have tendsto_inv_pow_at_top_zero : ∀ τ : K ≃ₐ[ℚ] K, IsIntegral ℤ (τ θ : ℂ) ∧ aeval (τ θ : ℂ) (minpoly ℤ θ) = 0 := fun τ =>
    ⟨t1.map ((K.val.comp (τ : K →ₐ[ℚ] K)).restrictScalars ℤ), (aeval_algHom_apply
      ((K.val.comp (τ : K →ₐ[ℚ] K)).restrictScalars ℤ) θ _).trans (by rw [minpoly.aeval, map_zero])⟩
  have r1 : ∀ (O : ValuationSubring ℂ) (a : ℤ), O.valuation ((minpoly ℤ θ).eval a : ℤ) < 1 →
      ∃ τ : K ≃ₐ[ℚ] K, O.valuation (a - τ θ) < 1 := fun O a h => by
    by_contra! k
    have e := congrArg (fun z : K => O.valuation z) ((Normal.splits inferInstance θ).eval_eq_prod_roots_of_monic
      ((minpoly.monic (t1.tower_top (A := ℚ))).map (algebraMap ℚ K)) a)
    refine h.not_ge (le_of_le_of_eq ?_ (e.symm.trans (congrArg O.valuation ?_)))
    · refine Multiset.prod_induction (fun z : K => 1 ≤ O.valuation z) _ (fun a b p q => (one_le_mul p q).trans_eq
        (map_mul _ _ _).symm) (map_one _).ge (Multiset.forall_mem_map_iff.2 fun r m => ?_)
      obtain ⟨τ, rfl⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic θ)
        ((eval_map_algebraMap _ r).symm.trans (isRoot_of_mem_roots m))
      exact k τ
    · rw [minpoly_eq_of_monic_irreducible, Polynomial.map_map, eval_intCast_map, eq_intCast]
      rfl
  obtain ⟨fd, bounded_relation_complexity_of_section_coordinate⟩ : (minpoly ℤ θ).natDegree ≤ A 1 R ∧ ∀ z : ℂ, aeval z (minpoly ℤ θ) = 0 → PolynomialMethods.is_dependent_over_set (A 1 R) z := by
    obtain ⟨P, P0, scaled_corrections_mem_valuation_subring, BinaryPolynomial_1, finite_place_chordal_distance_properties⟩ := t0
    have exists_monic_division_degree_bound := minpoly.isIntegrallyClosed_dvd t1 finite_place_chordal_distance_properties
    exact ⟨(natDegree_le_of_dvd exists_monic_division_degree_bound P0).trans scaled_corrections_mem_valuation_subring, fun z e => ⟨P, P0, scaled_corrections_mem_valuation_subring, BinaryPolynomial_1, aeval_eq_zero_of_dvd_aeval_eq_zero exists_monic_division_degree_bound e⟩⟩
  have local_congruence_of_intertwining := minpoly.monic t1
  have chart_linear_comp_eq_transition := minpoly.natDegree_pos t1
  clear minpoly_eq_of_monic_irreducible
  generalize minpoly ℤ θ = f at tendsto_inv_pow_at_top_zero r1 fd bounded_relation_complexity_of_section_coordinate local_congruence_of_intertwining chart_linear_comp_eq_transition
  obtain ⟨c₁, c1, h1⟩ := linear_dependence_of_minpoly_degree_bound (A 4 R) f (exi_138 definable_vector_combination) (up fd) (exists_map_of_cone_preserving definable_vector_combination local_congruence_of_intertwining fd bounded_relation_complexity_of_section_coordinate) local_congruence_of_intertwining chart_linear_comp_eq_transition
  replace c1 : c₁ ≤ A 34 R := c1.trans_eq PolynomialMethods.NumberFieldPolynomials_5.iterate_bound_add
  obtain ⟨T, multivariate_polynomial_condition_29, rational_box_approximation_of_coordinates, trace_mul_nilpotent_eq_zero, norm_leading_coeff_mul_le⟩ : ∃ T ≤ A 4 R, f.natDegree ≤ T ∧ (∀ i, |f.coeff i| ≤ T) ∧ ∀ z : ℂ, aeval z f = 0 → ‖z‖ + 1 ≤ T :=
    ⟨_, le_rfl, up fd, exists_map_of_cone_preserving definable_vector_combination local_congruence_of_intertwining fd bounded_relation_complexity_of_section_coordinate, fun z e => by
      have u := (PolynomialMethods.K.box_parametrization_principle.arithmetic_valuation_condition_holds _ z (bounded_relation_complexity_of_section_coordinate z e)).1
      have v : ((A 1 R + 2 : ℕ) : ℝ) ≤ A 4 R := Nat.cast_le.2 (up (PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination le_rfl (algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide))))
      push_cast at v
      linarith⟩
  obtain ⟨N₁, N2, exists_symplectic_action_with_shift, sk⟩ : ∃ N₁ ≤ A 4 R, 0 < N₁ ∧ ∀ z ∈ K, PolynomialMethods.is_dependent_over_set (A 2 R) z → HeightGrowthBounds K N₁ z :=
    ⟨_, PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination (PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination le_rfl (algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide))), Nat.factorial_pos (A 2 R + 1),
      fun z m h => ⟨m, ((kf _ (exi_138 definable_vector_combination)).2.2.1 z h).2⟩⟩
  have h2 := fun i j => And.intro (sk _ (shifted_commutator_sandwich_eq_zero i j).1 (PolynomialMethods.weight_submonoid.bounded_annihilator_and_dependence sd exists_residue_unit_generator.2 i j).1) (sk _ (shifted_commutator_sandwich_eq_zero i j).2 (PolynomialMethods.weight_submonoid.bounded_annihilator_and_dependence sd exists_residue_unit_generator.2 i j).2)
  have h3 := fun τ τ' : K ≃ₐ[ℚ] K => (sk _ (inv_mem (sub_mem (τ θ).2 (τ' θ).2))
    (PolynomialMethods.AckermannBounds_1.dependent_inv (PolynomialMethods.weight_submonoid.bounded_rational_sub definable_vector_combination (bounded_relation_complexity_of_section_coordinate _ (tendsto_inv_pow_at_top_zero τ).2) (bounded_relation_complexity_of_section_coordinate _ (tendsto_inv_pow_at_top_zero τ').2)))).2.1
  obtain ⟨e₀, inverse_matrix_relations, he₀⟩ : ∃ e ≤ A 35 R, (1 + N₀ * N₁ + 1) * c₁ = e := ⟨_, by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination, rfl⟩
  obtain ⟨e₂, E2, he₂⟩ : ∃ e ≤ A 40 R, e₀ + ((T + 1) * T + e₀ * T + (T + e₀ + 1)) + 1 = e := ⟨_, by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination, rfl⟩
  refine ⟨((T + 1) * T + e₂ * T + (2 + e₂) + 2 + N₁ + 2 + 2 + (D.n + 1)) * s.length, by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination, fun Z N z n0 n1 => ?_⟩
  have evr_100 : N₀ * N₁ < 2 ^ (N₀ * N₁) := Nat.lt_two_pow_self
  obtain ⟨l, a₀, l1, exists_square_decomposition_of_quartic, exi_119, a1, a2, a3⟩ := h1 (Z + N₀ * N₁) (N * (N₀ * N₁) : ℕ) (by omega) (by positivity) (by
    rw [Nat.abs_cast, pow_add]; exact_mod_cast Nat.mul_le_mul n1 evr_100.le)
  rw [Int.natCast_dvd_natCast] at exi_119
  obtain ⟨a, image_mem_target, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := exists_bounded_eval_multiple rational_box_approximation_of_coordinates trace_mul_nilpotent_eq_zero z (e := e₀) (x := a₀) (by
    rw [← Int.natCast_natAbs] at a1
    rw [← he₀, pow_mul]
    exact le_trans (by exact_mod_cast a1) (Nat.pow_le_pow_left (theta_polynomial_criterion z (pow_one Z).ge (exists_integral_regular_representation z (N₀ * N₁))) c₁)) a2
  rw [he₂] at le_one_sub_inv_mul
  replace a3 := a3.trans iterate_two_pow_le_ack
  have hs : ∀ w : ℂ, aeval w f = 0 → 1 ≤ ‖a - w‖ ∧ ‖a - w‖ ≤ (2 * a.natAbs : ℕ) := fun w e => by
    have u := norm_leading_coeff_mul_le w e
    have v : (T : ℝ) ≤ a.natAbs := Nat.cast_le.2 image_mem_target
    have x : ‖(a : ℂ)‖ = a.natAbs := by rw [Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs]
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact ⟨by linarith [norm_sub_norm_le (a : ℂ) w], by linarith [norm_sub_le (a : ℂ) w]⟩
  replace a2 : f.eval a ≠ 0 := fun e => by
    have := (hs a ((aeval_algebraMap_apply_eq_algebraMap_eval a f).trans (by rw [e, map_zero]))).1
    rw [sub_self, norm_zero] at this
    exact this.not_gt one_pos
  clear a1 iterate_two_pow_le_ack
  obtain ⟨m₀, hm⟩ : ∃ m₀, (f.eval a).natAbs * (2 * a.natAbs) = m₀ := ⟨_, rfl⟩
  have m0 : 0 < m₀ := hm ▸ mul_pos (Int.natAbs_pos.2 a2) (by omega)
  obtain ⟨O, def_101, ist_100, matrix_criterion_of_valuation_reduction⟩ := height_data_reindex l1
  have v1 := ist_100 N₁ fun d => exi_119 ((d.mul_left _).mul_left _)
  have io : ∀ (σ : ℂ ≃+* ℂ) (x : ℂ), IsIntegral ℤ (N₁ * x) → σ x ∈ O := fun σ x h => (O.valuation_le_one_iff _).1 (by
    simpa [v1] using (O.valuation_le_one_iff _).2 (matrix_criterion_of_valuation_reduction _ (h.map σ.toRingHom.toIntAlgHom)))
  have zero_free_polydisc_iff_ring_bifiltration : ∀ σ : ℂ ≃+* ℂ, D.exi_101 y ∈ exists_invertible_matrix_of_embeddings _ (O.toSubring.comap σ.toRingHom) ∧ D.pm y ∈ exists_invertible_matrix_of_embeddings _ (O.toSubring.comap σ.toRingHom) :=
    fun σ => ⟨mem_matrix_subring_iff.2 fun i j => io σ _ (h2 i j).1.2.1, mem_matrix_subring_iff.2 fun i j => io σ _ (h2 i j).2.2.1⟩
  obtain ⟨τ₀, h0⟩ := r1 O a (by
    obtain ⟨b, e⟩ := a3
    rw [e, Int.cast_mul, map_mul]
    exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (intCast_mem _ b))).trans_lt def_101)
  have q0 : 0 < m₀ * 2 * N₁ * 2 * 2 * (D.n + 1) := by positivity
  have mollify_support_and_fderiv : m₀ ∣ m₀ * 2 * N₁ * 2 * 2 * (D.n + 1) := ⟨2 * N₁ * 2 * 2 * (D.n + 1), by ring⟩
  refine ⟨l, (m₀ * 2 * N₁ * 2 * 2 * (D.n + 1)) ^ s.length, O, l1, by have := mul_pos is_compatible_lie_extension exists_symplectic_action_with_shift; omega, fun d => exi_119 (d.mul_right _),
    dvd_pow ((hm ▸ (Int.natCast_dvd.1 a3).mul_right _ : l ∣ m₀).trans mollify_support_and_fderiv) (mul_106 1).exists.choose.pos.ne', pow_pos q0 _,
    (Nat.pow_le_pow_left (det_rename_update_eq_update_row (det_rename_update_eq_update_row (det_rename_update_eq_update_row (det_rename_update_eq_update_row (det_rename_update_eq_update_row (hm.ge.trans (det_rename_update_eq_update_row (nat_abs_eval_le_1 rational_box_approximation_of_coordinates trace_mul_nilpotent_eq_zero z le_one_sub_inv_mul) (det_rename_update_eq_update_row (exists_integral_regular_representation z 2) le_one_sub_inv_mul))) (exists_integral_regular_representation z 2)) (exists_integral_regular_representation z _)) (exists_integral_regular_representation z 2))
      (exists_integral_regular_representation z 2)) (exists_integral_regular_representation z _)) _).trans_eq (pow_mul ..).symm, def_101,
    ist_100 _ fun d => exi_119 ((d.mul_right _).mul_left _), fun σ => ?_⟩
  obtain ⟨τ, hτ⟩ := derivation_residue_set σ
  obtain ⟨i₀, ist_101, ite_101⟩ := mul_106 τ
  obtain ⟨π, hπ⟩ : ∃ π : ℂ, π = a - (τ⁻¹ * τ₀) θ := ⟨_, rfl⟩
  have p1 : π ∈ K := hπ ▸ sub_mem (intCast_mem _ a) (SetLike.coe_mem _)
  have p2 : IsIntegral ℤ π := hπ ▸ (isIntegral_intCast a).sub (tendsto_inv_pow_at_top_zero _).1
  obtain ⟨ρ, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ : ∃ ρ : ℂ, IsIntegral ℤ ρ ∧ ((f.eval a).natAbs : ℂ) = π * ρ := by
    obtain ⟨ρ, e⟩ := sub_dvd_eval_sub (a : integralClosure ℤ ℂ) ⟨_, (tendsto_inv_pow_at_top_zero (τ⁻¹ * τ₀)).1⟩ (f.map (Int.castRingHom _))
    obtain ⟨u, hu⟩ := Int.dvd_natAbs.2 (dvd_refl (f.eval a))
    have z : eval (⟨_, (tendsto_inv_pow_at_top_zero (τ⁻¹ * τ₀)).1⟩ : integralClosure ℤ ℂ) (f.map (Int.castRingHom _)) = 0 :=
      (eval_map_algebraMap f _).trans (Subtype.ext ((aeval_algHom_apply (integralClosure ℤ ℂ).val _ f).symm.trans (tendsto_inv_pow_at_top_zero _).2))
    rw [eval_intCast_map, z, sub_zero] at e
    exact ⟨ρ * u, ρ.2.mul (isIntegral_intCast u), by
      rw [← Int.cast_natCast, hu, Int.cast_mul, ← mul_assoc, hπ]; exact congrArg (· * _) (congrArg Subtype.val e)⟩
  have h_loc_21154 : π ≠ 0 := left_ne_zero_of_mul (transpose_mul_form_eq_form_mul ▸ Nat.cast_ne_zero.2 (Int.natAbs_ne_zero.2 a2))
  have exists_alg_equiv_of_fixed_values : ∀ (σ' : ℂ ≃+* ℂ) (τ' : K ≃ₐ[ℚ] K), (∀ a : K, σ' a = τ' a) → σ' π = a - (τ' * (τ⁻¹ * τ₀)) θ := fun σ' τ' h => by
    rw [hπ, map_sub, map_intCast, h]; rfl
  have h_loc_15131 : HeightGrowthBounds K m₀ π ∧ HeightGrowthBounds K m₀ π⁻¹ := by
    have hh : ∀ σ' : ℂ ≃+* ℂ, 1 ≤ ‖σ' π‖ ∧ ‖σ' π‖ ≤ (2 * a.natAbs : ℕ) := fun σ' => (derivation_residue_set σ').elim fun τ' h => by
      rw [exists_alg_equiv_of_fixed_values σ' τ' h]
      exact hs _ (tendsto_inv_pow_at_top_zero _).2
    refine ⟨HeightGrowthBounds.up ⟨p1, (is_integral_nat_cast_complex_1 _).mul p2, fun σ' => (hh σ').2⟩ (hm ▸ dvd_mul_left _ _) m0,
      HeightGrowthBounds.up (D := (f.eval a).natAbs) ⟨inv_mem p1, by rwa [transpose_mul_form_eq_form_mul, mul_right_comm, mul_inv_cancel₀ h_loc_21154, one_mul], fun σ' => ?_⟩
        (hm ▸ dvd_mul_right _ _) m0⟩
    rw [map_inv₀, norm_inv]
    exact (inv_le_one_of_one_le₀ (hh σ').1).trans (Nat.one_le_cast.2 (Int.natAbs_pos.2 a2))
  have cc' : ∀ a b (σ σ' : ℂ ≃+* ℂ), Commute ((exists_bounded_conjugate_cocharacter D y a).map σ) ((exists_bounded_conjugate_cocharacter D y b).map σ') := fun a b σ σ' =>
    (congrArg (Commute · _) (Matrix.ext fun i j => σ'.apply_symm_apply _)).mp
      ((commute_cocharacter_of_commute b (ad_mul_vec_eq_zero_1 c (σ.trans σ'.symm) a)).map σ'.mapMatrix)
  have exists_uniform_adjoint_residual_bound := smooth_exterior_expression (cc' π π⁻¹) fun σ => (map_mul σ.mapMatrix _ _).symm.trans (by rw [(cocharacter_mul_inv c.1 h_loc_21154).2, map_one])
  have eventually_residue_span_bound : ∀ b, b = π ∨ b = π⁻¹ → ∃ g, (BoundedPolynomialData D ((m₀ * 2 * N₁ * 2 * 2 * (D.n + 1)) ^ s.length) g ∧
      ∀ i j, HeightGrowthBounds K ((m₀ * 2 * N₁ * 2 * 2 * (D.n + 1)) ^ s.length) (intermediate_field_of_polynomial_hypotheses g i j)) ∧ aeval_preserves_congruence D g y = y ∧
      intermediate_field_of_polynomial_hypotheses g = (s.map fun σ : ℂ ≃+* ℂ => (exists_bounded_conjugate_cocharacter D y b).map σ).prod ∧ ∀ H, H = ((s.eraseIdx i₀).map fun σ : ℂ ≃+* ℂ =>
        (exists_bounded_conjugate_cocharacter D y b).map σ).prod → H ∈ exists_invertible_matrix_of_embeddings _ O.toSubring ∧ intermediate_field_of_polynomial_hypotheses g = (exists_bounded_conjugate_cocharacter D y b).map σ * H := fun b hb => by
    have auxiliary_polynomial_substitution_1 : ∀ P : ℂ → Prop, P π → P π⁻¹ → P b ∧ P b⁻¹ := fun P p q => by
      obtain rfl | rfl := hb
      exacts [⟨p, q⟩, ⟨q, (inv_inv π).symm ▸ p⟩]
    have augmented_witt_coordinate := auxiliary_polynomial_substitution_1 (· ∈ K) p1 (inv_mem p1)
    obtain ⟨g, g1, g2, lift_compatibility_of_intertwining⟩ := ad_mul_vec_eq_inclusion_mul_ad_mul_projection b augmented_witt_coordinate.1 (auxiliary_polynomial_substitution_1 (· ≠ 0) h_loc_21154 (inv_ne_zero h_loc_21154)).1
    have coordinate_weight_family := auxiliary_polynomial_substitution_1 (HeightGrowthBounds K m₀) h_loc_15131.1 h_loc_15131.2
    have m1 := height_growth_list_prod_entry (s.map fun σ : ℂ ≃+* ℂ => (exists_bounded_conjugate_cocharacter D y b).map σ)
      (List.forall_mem_map.2 fun σ' _ i j => height_growth_bounds_map σ' (height_growth_conjugate_cocharacter coordinate_weight_family.1 coordinate_weight_family.2 h2 m0 exists_symplectic_action_with_shift i j))
    rw [List.length_map, ← lift_compatibility_of_intertwining] at m1
    refine ⟨g, ⟨⟨g1, fun i j => (dependent_of_growth_bound (pow_pos q0 _) (m1 i j)).1⟩, m1⟩, g2, lift_compatibility_of_intertwining,
      fun H e => ⟨e ▸ list_prod_mem (List.forall_mem_map.2 fun σ' m => ?_), ?_⟩⟩
    · obtain ⟨i, p, ne, rfl⟩ := List.mem_eraseIdx_iff_getElem.1 m
      obtain ⟨τ', h'⟩ := derivation_residue_set s[i]
      have d : (τ₀ θ : ℂ) - (τ' * (τ⁻¹ * τ₀)) θ ≠ 0 := fun e => ne (congrArg Fin.val (ite_101 ⟨i, p⟩ (by
        rwa [show τ = τ' from mul_right_cancel ((mul_inv_cancel_left τ τ₀).trans (t2 (sub_eq_zero.1 e)))])))
      have u : O.valuation (s[i] π) = 1 := by
        have u1 := (O.valuation_le_one_iff _).2 (io (.refl ℂ) _ (h3 τ₀ (τ' * (τ⁻¹ * τ₀))))
        have mem_subfield_of_algebraic_sequence := ((O.valuation_le_one_iff _).2 (matrix_criterion_of_valuation_reduction _ ((tendsto_inv_pow_at_top_zero τ₀).1.sub (tendsto_inv_pow_at_top_zero (τ' * (τ⁻¹ * τ₀))).1))).antisymm
          ((inv_le_one₀ (O.valuation.pos_iff.2 d)).1 ((map_inv₀ _ _).symm.trans_le u1))
        rw [exists_alg_equiv_of_fixed_values _ _ h', ← sub_add_sub_cancel _ (τ₀ θ : ℂ), O.valuation.map_add_eq_of_lt_right (h0.trans_eq mem_subfield_of_algebraic_sequence.symm), mem_subfield_of_algebraic_sequence]
      have w := auxiliary_polynomial_substitution_1 (· ∈ O.toSubring.comap s[i].toRingHom) ((O.valuation_le_one_iff _).1 u.le)
        ((O.valuation_le_one_iff _).1 ((congrArg _ (map_inv₀ s[i] π)).trans_le (by rw [map_inv₀, u, inv_one])))
      exact mem_matrix_subring_iff.2 fun i j => (mem_matrix_subring_iff.1 (cocharacter_mem_embedding_set w.1 w.2 (zero_free_polydisc_iff_ring_bifiltration _).1 (zero_free_polydisc_iff_ring_bifiltration _).2) i j :)
    · rw [intermediate_field_of_polynomial_hypotheses, lift_compatibility_of_intertwining, e, ← (((List.getElem_cons_eraseIdx_perm i₀.2).map _).prod_eq' (List.pairwise_map.2
        (List.pairwise_of_forall (cc' b b)))), List.map_cons, List.prod_cons]
      exact congrArg (· * _) (Matrix.ext fun i j => (ist_101 ⟨_, mem_matrix_subring_iff.1 (cocharacter_mem_embedding_set (S := K.toSubring) augmented_witt_coordinate.1 augmented_witt_coordinate.2
        (mem_matrix_subring_iff.2 fun i j => (shifted_commutator_sandwich_eq_zero i j).1) (mem_matrix_subring_iff.2 fun i j => (shifted_commutator_sandwich_eq_zero i j).2)) i j⟩).trans (hτ _).symm)
  obtain ⟨g, g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩ := eventually_residue_span_bound π (.inl rfl)
  obtain ⟨g', f1, -, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine⟩ := eventually_residue_span_bound π⁻¹ (.inr rfl)
  obtain rfl : g⁻¹ = g' := inv_eq_right_inv (map_injective (Rat.cast_injective (α := ℂ)) (((map_mul
    (Rat.castHom ℂ).mapMatrix g g').trans ((congrArg₂ _ lift_compatibility_of_intertwining map_ring_bifiltration_exp_mul_exp).trans (exists_uniform_adjoint_residual_bound s))).trans (map_one (Rat.castHom ℂ).mapMatrix).symm))
  refine ⟨g, ⟨g1.1, f1.1, fun t h => funext fun i => Rat.cast_injective (α := ℂ) (((Rat.castHom ℂ).map_mulVec g t i).trans
    (congrFun (?_ : intermediate_field_of_polynomial_hypotheses g *ᵥ _ = Rat.castHom ℂ ∘ t) i))⟩, g2, g1.2, fun v u => lift_compatibility_of_intertwining ▸ exists_bounded_conjugate_product q0 (h_loc_15131.1.up mollify_support_and_fderiv q0) (h_loc_15131.2.up mollify_support_and_fderiv q0) u s,
      lift_compatibility_of_intertwining ▸ Commute.list_prod_left _ _ (List.forall_mem_map.2 fun σ' _ => ad_mul_vec_eq_zero_1 c σ' π), ?_, π, _, (level_subgroup_of_matrix_and_polynomial _ rfl).1, _, (lie_bracket_matrix_intertwine _ rfl).1, h_loc_21154, by
      rwa [exists_alg_equiv_of_fixed_values σ τ hτ, mul_inv_cancel_left], exists_uniform_adjoint_residual_bound _, (level_subgroup_of_matrix_and_polynomial _ rfl).2.trans (Commute.list_prod_right _ _
        (List.forall_mem_map.2 fun σ' _ => cc' π π σ σ')).eq, (lie_bracket_matrix_intertwine _ rfl).2, mem_matrix_subring_iff.2 fun i j => (mem_matrix_subring_iff.1 (zero_free_polydisc_iff_ring_bifiltration σ).1 i j :),
          mem_matrix_subring_iff.2 fun i j => (mem_matrix_subring_iff.1 (zero_free_polydisc_iff_ring_bifiltration σ).2 i j :)⟩
  · have z : exists_bounded_conjugate_cocharacter D y π *ᵥ (Rat.castHom ℂ ∘ t) = Rat.castHom ℂ ∘ t := by
      rw [conjugate_cocharacter_mul_vec π (s := 0) (by
        rw [corrected_block_apply, smul_mulVec, show Rat.castHom ℂ ∘ t = block_mem_lie_algebra_iff (cartier_operator_of_perfect_field t) from funext fun i => (ofReal_ratCast _).symm, ad_complexification,
          ← complexify_mul_vec_1, h y c.1, zero_smul]
        exact funext fun _ => mul_zero _)]
      simp [exi_103]
    rw [lift_compatibility_of_intertwining]
    refine List.prod_induction (fun M => M *ᵥ _ = Rat.castHom ℂ ∘ t) (fun M M' p q => by rw [← mulVec_mulVec, q, p])
      (one_mulVec _) (List.forall_mem_map.2 fun σ _ => funext fun i => ?_)
    have := σ.toRingHom.map_mulVec (exists_bounded_conjugate_cocharacter D y π) (Rat.castHom ℂ ∘ t) i
    rw [z, show σ.toRingHom ∘ Rat.castHom ℂ ∘ t = Rat.castHom ℂ ∘ t from funext fun j => map_ratCast σ _] at this
    exact this.symm.trans (map_ratCast σ _)
  · rw [lift_compatibility_of_intertwining]
    generalize s = s'
    induction s' with
    | nil => exact (congrArg _ (map_one _)).mpr Module.End.isSemisimple_id
    | cons σ s' ih =>
      rw [List.map_cons, List.prod_cons, map_mul]
      exact .mul_of_commute ((Commute.list_prod_right _ _ (List.forall_mem_map.2 fun σ' _ => cc' π π σ σ')).map _)
        (semisimple_map_cocharacter c.1 π σ) ih

theorem weight_submonoid_derivative (weighted_projectors_mul_inverse : SiegelGeometry.F.zilber_pink_height_bound_13) (kf : PolynomialMethods.weight_submonoid.cyclotomic_lifting_and_integral_generator) (linear_dependence_of_minpoly_degree_bound : PolynomialMethods.weight_submonoid.valuation_extension_condition_17) : PolynomialMethods.weight_submonoid.complexity_derivative_condition := fun D R y N₀ sd exists_residue_unit_generator is_compatible_lie_extension h_loc_457 => by
  have definable_vector_combination := sd.1
  have c := exists_residue_unit_generator.1
  obtain ⟨⟨_, rk, -⟩, _, -, θ, t0, t1, t2⟩ := kf R definable_vector_combination
  have conjugate_field_at : θ ∈ PolynomialMethods.weight_submonoid.CyclotomicBaseField R := t2 ▸ IntermediateField.mem_adjoin_simple_self ℚ θ
  obtain ⟨c₀, c0, h⟩ := siegel_height_bound_of_weight_data weighted_projectors_mul_inverse kf linear_dependence_of_minpoly_degree_bound sd exists_residue_unit_generator is_compatible_lie_extension h_loc_457 rk (IntermediateField.subset_adjoin _ _ (dependent_of_special_linear definable_vector_combination))
    (fun i => IntermediateField.subset_adjoin _ _ (PolynomialMethods.K.P.dependent_map ofRealHom (exists_residue_unit_generator.2 (i, ())))) ⟨θ, conjugate_field_at⟩
    (PolynomialMethods.K.P.dependent_of_injective_map (algebraMap _ ℂ) t0) ((isIntegral_algebraMap_iff (B := ℂ)).1 t1) fun τ τ' e => AlgEquiv.coe_algHom_injective
      (IntermediateField.algHom_ext_of_eq_adjoin ℚ t2.symm fun x m => by obtain rfl := m; exact Subtype.ext e)
  obtain ⟨-, q, O, -, -, -, -, q0, bracket_quadratic_form_le, -, -, h'⟩ := h 2 1 le_rfl one_pos (by norm_num)
  obtain ⟨α, g1, g2, lift_compatibility_of_intertwining, -, polynomial_bound_of_joint_filtration, s, π, H, h1, H', h2, h_loc_21154, p1 : O.valuation π < 1, i, e : _ = H * exists_bounded_conjugate_cocharacter D y π, -⟩ := h' (.refl ℂ)
  have definable_formula_exists_arrays : q ≤ A 61 R := bracket_quadratic_form_le.trans (PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination (algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide)) c0)
  have dg : ∀ v (μ : ℂ), intermediate_field_of_polynomial_hypotheses α *ᵥ v = μ • v → ∀ σ : ℂ ≃+* ℂ, matrix_index_condition D y (σ ∘ v) := fun v μ b σ =>
    integral_factor_of_commuting_transform c.1 h1 h2 i e polynomial_bound_of_joint_filtration h_loc_21154 p1 (μ := σ μ) (funext fun j => by
      have := σ.toRingHom.map_mulVec (intermediate_field_of_polynomial_hypotheses α) v j
      rw [b, show (intermediate_field_of_polynomial_hypotheses α).map σ.toRingHom = intermediate_field_of_polynomial_hypotheses α from Matrix.ext fun i j => map_ratCast σ _] at this
      exact this.symm.trans (map_mul σ _ _))
  refine ⟨α, ⟨q, up definable_formula_exists_arrays, q0, g1⟩, fun i j => PolynomialMethods.AckermannBounds_1.is_dependent_over_set_mono_1 ((dependent_of_growth_bound q0 (lift_compatibility_of_intertwining i j)).2 definable_vector_combination definable_formula_exists_arrays) (level_bound_mono (by decide)),
    ⟨g1.1.1, g2, s.iSup_eigenspace_eq_top, O, _, (one_lt_inv₀ (O.valuation.pos_iff.2 h_loc_21154)).2 p1, fun v μ v0 a b =>
      (eigenvalue_valuation_eq_of_integral_left_mul h1 h2 i v0 (inv_ne_zero h_loc_21154) (by rw [← congrArg (exists_bounded_conjugate_cocharacter D y π *ᵥ ·) a, mulVec_mulVec, (cocharacter_projection_product c.1 π).2.1, smul_mulVec, a])
        (e ▸ b)).trans (map_inv₀ _ _)⟩, c₀, up c0, fun Z N z n0 n1 => ?_⟩
  obtain ⟨l, q, O, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack, a7, iterate_ack_six_le_ack_eight, h⟩ := h Z N z n0 n1
  refine ⟨l, q, O, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack, a7, iterate_ack_six_le_ack_eight, fun σ => ?_⟩
  obtain ⟨g, g1, g2, -, level_subgroup_of_matrix_and_polynomial, -, -, π, H, h1, H', h2, -, p1, -, e1, e2, p, q⟩ := h σ
  have cont_diff_at_smul_fderiv_apply : ∀ (b : ℂ) (M : transform_compatible D.n ℂ), σ.mapMatrix (b • M) = σ b • σ.mapMatrix M := fun b M =>
    Matrix.ext fun i j => map_mul σ _ _
  have shifted_commutator_sandwich_eq_zero := congrArg σ.mapMatrix (cocharacter_projection_product c.1 π).1
  have mul_106 := congrArg σ.mapMatrix (cocharacter_projection_product c.1 π⁻¹).2.2
  simp only [map_mul, map_add, map_sub, map_one, cont_diff_at_smul_fderiv_apply, inv_inv] at shifted_commutator_sandwich_eq_zero mul_106
  simp only [RingEquiv.mapMatrix_apply] at shifted_commutator_sandwich_eq_zero mul_106
  refine ⟨g, g1, ⟨g2, fun v μ b => level_subgroup_of_matrix_and_polynomial v (dg v μ b)⟩, fun i j => ⟨?_, ?_⟩⟩
  · rw [e1, mul_assoc, shifted_commutator_sandwich_eq_zero, mul_smul_comm, Matrix.smul_apply, smul_eq_mul, map_mul]
    exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (mem_matrix_subring_iff.1 (mul_mem h1 p) i j))).trans_lt p1
  · rw [e2, ← mul_assoc, mul_106]
    exact mem_matrix_subring_iff.1 (mul_mem (add_mem (subring_matrix_smul_mem ((O.valuation_le_one_iff _).1 p1.le) q)
      (sub_mem (sub_mem (one_mem _) p) q)) h2) i j

end finite_scale_index.weight_submonoid.ValuationIntegrality_5
