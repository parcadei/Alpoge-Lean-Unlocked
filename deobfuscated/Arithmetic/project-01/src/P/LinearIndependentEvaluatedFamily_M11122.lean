import P.HomogeneousSumEqModIffAevalEq_M50566
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace AlgebraicCoordinates_1.admissible_local_sections.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open E291425 (base_field GeneratedDegreeBound CommonFormallyEtaleHypersurfaceChart)
open AlgebraicCoordinates_1.MarkedFrame (GeneratedFunctionAlgebra filtered_span_condition TorusCoordinateRealization)
open scoped Classical
open E291425 (finrank_adjoin_le_card_of_galois_labels Place_1)
theorem star {e : ℕ} (ψ : AlgebraicCoordinates_1.DifferentialLieComparison base_field 1 e) (e0 : 0 < e) : ∃ φ : Φ →ₐ[base_field] Φ, (∀ u, finrank_adjoin_le_card_of_galois_labels base_field (φ u) = e * finrank_adjoin_le_card_of_galois_labels base_field u) ∧
    ∃ c ≠ 0, ∀ (G : GeneratedDegreeBound base_field 1) d, G.IsHomogeneous d → φ (aeval hom_200 G) = c ^ d * aeval hom_200 (bind₁ ψ.F G) := by
  have h := height_homogeneous_scaling ψ.hom (toD ψ e0).common_zero_eq_zero
  have n : aeval hom_200 (ψ.F 1) ≠ 0 := fun z => ψ.bind_ne_zero_of_ne_zero e0 (X_ne_zero 1) ((bind₁_X_right _ _).trans (homogeneous_eq_zero_of_aeval_eq_zero (ψ.hom 1) z))
  obtain ⟨s, hs⟩ : ∃ s, ((aeval hom_200 (ψ.F 1))⁻¹ • fun i => aeval hom_200 (ψ.F i)) = ![s, 1] :=
    ⟨_, funext fun i => by fin_cases i; exacts [rfl, inv_mul_cancel₀ n]⟩
  rw [← E291425.height_smul_of_ne_zero _ (inv_ne_zero n), hs] at h
  have t : Transcendental base_field s := E291425.transcendental_alg_equiv_iff.2 fun c z => by
    rw [z, height_pair_one, base_scalar_height_eq_zero] at h
    exact (mul_pos (Nat.cast_pos.2 e0) homogeneous_height_pos).ne h
  obtain ⟨φ, hφ⟩ : ∃ φ : Φ →ₐ[base_field] Φ, φ RatFunc.X = s := ⟨IsFractionRing.liftAlgHom (g := Polynomial.aeval s)
    (transcendental_iff_injective.1 t), by rw [← RatFunc.algebraMap_X]; simp [-RatFunc.algebraMap_X]⟩
  have k : ∀ u, (fun i => φ (![u, 1] i)) = ![φ u, 1] := fun u => funext fun i => by fin_cases i <;> simp
  have com_109 : (fun i => φ (hom_200 i)) = ![s, 1] := hφ ▸ k _
  have r := mul_right_cancel₀ homogeneous_height_pos.ne' ((E291425.height_map_2 φ hom_200).symm.trans (com_109 ▸ h))
  refine ⟨φ, fun u => ?_, _, inv_ne_zero n, fun G d g => ?_⟩
  · have := E291425.height_map_2 φ ![u, 1]
    rw [k, height_pair_one, height_pair_one, r] at this
    exact_mod_cast this
  · rw [E291425.alg_hom_aeval, com_109, ← hs, E291425.aeval_smul_of_homogeneous_3 g, aeval_bind₁]
theorem linear_independent_evaluated_family (r : ℕ) (hr : 0 < r) : ∃ K : ℕ, ∀ (G : Fin (r + 1) → GeneratedDegreeBound base_field 1) (D : ℕ) (T : Finset scaled_corrections_mem_valuation_subring),
    (∀ i, (G i).IsHomogeneous D) → ∑ i, aeval hom_200 (G i) = 0 → LinearIndependent base_field (fun i : Fin r => aeval hom_200 (G i.succ)) →
    (∀ i (a : scaled_corrections_mem_valuation_subring), eval a.rep (G i) = 0 → a ∈ T) → ∀ i, finrank_adjoin_le_card_of_galois_labels base_field (aeval hom_200 (G i) / aeval hom_200 (G 0)) ≤ K * (T.card + 1) := by
  refine ⟨r.choose 2 * ((E291425.ht base_field hom_200).natAbs + (E291425.exists_bounded_eliminant_of_invariant_family base_field Φ).natAbs), fun G D T h s l z i => ?_⟩
  have hL := IsHomogeneous.prod T (fun a => polynomial_expression_bound_map_of_monomials a.rep) (fun _ => 1) fun a _ => linear_generator_homogeneous _
  rw [← Finset.card_eq_sum_ones] at hL
  have h_loc_19327 := mt (homogeneous_eq_zero_of_aeval_eq_zero hL) (Finset.prod_ne_zero_iff.2 fun a _ z => not_parameter_pair_of_ne_zero (u := 0) a.rep_nonzero (by simp [z, parameter_pair_condition]))
  have c := E291425.card_places_le_degree_mul_height hL h_loc_19327 (E291425.finite_places_of_nonzero_eval_1 hL h_loc_19327).toFinset fun v wed_100 => (E291425.finite_places_of_nonzero_eval_1 hL h_loc_19327).mem_toFinset.1 wed_100
  have := (E291425.coordinate_ratio_le_height (k := base_field) _ i 0).trans (E291425.place_bound_of_minimal_relation (fun i => aeval hom_200 (G i)) 1 hr
    (fun _ => one_ne_zero) (by simpa using s) l (E291425.finite_places_of_nonzero_eval_1 hL h_loc_19327).toFinset fun v wed_100 => by
      obtain ⟨x, hx⟩ := v.exists_center_of_proper_1 homogeneous_sum_ne_zero
      obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep base_field x hx.1
      have k : ∀ i, v.valuation_pow_degree_le_of_total_degree_le (aeval hom_200 (G i)) = D * v.valuation_pair_one_supported hom_200 := fun i => by
        have a : ¬ v.domain_vector_condition (aeval hom_200 (G i)) (D * v.valuation_pair_one_supported hom_200 + 1) := fun a => wed_100 ((E291425.finite_places_of_nonzero_eval_1 hL h_loc_19327).mem_toFinset.2
          ((hx.pullback_place_iff hL).2 ((map_prod _ _ _).trans (Finset.prod_eq_zero (z i (.mk base_field x hx.1) (by
            rw [← hu, Units.smul_def, eval_smul_of_homogeneous (h i), (hx.pullback_place_iff (h i)).1 ((Place_1.pullback_place_iff (h i)).2 a), mul_zero]))
            ((graded_frame_matrix_comparison (Projectivization.rep_nonzero _) hx.1).2 (Projectivization.mk_rep _).symm)))))
        have b := (Place_1.pullback_place_iff (h i)).1 (v.eq_zero_of_valuation_independence hom_200 _)
        rw [Place_1.order_condition_iff_div_uniformizer, not_or] at a
        have := (v.domain_condition_iff_valuation_le a.1).1 b
        omega
      exact fun i j => (k i).trans (k j).symm)
  zify
  refine this.trans ((mul_le_mul_of_nonneg_left ?_ (by positivity)).trans_eq (mul_assoc _ _ _).symm)
  nlinarith [abs_of_pos homogeneous_height_pos, neg_abs_le (E291425.exists_bounded_eliminant_of_invariant_family base_field Φ), abs_nonneg (E291425.exists_bounded_eliminant_of_invariant_family base_field Φ), homogeneous_height_pos, Nat.cast_nonneg (α := ℤ) T.card]

end AlgebraicCoordinates_1.admissible_local_sections.U
