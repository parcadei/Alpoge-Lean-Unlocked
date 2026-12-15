import P.EvalWeightedHomogeneousScale_M59189

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.finite_place_chordal_distance_properties.T
open Matrix Complex Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem surjective_aeval_of_presentation_equiv {Q : upper_half_plane_relation g ℝ} (hQ : Q.PosSemidef) (h : J (Fin g) ℝ * Q * (J (Fin g) ℝ * Q) = -1) :
    ∃ τ ∈ exi_130 g, complex_of_rooted_direction_system τ = J (Fin g) ℝ * Q := by
  have hp : Q.PosDef := hQ.posDef_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (isUnit_det_of_left_inverse
    (B := -(J (Fin g) ℝ * Q * J (Fin g) ℝ)) (by rw [neg_mul, mul_assoc, h, neg_neg])))
  obtain ⟨c, d, e, b, rfl⟩ : ∃ c d e b, Q = fromBlocks c d e b :=
    ⟨_, _, _, _, (fromBlocks_toBlocks Q).symm⟩
  have hc : c.PosDef := hp.submatrix Sum.inl_injective
  have hs := hp.1.eq
  rw [conjTranspose_eq_transpose_of_trivial, fromBlocks_transpose, fromBlocks_inj] at hs
  rw [show J (Fin g) ℝ * fromBlocks c d e b = fromBlocks (-e) (-b) c d by
    simp [J, fromBlocks_multiply]] at h ⊢
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg, fromBlocks_inj] at h
  obtain ⟨h1, -, h2, -⟩ := h
  have u := (isUnit_iff_isUnit_det _).1 hc.isUnit
  have shifted_commutator_sandwich_eq_zero := mul_nonsing_inv c u
  have mul_106 := nonsing_inv_mul c u
  have s1 : c⁻¹ᵀ = c⁻¹ := by rw [transpose_nonsing_inv, hs.1]
  have s2 : (-(e * c⁻¹))ᵀ = -(e * c⁻¹) := by
    rw [transpose_neg, transpose_mul, s1, hs.2.1]
    linear_combination (norm := noncomm_ring) c⁻¹ * d * shifted_commutator_sandwich_eq_zero - c⁻¹ * h2 * c⁻¹ - mul_106 * (e * c⁻¹)
  refine ⟨of fun i j => ⟨(-(e * c⁻¹)) i j, c⁻¹ i j⟩, ⟨Matrix.ext fun i j => Complex.ext
    (congrFun (congrFun s2 i) j) (congrFun (congrFun s1 i) j), hc.inv⟩, ?_⟩
  change fromBlocks (-(e * c⁻¹) * c⁻¹⁻¹) (-(c⁻¹ + -(e * c⁻¹) * c⁻¹⁻¹ * -(e * c⁻¹))) c⁻¹⁻¹
    (-(c⁻¹⁻¹ * -(e * c⁻¹))) = _
  rw [nonsing_inv_nonsing_inv c u, fromBlocks_inj]
  refine ⟨?_, ?_, rfl, ?_⟩
  · linear_combination (norm := noncomm_ring) (-e) * mul_106
  · linear_combination (norm := noncomm_ring) (-e) * mul_106 * (e * c⁻¹) - h1 * c⁻¹ - b * shifted_commutator_sandwich_eq_zero
  · linear_combination (norm := noncomm_ring) d * shifted_commutator_sandwich_eq_zero - h2 * c⁻¹

theorem residue_bound_le_log_mean_abs {Q : upper_half_plane_relation g ℝ} (h : Q.PosSemidef) (i j) : |Q i j| ≤ Q.trace := by
  have k : ∀ i, Q i i ≤ Q.trace := fun i => Finset.single_le_sum (f := fun i => Q i i)
    (fun i _ => h.diag_nonneg) (Finset.mem_univ i)
  have d := (h.submatrix ![i, j]).det_nonneg
  have s : Q j i = Q i j := h.1.apply i j
  rw [det_fin_two] at d
  change 0 ≤ Q i i * Q j j - Q i j * Q j i at d
  have := mul_le_mul (k i) (k j) h.diag_nonneg h.trace_nonneg
  exact abs_le_of_sq_le_sq (by rw [s] at d; linarith) h.trace_nonneg

theorem eq_zero_of_trace_transpose_mul_self {Q Y : upper_half_plane_relation g ℝ} (hQ : Q.PosDef) (h : (Yᵀ * Q * Y).trace = 0) : Y = 0 := by
  have := (hQ.posSemidef.conjTranspose_mul_mul_same Y).trace_eq_zero_iff.1 h
  rw [mul_assoc] at this
  exact Matrix.ext fun i j => by_contra fun h0 => (hQ.dotProduct_mulVec_pos (x := fun i => Y i j)
    fun h => h0 (congrFun h i)).ne' (congrFun (congrFun this j) j)

theorem exists_minimal_trace (h1 : coefficientNorm_1) (𝔫 : Lie g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    ∃ τ₁ ∈ analytic_sequence_of_auxiliary_hypotheses 𝔫 τ, ∀ τ' ∈ analytic_sequence_of_auxiliary_hypotheses 𝔫 τ, (finite_type_of_open_fiber_point τ₁).trace ≤ (finite_type_of_open_fiber_point τ').trace := by
  let K : Set (upper_half_plane_relation g ℝ) := {Q | (Qᴴ = Q ∧ ∀ x, 0 ≤ star x ⬝ᵥ Q *ᵥ x) ∧
    J (Fin g) ℝ * Q * (J (Fin g) ℝ * Q) = -1 ∧ J (Fin g) ℝ * Q - complex_of_rooted_direction_system τ ∈ derivation_residue_set 𝔫 ∧ Q.trace ≤ (finite_type_of_open_fiber_point τ).trace}
  have hK : IsCompact K := (isCompact_Icc (a := -(finite_type_of_open_fiber_point τ).trace) (b := (finite_type_of_open_fiber_point τ).trace)).matrix.of_isClosed_subset
    (((isClosed_eq (by fun_prop) continuous_id).and (by
        simp only [Set.ofPred_forall]
        exact isClosed_iInter fun x => isClosed_le continuous_const (by fun_prop))).and
      ((isClosed_eq (by fun_prop) continuous_const).and
        (((derivation_residue_set 𝔫).closed_of_finiteDimensional.preimage (f := fun Q => J (Fin g) ℝ * Q - complex_of_rooted_direction_system τ)
          (by fun_prop)).and (isClosed_le (by fun_prop) continuous_const))))
    fun Q hQ i j => abs_le.1 ((residue_bound_le_log_mean_abs (posSemidef_iff_dotProduct_mulVec.2 hQ.1) i j).trans hQ.2.2.2)
  have hm : ∀ τ' ∈ analytic_sequence_of_auxiliary_hypotheses 𝔫 τ, (finite_type_of_open_fiber_point τ').trace ≤ (finite_type_of_open_fiber_point τ).trace → finite_type_of_open_fiber_point τ' ∈ K := fun τ' h h' =>
    ⟨posSemidef_iff_dotProduct_mulVec.1 ((h1 g).1 τ' h.1).2.2.1.posSemidef,
      by rw [symplectic_matrix_mul, ((h1 g).1 τ' h.1).1], by rw [symplectic_matrix_mul]; exact h.2, h'⟩
  obtain ⟨Q, hQ, stable_subspace_of_commuting_span⟩ := hK.exists_isMinOn ⟨_, hm τ ⟨hτ, by simp⟩ le_rfl⟩ (f := trace)
    (continuous_id.matrix_trace).continuousOn
  obtain ⟨τ₁, h, e⟩ := surjective_aeval_of_presentation_equiv (posSemidef_iff_dotProduct_mulVec.2 hQ.1) hQ.2.1
  refine ⟨τ₁, ⟨h, e ▸ hQ.2.2.1⟩, fun τ' h' => ?_⟩
  rw [show finite_type_of_open_fiber_point τ₁ = Q by simp [finite_type_of_open_fiber_point, e, ← mul_assoc, J_squared]]
  exact (le_total _ _).elim (fun h => stable_subspace_of_commuting_span (hm τ' h' h)) hQ.2.2.2.trans

theorem trace_minimizer_condition (h1 : coefficientNorm_1) (abv_100 : mv_polynomial_continuity_condition) (h7 : PadicLieComparison) (h_loc_9582 : continuous_polynomial_bound) {𝔫 : Lie g} {τ : WittCoordinateLift g} (h : lie_subspace_compatible 𝔫 τ)
    (hm : ∀ τ' ∈ analytic_sequence_of_auxiliary_hypotheses 𝔫 τ, (finite_type_of_open_fiber_point τ).trace ≤ (finite_type_of_open_fiber_point τ').trace) {Y : upper_half_plane_relation g ℝ} (hY : Y ∈ derivation_residue_set 𝔫)
    (ha : complex_of_rooted_direction_system τ * Y + Y * complex_of_rooted_direction_system τ = 0) : 0 ≤ (J (Fin g) ℝ * (complex_of_rooted_direction_system τ * Y)).trace := by
  obtain ⟨a1, a2, a3, -, ⟨O, hO, e⟩, -, le_one_sub_inv_mul⟩ := abv_100 g τ h.1
  obtain ⟨-, evr_100, blm_100, def_100⟩ := h7 g τ h.1
  obtain ⟨s, ⟨s1, s2⟩, -⟩ := evr_100 Y ha (specialization_of_upper_half_plane h.2.1 hY)
  have z := a1 τ h.1
  rw [a3] at z
  have c0 : Tendsto (fun r : ℝ => (r : ℂ) • s) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have c1 : ∀ᶠ r : ℝ in 𝓝[>] 0, (r : ℂ) • s ∈ scaled_ball_mean_le_integral τ :=
    (c0.eventually (hO.mem_nhds (e.subset z.1).1)).mono fun r hr => e.superset ⟨hr, s1.smul _⟩
  have c2 := (((h1 g).2.2.1.comp le_one_sub_inv_mul fun s hs => (a2 s hs).1) 0 z.1).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨c0, c1⟩)
  rw [Function.comp_apply, z.2] at c2
  have curve_point_vanishing_of_fiber_hypotheses := ge_of_tendsto (((by fun_prop : Continuous fun A : upper_half_plane_relation g ℝ =>
    (J (Fin g) ℝ * (complex_of_rooted_direction_system τ * Y + A * Y)).trace).tendsto _).comp c2) (b := 0) (by
    filter_upwards [c1, self_mem_nhdsWithin] with r hr tendsto_inv_pow_at_top_zero
    have d1 := hm _ ((h_loc_9582 g 𝔫 τ h _ (a2 _ hr).1).2 (by
      rw [(a2 _ hr).2.1]
      exact Submodule.smul_mem _ _ (((def_100 𝔫 h).1 s).2 ⟨s1, s2 ▸ hY⟩)))
    have d2 := (blm_100 _ hr).1
    rw [show siegel_transition_matrix τ ((r : ℂ) • s) = r • Y by
      rw [← s2, siegel_transition_matrix, siegel_transition_matrix, hermitian_pairing_eq_twice_norm_sq, hermitian_pairing_eq_twice_norm_sq, Matrix.mul_smul, Matrix.smul_mul]
      ext; simp; ring] at d2
    simp only [finite_type_of_open_fiber_point, Function.comp_apply] at d1 ⊢
    generalize complex_of_rooted_direction_system (translate_witt_lift τ ((r : ℂ) • s)) = A at d1 d2 ⊢
    have d3 : A = complex_of_rooted_direction_system τ - r • (complex_of_rooted_direction_system τ * Y + A * Y) := by
      rw [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc,
        eq_neg_of_add_eq_zero_right ha] at d2
      linear_combination (norm := module) d2
    rw [d3, mul_sub, mul_smul_comm, trace_neg, trace_neg, trace_sub, trace_smul, smul_eq_mul] at d1
    exact nonneg_of_mul_nonneg_right (by linarith) tendsto_inv_pow_at_top_zero)
  rw [mul_add, trace_add] at curve_point_vanishing_of_fiber_hypotheses
  linarith

theorem affine_height_le_of_pullback_vanishes (h1 : coefficientNorm_1) (h3 : period_coordinate_list) (h5 : lie_trace_nondegeneracy) (abv_100 : mv_polynomial_continuity_condition) (h7 : PadicLieComparison) (h_loc_9582 : continuous_polynomial_bound) (h_loc_102 : polynomial_continuity_condition_17) : adjoint_mem_and_neg_eigenvalue :=
    fun g 𝔫 τ X t h hX ht H => by
  obtain ⟨τ₁, m1, dot_product_singleton_words⟩ := exists_minimal_trace h1 𝔫 h.1
  obtain ⟨n1, e, -⟩ := (h_loc_102 g 𝔫 τ h).2.1 τ₁ m1
  rw [← e] at dot_product_singleton_words
  obtain ⟨derivation_coordinate_eq_sum, -, tensor_valuation_bound, -⟩ := (h1 g).1 τ₁ n1.1
  refine ⟨τ₁, m1, ht, fun A hA hc => ?_⟩
  have shifted_commutator_sandwich_eq_zero : ∀ Z ∈ derivation_residue_set 𝔫, (toR (exists_derivation_over_algebraic_extension t) * Z).trace = X * (J (Fin g) ℝ * Z).trace := fun Z int_109 => by
    have := trace_mul_eq_zero_of_mem (Z := toR _) (fun A hA => by rw [← to_real_mul, trace_to_real_1, H A hA, Rat.cast_zero]) int_109
    rw [to_real_sub, to_real_rat_smul, map_symplectic_form_rat_1, symplectic_form_to_real, sub_mul, smul_mul_assoc, trace_sub, trace_smul, smul_eq_mul,
      Rat.cast_natCast] at this
    linarith
  have ana_103 : ∀ B, complex_of_rooted_direction_system τ₁ * (complex_of_rooted_direction_system τ₁ * B - B * complex_of_rooted_direction_system τ₁) + (complex_of_rooted_direction_system τ₁ * B - B * complex_of_rooted_direction_system τ₁) * complex_of_rooted_direction_system τ₁ = 0 := fun B => by
    linear_combination (norm := noncomm_ring) derivation_coordinate_eq_sum * B - B * derivation_coordinate_eq_sum
  have mul_106 : ∀ Y ∈ derivation_residue_set 𝔫, complex_of_rooted_direction_system τ₁ * Y + Y * complex_of_rooted_direction_system τ₁ = 0 → (J (Fin g) ℝ * Y).trace = 0 := fun Y hY ha => by
    have e : complex_of_rooted_direction_system τ₁ * (complex_of_rooted_direction_system τ₁ * Y - Y * complex_of_rooted_direction_system τ₁) = -(Y + Y) := by
      linear_combination (norm := noncomm_ring) derivation_coordinate_eq_sum * (Y + Y) - complex_of_rooted_direction_system τ₁ * ha
    have c1 := trace_minimizer_condition h1 abv_100 h7 h_loc_9582 n1 dot_product_singleton_words (ad_stable_of_generators n1 hY) (ana_103 Y)
    have c2 := trace_minimizer_condition h1 abv_100 h7 h_loc_9582 n1 dot_product_singleton_words (neg_mem (ad_stable_of_generators n1 hY)) (by
      rw [mul_neg, neg_mul, ← neg_add, ana_103, neg_zero])
    simp only [mul_neg, e, trace_neg, mul_add, trace_add] at c1 c2
    linarith
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := (h5 g 𝔫 τ₁ n1).2.1 _ (sub_mem_comm_iff.1 (ad_stable_of_generators n1 (mem_real_span_of_rational_duals ht)))
    fun Z int_109 => by rw [trace_commutator_mul, shifted_commutator_sandwich_eq_zero _ (ad_stable_of_generators n1 int_109), mul_106 _ (ad_stable_of_generators n1 int_109) (ana_103 Z), mul_zero]
  replace hc := congrArg toR hc
  rw [to_real_mul, to_real_mul] at hc
  have hY := ad_stable_of_generators n1 (mem_real_span_of_rational_duals hA)
  have ha := ana_103 (toR A)
  have scaled_product_le_scaled_sq : toR (exists_derivation_over_algebraic_extension t) * (complex_of_rooted_direction_system τ₁ * toR A - toR A * complex_of_rooted_direction_system τ₁) -
      (complex_of_rooted_direction_system τ₁ * toR A - toR A * complex_of_rooted_direction_system τ₁) * toR (exists_derivation_over_algebraic_extension t) = 0 := by
    linear_combination (norm := noncomm_ring) ad_mul_vec_eq_inclusion_mul_ad_mul_projection * toR A - toR A * ad_mul_vec_eq_inclusion_mul_ad_mul_projection - complex_of_rooted_direction_system τ₁ * hc + hc * complex_of_rooted_direction_system τ₁
  rw [← sub_eq_zero]
  generalize complex_of_rooted_direction_system τ₁ * toR A - toR A * complex_of_rooted_direction_system τ₁ = Y at hY ha scaled_product_le_scaled_sq
  have connected_invariant_open_comparison := shifted_commutator_sandwich_eq_zero _ (((h3 g).2.2 𝔫).2.2.1 Y hY _ (ad_stable_of_generators n1 hY))
  have s : Yᵀ * J (Fin g) ℝ + J (Fin g) ℝ * Y = 0 := specialization_of_upper_half_plane n1.2.1 hY
  rw [← trace_commutator_mul, scaled_product_le_scaled_sq, zero_mul, trace_zero, show J (Fin g) ℝ * (Y * (complex_of_rooted_direction_system τ₁ * Y - Y * complex_of_rooted_direction_system τ₁) -
      (complex_of_rooted_direction_system τ₁ * Y - Y * complex_of_rooted_direction_system τ₁) * Y) = 4 • (Yᵀ * finite_type_of_open_fiber_point τ₁ * Y) by
    rw [finite_type_of_open_fiber_point]
    linear_combination (norm := noncomm_ring) 4 • (s * (complex_of_rooted_direction_system τ₁ * Y)) - J (Fin g) ℝ * ha * Y -
      J (Fin g) ℝ * Y * ha, trace_smul] at connected_invariant_open_comparison
  exact eq_zero_of_trace_transpose_mul_self tensor_valuation_bound (by simpa [hX.ne'] using connected_invariant_open_comparison)

theorem integral_relation_of_continuity (h1 : coefficientNorm_1) (h_loc_6392 : period_coordinate_list) (h4 : exponential_coordinate_list) (h_arg_13272 : polynomial_continuity_condition_17) (h_arg_2220 : small_range_lie_subspace_laws) : analytic_subfield_condition_1 :=
    fun g 𝔫 t τ₁ τ₂ h hw p1 p2 => by
  obtain ⟨𝔷, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := (h4 g).2.2.2.1 {exists_derivation_over_algebraic_extension t}
  obtain ⟨derivation_coordinate_eq_sum, -, deriv_eq_sub_base_value, -⟩ := (h1 g).1 τ₁ h.1
  obtain ⟨tensor_valuation_bound, -, coordinate_ratio_bound, -⟩ := (h1 g).1 τ₂ hw.1
  have k := ad_mul_vec_eq_zero_of_mem (𝔩 := 𝔫 ⊓ 𝔷) (fun A hA => p1.2 A hA.1 ((map_zeta_ratio_inv_action A).1 hA.2 _ rfl)) ((derivation_residue_inf h4 𝔫 𝔷).ge
    ⟨hw.2, (determinant_product_equations_of_fintype _).2 fun B hB => by rw [hB, sub_mul, mul_sub, p1.2 _ p1.1 rfl, p2.2 _ p1.1 rfl]⟩)
  refine (h1 g).2.1 hw.1 h.1 ((deriv_eq_sub_base_value.add coordinate_ratio_bound).isUnit.mul_left_cancel ?_)
  rw [finite_type_of_open_fiber_point, finite_type_of_open_fiber_point]
  linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (derivation_coordinate_eq_sum - tensor_valuation_bound - k)

theorem valuation_of_lie_reduction_1 (h1 : coefficientNorm_1) (h4 : exponential_coordinate_list) (hlo_156 : lie_normalizer_reduction_2) : finite_prime_condition := fun g 𝔫 t τ τ₁ h hm h0 hw p => by
  obtain ⟨𝔷, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := (h4 g).2.2.2.1 {exists_derivation_over_algebraic_extension t}
  have k := ((h4 g).2.2.2.2 τ₁ hw.1).2
  refine lt_of_le_of_ne (k _ (sub_add_cancel (complex_of_rooted_direction_system τ₁) (complex_of_rooted_direction_system τ) ▸ add_mem (derivation_residue_set_mono_1 hm hw.2)
    ((h4 g).2.2.2.2 τ h.1.1).1.2.2)) fun e => h0 (le_bot_iff.1
      ((((hlo_156 g 𝔫 τ).2 h).1 τ₁ hw).2 ⊥ fun Y hY => ?_))
  have shifted_commutator_sandwich_eq_zero := (hm.trans e.ge).trans (k 𝔷 ((determinant_product_equations_of_fintype _).2 fun B hB => hB ▸ p.2 _ p.1 rfl))
  have mul_106 := ad_mul_vec_eq_zero_of_mem (fun A hA => p.2 A hA ((map_zeta_ratio_inv_action A).1 (shifted_commutator_sandwich_eq_zero hA) _ rfl)) hY.1
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : complex_of_rooted_direction_system τ₁ * Y + Y * complex_of_rooted_direction_system τ₁ = 0 := hY.2
  have derivation_coordinate_eq_sum := ((h1 g).1 τ₁ hw.1).1
  have : Y + Y = 0 := by
    linear_combination (norm := noncomm_ring) derivation_coordinate_eq_sum * (Y + Y) - complex_of_rooted_direction_system τ₁ * (mul_106 + ad_mul_vec_eq_inclusion_mul_ad_mul_projection)
  rw [← two_smul ℝ, smul_eq_zero_iff_right two_ne_zero] at this
  exact this ▸ zero_mem _

end SiegelGeometry.finite_place_chordal_distance_properties.T
