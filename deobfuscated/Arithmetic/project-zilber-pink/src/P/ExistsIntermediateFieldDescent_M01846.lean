import P.ContDiffClmApplyOfContDiff_M68521

set_option autoImplicit false
noncomputable section
namespace differential_continuity_condition.local_section_transform_1
open Matrix Complex SiegelGeometry
open differential_continuity_condition.OrthogonalCoordinateConditions (smooth_bilinear_compact_bound con_100 aeval_preserves_congruence subobject_family_relation)
variable {m g : ℕ} {Q : Matrix (Fin m) (Fin m) ℤ}
namespace N

def normalized_inverse_data_of_eval (X Y Z : upper_half_plane_relation g ℝ) : ℝ := (X * Y * X * Z).trace
theorem inverse_pairing_add_self (X Y Z : upper_half_plane_relation g ℝ) : normalized_inverse_data_of_eval X (Y + Z) (Y + Z) = normalized_inverse_data_of_eval X Y Y + 2 * normalized_inverse_data_of_eval X Z Y + normalized_inverse_data_of_eval X Z Z := by
  have : (X * Y * X * Z).trace = (X * Z * X * Y).trace := by
    rw [mul_assoc (X * Y), trace_mul_comm, ← mul_assoc]
  simp only [normalized_inverse_data_of_eval, mul_add, add_mul, trace_add, this]
  ring
theorem coordinate_neighborhood_add {Y Z : upper_half_plane_relation g ℝ} (a : PlaceSpecialization Y) (b : PlaceSpecialization Z) (t : ℝ) : PlaceSpecialization (Y + t • Z) := by
  unfold PlaceSpecialization at *
  rw [transpose_add, transpose_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, add_add_add_comm, ← smul_add, a, b,
    smul_zero, add_zero]
section
variable (l1 : coefficientNorm_1) {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) {Y Z : upper_half_plane_relation g ℝ} (a : PlaceSpecialization Y)
include l1 h a
theorem agree_on_adjoin : (finite_type_of_open_fiber_point τ)⁻¹ * Yᵀ * finite_type_of_open_fiber_point τ = complex_of_rooted_direction_system τ * Y * complex_of_rooted_direction_system τ := by
  have s := ((l1 g).1 τ h).1
  rw [show (finite_type_of_open_fiber_point τ)⁻¹ = -(complex_of_rooted_direction_system τ * J _ ℝ) from inv_eq_right_inv (by
    rw [finite_type_of_open_fiber_point, neg_mul_neg, mul_assoc, ← mul_assoc (complex_of_rooted_direction_system τ), s, neg_one_mul, mul_neg, J_squared, neg_neg]), finite_type_of_open_fiber_point]
  unfold PlaceSpecialization at a
  linear_combination (norm := noncomm_ring) complex_of_rooted_direction_system τ * J (Fin g) ℝ * a * complex_of_rooted_direction_system τ - complex_of_rooted_direction_system τ * J_squared (Fin g) ℝ * Y * complex_of_rooted_direction_system τ
theorem trace_eq_normalized_inverse_data : (Yᵀ * finite_type_of_open_fiber_point τ * Y * (finite_type_of_open_fiber_point τ)⁻¹).trace = normalized_inverse_data_of_eval (complex_of_rooted_direction_system τ) Y Y := by
  rw [trace_mul_comm, ← mul_assoc, ← mul_assoc, agree_on_adjoin l1 h a, normalized_inverse_data_of_eval]
theorem inverse_pairing_pos (n : Y ≠ 0) : 0 < normalized_inverse_data_of_eval (complex_of_rooted_direction_system τ) Y Y := by
  have p := ((l1 g).1 τ h).2.2.1
  have := (p.inv.transpose.kronecker p).dotProduct_mulVec_pos (x := Y.vec) (by rwa [Ne, vec_eq_zero_iff])
  rwa [kronecker_mulVec_vec, star_trivial, vec_dotProduct_vec, transpose_transpose, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, trace_eq_normalized_inverse_data l1 h a] at this
theorem normalized_inverse_self_nonneg : 0 ≤ normalized_inverse_data_of_eval (complex_of_rooted_direction_system τ) Y Y := by
  obtain rfl | n := eq_or_ne Y 0
  exacts [by simp [normalized_inverse_data_of_eval], (inverse_pairing_pos l1 h a n).le]
theorem valuation_comparison_of_local_agreement (b : PlaceSpecialization Z) : 2 * |(Z * Y).trace| ≤ normalized_inverse_data_of_eval (complex_of_rooted_direction_system τ) Y Y + normalized_inverse_data_of_eval (complex_of_rooted_direction_system τ) Z Z := by
  obtain ⟨s, c, -⟩ := (l1 g).1 τ h
  have k : PlaceSpecialization (complex_of_rooted_direction_system τ * Z * complex_of_rooted_direction_system τ) := by
    unfold PlaceSpecialization at *
    rw [transpose_mul, transpose_mul]
    linear_combination (norm := noncomm_ring) (complex_of_rooted_direction_system τ)ᵀ * Zᵀ * c - (complex_of_rooted_direction_system τ)ᵀ * b * complex_of_rooted_direction_system τ + c * Z * complex_of_rooted_direction_system τ
  have e : complex_of_rooted_direction_system τ * (complex_of_rooted_direction_system τ * Z * complex_of_rooted_direction_system τ) * complex_of_rooted_direction_system τ = Z := by
    linear_combination (norm := noncomm_ring) s * Z * complex_of_rooted_direction_system τ * complex_of_rooted_direction_system τ - Z * s
  have p := fun t => normalized_inverse_self_nonneg l1 h (coordinate_neighborhood_add a k t)
  simp only [inverse_pairing_add_self] at p
  simp only [normalized_inverse_data_of_eval, mul_smul_comm, smul_mul_assoc, e, trace_smul, smul_eq_mul, trace_mul_comm Z (_ * _)] at p ⊢
  rcases abs_cases (Z * Y).trace with x | x <;> linarith [p 1, p (-1)]
end

def projective_line_zero_count : upper_half_plane_relation g ℤ →+* upper_half_plane_relation g ℝ := (Int.castRingHom ℝ).mapMatrix
theorem graph_coordinates_eq_rational_trace (A : upper_half_plane_relation g ℤ) : toR (exists_derivation_over_algebraic_extension A) = projective_line_zero_count A := by ext; simp [toR, exists_derivation_over_algebraic_extension, projective_line_zero_count]
theorem projective_count_inv_mul (δ : GermExpressionBound g) : projective_line_zero_count δ⁻¹.1 * projective_line_zero_count δ.1 = 1 := by
  rw [← map_mul, ← Submonoid.coe_mul, inv_mul_cancel]; exact map_one _
def ad (δ : GermExpressionBound g) : upper_half_plane_relation g ℝ →ₐ[ℝ] upper_half_plane_relation g ℝ :=
  .ofLinearMap (.mulRight ℝ (projective_line_zero_count δ⁻¹.1) ∘ₗ .mulLeft ℝ (projective_line_zero_count δ.1))
    ((congrArg (· * _) (mul_one _)).trans (mul_eq_one_comm.1 (projective_count_inv_mul δ))) fun A B => (local_section_transform_1.D.coeff_mul_sub_extremes_mem (projective_count_inv_mul δ) A B).symm
theorem ad_apply_eq_sum (δ : GermExpressionBound g) (Y : upper_half_plane_relation g ℝ) : ad δ Y = projective_line_zero_count δ.1 * Y * projective_line_zero_count δ⁻¹.1 := rfl
theorem trace_ad_conjugation (δ : GermExpressionBound g) (Y : upper_half_plane_relation g ℝ) : (ad δ Y).trace = Y.trace := by
  rw [ad_apply_eq_sum, trace_mul_comm, ← mul_assoc, projective_count_inv_mul, one_mul]
theorem normalized_inverse_data_ad_invariant (δ : GermExpressionBound g) (X Y Z : upper_half_plane_relation g ℝ) : normalized_inverse_data_of_eval (ad δ X) (ad δ Y) (ad δ Z) = normalized_inverse_data_of_eval X Y Z := by
  simp only [normalized_inverse_data_of_eval, ← map_mul, trace_ad_conjugation]
theorem place_specialization_ad (δ : GermExpressionBound g) {Y : upper_half_plane_relation g ℝ} (a : PlaceSpecialization Y) : PlaceSpecialization (ad δ Y) := by
  have s := congrArg projective_line_zero_count (SymplecticGroup.mem_iff'.1 δ.2)
  rw [map_mul, map_mul, show projective_line_zero_count (J (Fin g) ℤ) = J (Fin g) ℝ from map_J _ _, show projective_line_zero_count δ.1ᵀ = (projective_line_zero_count δ.1)ᵀ from rfl] at s
  have i := mul_eq_one_comm.1 (projective_count_inv_mul δ)
  have j := congrArg transpose i
  unfold PlaceSpecialization at *
  rw [transpose_mul, transpose_one] at j
  rw [ad_apply_eq_sum, transpose_mul, transpose_mul]
  generalize projective_line_zero_count δ⁻¹.1 = b at *
  generalize projective_line_zero_count δ.1 = r at *
  linear_combination (norm := noncomm_ring) bᵀ * a * b + bᵀ * Yᵀ * s * b + bᵀ * s * Y * b
    - bᵀ * Yᵀ * rᵀ * J (Fin g) ℝ * i - j * J (Fin g) ℝ * r * Y * b
theorem valuation_action_eq_ad (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (δ : GermExpressionBound g) {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) : complex_of_rooted_direction_system (arithmeticAction_1 δ.1 τ) = ad δ (complex_of_rooted_direction_system τ) := by
  rw [(exists_square_decomposition_of_quartic g).1, (((exists_square_decomposition_of_quartic g).2.2.2 _ ((exists_square_decomposition_of_quartic g).2.1 δ).1).2 τ h).2.1, graph_coordinates_eq_rational_trace, inv_eq_left_inv (projective_count_inv_mul δ), ad_apply_eq_sum]
variable (K : ModularDivisibilityData Q g)
theorem exists_common_matrix_denominator : ∃ (D : ℕ) (C : Fin m → upper_half_plane_relation g ℤ), 0 < D ∧ ∀ i, projective_line_zero_count (C i) = (D : ℝ) • K.commuting_span_involution_bound ℝ (Pi.single i 1) := by
  let q := fun p : Fin m × power_series_order_ideal g × power_series_order_ideal g => K.c p.1 p.2.1 p.2.2
  choose k hk using fun p => Finset.dvd_prod_of_mem (fun p => (q p).den) (Finset.mem_univ p)
  refine ⟨_, fun i => .of fun a b => k (i, a, b) * (q (i, a, b)).num,
    Finset.prod_pos fun p (_ : p ∈ Finset.univ) => (q p).den_pos, fun i => Matrix.ext fun a b => ?_⟩
  rw [hk (i, a, b), ModularDivisibilityData.commuting_span_involution_bound, Fintype.linearCombination_apply_single, one_smul]
  change ((_ * _ : ℤ) : ℝ) = _ * (q (i, a, b) : ℝ)
  rw [Int.cast_mul, ← Rat.cast_intCast (q _).num, ← Rat.mul_den_eq_num]
  push_cast; ring
theorem exists_compatible_lift (δ : GermExpressionBound g) (h : IteratedIdealBounds m ℤ) (e : ∀ v, ad δ (K.commuting_span_involution_bound ℝ v) = K.commuting_span_involution_bound ℝ (eventually_bounded_family_relation_of_mem_adjoin ℝ h *ᵥ v)) : K.Lift (exists_derivation_over_algebraic_extension δ.1) h 1 := fun v => by
  have c : ∀ v, toR (K.commuting_span_involution_bound ℚ v) = K.commuting_span_involution_bound ℝ fun i => v i := fun v => Matrix.ext fun _ _ => by
    simp [toR, ModularDivisibilityData.commuting_span_involution_bound, Fintype.linearCombination_apply, Matrix.sum_apply]
  have t : ∀ A B : upper_half_plane_relation g ℚ, toR (A * B) = toR A * toR B := fun _ _ => Matrix.map_mul (f := Rat.castHom ℝ)
  refine Matrix.map_injective (Rat.cast_injective (α := ℝ)) ?_
  change toR _ = toR _
  rw [one_smul, t, t, c, c, graph_coordinates_eq_rational_trace, show (fun i => ((eventually_bounded_family_relation_of_mem_adjoin ℚ h *ᵥ v) i : ℝ)) = eventually_bounded_family_relation_of_mem_adjoin ℝ h *ᵥ fun i => v i from
    funext fun i => by simp [eventually_bounded_family_relation_of_mem_adjoin, mulVec, dotProduct], ← e, ad_apply_eq_sum, mul_assoc, projective_count_inv_mul, mul_one]
end N
open N

theorem exi_145 (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (alg : alg_of_size_of_invariant_siegel_quot) (eve_101 : analytic_derivative_condition_10) : local_ideal_condition := by
  intro m g Q K N is_compatible_lie_extension z hz
  obtain ⟨-, q0, al, -⟩ := alg m g Q K
  obtain ⟨p1, p2, -⟩ := eve_101 m g Q K
  have sp := fun v => ((al ℝ).2.1 v).1
  have tr := fun v w => (((al ℝ).2.1 v).2 w).2.1
  have exists_rational_intertwiner_of_weight_vanishing : ∀ z ∈ K.AlgebraicCoordinateData, ∀ v, ∃ w, complex_of_rooted_direction_system (K.translated_coordinate_estimate z) * K.commuting_span_involution_bound ℝ v * complex_of_rooted_direction_system (K.translated_coordinate_estimate z) = K.commuting_span_involution_bound ℝ w := fun z h v =>
    let ⟨_, _, _, _, e⟩ := (p1 z h.1).2.2.2
    ⟨_, by rw [(p2 z h).2.1, e, ← map_neg]⟩
  clear al p1 alg eve_101
  obtain ⟨D, C, padic_field_derivation, hC⟩ := exists_common_matrix_denominator K
  obtain ⟨N₂, hN⟩ := exists_nat_gt (∑ i, normalized_inverse_data_of_eval (complex_of_rooted_direction_system (K.translated_coordinate_estimate z)) (K.commuting_span_involution_bound ℝ (Pi.single i 1)) (K.commuting_span_involution_bound ℝ (Pi.single i 1)))
  have symmetric_shear_conjugation := K.pos
  refine ⟨2 * g * D ^ 2 * Q.det.natAbs ^ 2 * (N * (N₂ + 1)), by positivity, fun δ c ⟨z', hz', specialize_integer_variables⟩ => ?_⟩
  choose X hX using c
  have residue_coordinate_1 : projective_line_zero_count δ.1 = 1 + (2 * g * D ^ 2 * Q.det ^ 2 * (N * (N₂ + 1)) : ℝ) • projective_line_zero_count (.of X) := by
    rw [← sub_eq_iff_eq_add', ← map_one projective_line_zero_count, ← map_sub]
    ext i j
    refine (congrArg (Int.cast : ℤ → ℝ) (hX i j)).trans ?_
    simp [projective_line_zero_count]
  obtain ⟨V, hV⟩ : ∃ V : IteratedIdealBounds m ℤ, ∀ i j, (Q * V) i j = -Q.det ^ 2 * (C i * ((.of X * C j - C j * .of X) * δ⁻¹.1)).trace :=
    ⟨-Q.det • (Q.adjugate * .of fun i j => (C i * ((.of X * C j - C j * .of X) * δ⁻¹.1)).trace), fun i j => by
      rw [Matrix.mul_smul, ← mul_assoc, mul_adjugate, smul_mul_assoc, one_mul]
      simp only [Matrix.smul_apply, of_apply, smul_eq_mul]; ring⟩
  obtain ⟨M, hM⟩ : ∃ M, M = 1 + (N * (N₂ + 1) : ℤ) • V := ⟨_, rfl⟩
  let y := (ad δ).toLinearMap ∘ₗ K.commuting_span_involution_bound ℝ - K.commuting_span_involution_bound ℝ ∘ₗ (eventually_bounded_family_relation_of_mem_adjoin ℝ M).mulVecLin
  have hy : ∀ v, ad δ (K.commuting_span_involution_bound ℝ v) = y v + K.commuting_span_involution_bound ℝ (eventually_bounded_family_relation_of_mem_adjoin ℝ M *ᵥ v) := fun v => (sub_add_cancel _ _).symm
  clear_value y
  have auxiliary_polynomial_substitution_1 : ∀ v, PlaceSpecialization (y v) := fun v => by simpa [hy] using coordinate_neighborhood_add (place_specialization_ad δ (sp v)) (sp (eventually_bounded_family_relation_of_mem_adjoin ℝ M *ᵥ v)) (-1)
  have h0 : ∀ i j, (K.commuting_span_involution_bound ℝ (Pi.single i 1) * y (Pi.single j 1)).trace = 0 := fun i j => by
    have a := congrArg (Int.castRingHom ℝ) (hV i j)
    rw [map_mul, AddMonoidHom.map_trace] at a
    change _ = _ * (projective_line_zero_count _).trace at a
    have b : ∀ Y, ad δ Y = Y + (projective_line_zero_count δ.1 * Y - Y * projective_line_zero_count δ.1) * projective_line_zero_count δ⁻¹.1 := fun Y => by
      rw [sub_mul, mul_assoc Y, mul_eq_one_comm.1 (projective_count_inv_mul δ), mul_one, add_sub_cancel, ad_apply_eq_sum]
    rw [eq_sub_of_add_eq (hy _).symm, b, residue_coordinate_1, add_mul 1, mul_add (K.commuting_span_involution_bound ℝ _) 1, one_mul, mul_one, add_sub_add_left_eq_sub,
      mul_sub, mul_add (K.commuting_span_involution_bound ℝ _), trace_sub, trace_add, tr, tr, mulVec_mulVec, ← local_section_transform_1.D.adjoin_constants_mul, hM, mul_add Q, mul_one, Matrix.mul_smul Q]
    simp only [map_mul, map_sub, hC, mul_smul_comm, smul_mul_assoc, ← smul_sub, trace_smul, smul_eq_mul, eq_intCast,
      eventually_bounded_family_relation_of_mem_adjoin, mulVec_single_one, single_one_dotProduct, col_apply, map_apply, Matrix.add_apply, Matrix.smul_apply] at a ⊢
    push_cast at a ⊢
    linear_combination 2 * g * (N * (N₂ + 1)) * a
  have h1 : ∀ w v, (K.commuting_span_involution_bound ℝ w * y v).trace = 0 := fun w v => by
    rw [pi_eq_sum_univ' v, map_sum, pi_eq_sum_univ' w, map_sum]
    simp only [map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, trace_sum, trace_smul, h0,
      smul_zero, Finset.sum_const_zero]
  have h2 : ∀ v w, (y v * y w).trace = -2 * g * v ⬝ᵥ eventually_bounded_family_relation_of_mem_adjoin ℝ (Q - Mᵀ * Q * M) *ᵥ w := fun v w => by
    have := trace_ad_conjugation δ (K.commuting_span_involution_bound ℝ v * K.commuting_span_involution_bound ℝ w)
    rw [map_mul, hy, hy, add_mul, mul_add, mul_add, trace_add, trace_add, trace_add, trace_mul_comm _ (K.commuting_span_involution_bound ℝ _), h1,
      h1, tr, tr, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec] at this
    rw [show eventually_bounded_family_relation_of_mem_adjoin ℝ (Q - Mᵀ * Q * M) = eventually_bounded_family_relation_of_mem_adjoin ℝ Q - eventually_bounded_family_relation_of_mem_adjoin ℝ (Mᵀ * Q * M) by ext; simp [eventually_bounded_family_relation_of_mem_adjoin], local_section_transform_1.D.adjoin_constants_mul, local_section_transform_1.D.adjoin_constants_mul, sub_mulVec,
      dotProduct_sub, show eventually_bounded_family_relation_of_mem_adjoin ℝ Mᵀ = (eventually_bounded_family_relation_of_mem_adjoin ℝ M)ᵀ from rfl]
    linarith
  have s := (p2 z hz).1
  have s' := (p2 z' hz').1
  have e' : complex_of_rooted_direction_system (K.translated_coordinate_estimate z') = ad δ (complex_of_rooted_direction_system (K.translated_coordinate_estimate z)) := specialize_integer_variables ▸ valuation_action_eq_ad exists_square_decomposition_of_quartic δ s
  have h3 : ∀ w v, normalized_inverse_data_of_eval (complex_of_rooted_direction_system (K.translated_coordinate_estimate z')) (K.commuting_span_involution_bound ℝ w) (y v) = 0 := fun w v =>
    (exists_rational_intertwiner_of_weight_vanishing z' hz' w).elim fun u e => by rw [normalized_inverse_data_of_eval, e, h1]
  have h4 : ∀ i, normalized_inverse_data_of_eval (complex_of_rooted_direction_system (K.translated_coordinate_estimate z')) (y (Pi.single i 1)) (y (Pi.single i 1)) < N₂ := fun i => by
    refine lt_of_le_of_lt ?_ ((Finset.single_le_sum (fun i _ => normalized_inverse_self_nonneg l1 s (sp _)) (Finset.mem_univ i)).trans_lt hN)
    rw [← normalized_inverse_data_ad_invariant δ (complex_of_rooted_direction_system (K.translated_coordinate_estimate z)), ← e', hy, inverse_pairing_add_self, h3]
    linarith [normalized_inverse_self_nonneg l1 s' (sp (eventually_bounded_family_relation_of_mem_adjoin ℝ M *ᵥ Pi.single i 1))]
  have h5 : Q - Mᵀ * Q * M = 0 := Matrix.ext fun i j => by
    refine Int.eq_zero_of_abs_lt_dvd (m := N₂ + 1) ⟨N * (-(Vᵀ * Q * M + Q * V)) i j, ?_⟩ ?_
    · rw [show Q - Mᵀ * Q * M = (N * (N₂ + 1) : ℤ) • -(Vᵀ * Q * M + Q * V) by
        nth_rewrite 1 [hM]
        rw [transpose_add, transpose_one, transpose_smul, add_mul, add_mul, one_mul]
        nth_rewrite 1 [hM]
        simp only [mul_add, mul_one, mul_smul_comm, smul_mul_assoc]
        module, Matrix.smul_apply, smul_eq_mul]
      ring
    · have := valuation_comparison_of_local_agreement l1 s' (auxiliary_polynomial_substitution_1 (Pi.single j 1)) (auxiliary_polynomial_substitution_1 (Pi.single i 1))
      rw [h2, mulVec_single_one, single_one_dotProduct, col_apply, eventually_bounded_family_relation_of_mem_adjoin, map_apply, abs_mul, abs_mul, abs_neg, abs_two,
        Nat.abs_cast] at this
      have g1 : (1 : ℝ) ≤ g := by exact_mod_cast symmetric_shear_conjugation
      have : |(((Q - Mᵀ * Q * M) i j : ℤ) : ℝ)| < N₂ + 1 := by
        nlinarith [h4 i, h4 j, abs_nonneg (((Q - Mᵀ * Q * M) i j : ℤ) : ℝ)]
      exact_mod_cast this
  have abv_100 := exists_compatible_lift K δ M fun v => by
    obtain ⟨u, e⟩ := exists_rational_intertwiner_of_weight_vanishing z hz v
    have a := congrArg (fun Y => (ad δ Y * y v).trace) e
    simp only [map_mul, ← e', hy, mul_add, add_mul, trace_add, h1, h2, h5] at a
    rw [hy, by_contra fun n : y v ≠ 0 => (inverse_pairing_pos l1 s' (auxiliary_polynomial_substitution_1 v) n).ne' (by
      have b := h3 (eventually_bounded_family_relation_of_mem_adjoin ℝ M *ᵥ v) v
      rw [normalized_inverse_data_of_eval] at b ⊢
      rw [b] at a
      simpa [eventually_bounded_family_relation_of_mem_adjoin] using a), zero_add]
  rw [sub_eq_zero] at h5
  have d := congrArg det h5
  rw [det_mul, det_mul, det_transpose, mul_right_comm, eq_comm, mul_eq_right₀ q0] at d
  obtain ⟨h, rfl⟩ := (isUnit_iff_isUnit_det M).2 (.of_mul_eq_one _ d)
  have t : ∀ δ : GermExpressionBound g, exists_derivation_over_algebraic_extension δ⁻¹.1 * exists_derivation_over_algebraic_extension δ.1 = 1 := fun δ => by
    refine (Matrix.map_mul (f := Int.castRingHom ℚ)).symm.trans ?_
    rw [← Submonoid.coe_mul, inv_mul_cancel]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  refine ⟨h, ⟨h5.symm, Set.Subset.antisymm ?_ fun w hw => ⟨aeval_preserves_congruence h⁻¹ w, ((p2 w hw).2.2.2.2 δ⁻¹ h⁻¹
    (local_section_transform_1.D.lift_inverse abv_100 (one_mul 1) (mul_eq_one_comm.1 (t δ)) (t δ) h.mul_inv)).1, ?_⟩⟩, fun i j => ?_, abv_100⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact ((p2 w hw).2.2.2.2 δ h abv_100).1
  · change eventually_bounded_family_relation_of_mem_adjoin ℂ _ *ᵥ eventually_bounded_family_relation_of_mem_adjoin ℂ _ *ᵥ w = w
    rw [mulVec_mulVec, ← local_section_transform_1.D.adjoin_constants_mul, h.mul_inv, local_section_transform_1.D.base_change_one, one_mulVec]
  · rw [hM, add_sub_cancel_left]
    exact (dvd_mul_right _ _).mul_right _

end differential_continuity_condition.local_section_transform_1
