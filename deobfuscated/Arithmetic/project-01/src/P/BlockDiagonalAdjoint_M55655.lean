import P.BoundedDoubledCoordinates_M38260
set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition.G
open Matrix Complex Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility exists_integral_lift_of_integer RelatedMatrixImages)
open scoped Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

section gen
variable {n : Type} [Fintype n] [DecidableEq n]
omit [Fintype n] [DecidableEq n] in
theorem transpose_eq_of_positive_semidefinite {H : Matrix n n ℝ} (h : H.PosSemidef) : Hᵀ = H := by
  have := h.1
  rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
theorem trace_transpose_mul_pos_1 {P Q : Matrix n n ℝ} (hP : P.PosDef) (hQ : Q.PosDef) {y : Matrix n n ℝ} (h0 : y ≠ 0) :
    0 < (y * P * yᵀ * Q).trace := by
  have wed_100 : vec yᵀ ≠ 0 := by rwa [Ne, vec_eq_zero_iff, transpose_eq_zero]
  have h := (hQ.kronecker hP).dotProduct_mulVec_pos wed_100
  rw [kronecker_mulVec_vec, star_trivial, vec_dotProduct_vec, transpose_eq_of_positive_semidefinite hQ.posSemidef, transpose_transpose] at h
  simpa only [Matrix.mul_assoc] using h
def block_diagonal_adjoint (P Q : Matrix n n ℝ) : LinearMap.BilinForm ℝ (Matrix n n ℝ) :=
  LinearMap.mk₂ ℝ (fun y z => (y * P * zᵀ * Q).trace) (fun _ _ _ => by simp [add_mul])
    (fun _ _ _ => by simp) (fun _ _ _ => by simp [add_mul, mul_add]) (fun _ _ _ => by simp)
theorem block_diagonal_adjoint_apply_1 (P Q y z : Matrix n n ℝ) : block_diagonal_adjoint P Q y z = (y * P * zᵀ * Q).trace := rfl
omit [DecidableEq n] in
theorem trace_pairing_symmetric {P Q : Matrix n n ℝ} (hP : Pᵀ = P) (hQ : Qᵀ = Q) (y z : Matrix n n ℝ) :
    (y * P * zᵀ * Q).trace = (z * P * yᵀ * Q).trace := by
  rw [← trace_transpose]
  simp only [transpose_mul, hP, hQ, transpose_transpose]
  rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
theorem quadratic_form_of_cubic_endomorphism {V : Type} [AddCommGroup V] [Module ℝ V] (Q : LinearMap.BilinForm ℝ V) (φ : V → V) (M : ℝ)
    (hM : 0 < M) (uniform_bound_self_adjoint_integral_matrix : ∀ y z, Q (φ y) z = Q y (φ z)) (nn : ∀ y, 0 ≤ Q y y) (eventually_one_le_weighted_norm_sq : ∀ y, φ (φ (φ y)) = M • φ y) (y : V) :
    Q (φ y) (φ y) ≤ M * Q y y := by
  have h := nn (M • y - φ (φ y))
  have e1 := uniform_bound_self_adjoint_integral_matrix y (φ y)
  have e2 := uniform_bound_self_adjoint_integral_matrix (φ y) y
  have spe_100 := uniform_bound_self_adjoint_integral_matrix (φ y) (φ (φ y))
  rw [eventually_one_le_weighted_norm_sq] at spe_100
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at h spe_100
  rw [spe_100, e2, ← e1] at h
  by_contra hc
  nlinarith [mul_pos hM (sub_pos.2 (not_le.1 hc))]
theorem twice_abs_entry_le_diagonal_sum {P : Matrix n n ℝ} (h : P.PosSemidef) (i j : n) : 2 * |P i j| ≤ P i i + P j j := by
  have s : P j i = P i j := congrFun (congrFun (transpose_eq_of_positive_semidefinite h) i) j
  have a := h.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  have b := h.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  simp [mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub] at a b
  cases abs_cases (P i j) <;> linarith
theorem exists_trace_commutator_bound {H v : Matrix n n ℝ} {N : ℝ} (hH : H.PosDef) (hN : 0 < N) (hs : vᵀ * H = H * v)
    (wed_100 : v * v = N • v) : (∀ y, ((y * v - v * y) * H⁻¹ * (y * v - v * y)ᵀ * H).trace ≤ N ^ 2 * (y * H⁻¹ * yᵀ * H).trace) ∧
    ∀ b, has_normalized_inverse_data b H → has_normalized_inverse_data b H⁻¹ → has_normalized_inverse_data (Fintype.card n * (b * (N * b))) v := by
  have hd : IsUnit H.det := (isUnit_iff_isUnit_det _).1 hH.isUnit
  have ist_101 := mul_nonsing_inv H hd
  have ite_101 := nonsing_inv_mul H hd
  have hs' : v * H⁻¹ = H⁻¹ * vᵀ := by
    linear_combination (norm := noncomm_ring) H⁻¹ * vᵀ * ist_101 - ite_101 * v * H⁻¹ - H⁻¹ * hs * H⁻¹
  have hv' : ∀ z, v * (v * z) = N • (v * z) := fun z => by rw [← mul_assoc, wed_100, smul_mul_assoc]
  refine ⟨fun y => quadratic_form_of_cubic_endomorphism (block_diagonal_adjoint H⁻¹ H) (fun y => y * v - v * y) _ (by positivity) (fun y z => ?_) (fun y => ?_)
    (fun y => ?_) y, fun b h1 h2 => ?_⟩
  · simp only [map_sub, LinearMap.sub_apply, block_diagonal_adjoint_apply_1, transpose_mul]
    congr 1
    · rw [mul_assoc y, hs']; simp only [mul_assoc]
    · simp only [mul_assoc, hs]
      rw [trace_mul_comm]; simp only [mul_assoc]
  · by_cases h0 : y = 0
    · simp [h0]
    · exact (trace_transpose_mul_pos_1 hH.inv hH h0).le
  · simp only [mul_sub, sub_mul, mul_assoc, wed_100, hv', mul_smul_comm, smul_mul_assoc, smul_sub]
    module
  · have p1 : (H * v).PosSemidef := by
      have := (hH.posSemidef.conjTranspose_mul_mul_same v).smul (inv_pos.2 hN).le
      rwa [conjTranspose_eq_transpose_of_trivial, hs, mul_assoc, wed_100, mul_smul_comm, smul_smul,
        inv_mul_cancel₀ hN.ne', one_smul] at this
    have p2 : (N • H - H * v).PosSemidef := by
      have := (hH.posSemidef.conjTranspose_mul_mul_same (N • 1 - v)).smul (inv_pos.2 hN).le
      have e : (N • 1 - v)ᵀ * H * (N • 1 - v) = N • (N • H - H * v) := by
        simp only [transpose_sub, transpose_smul, transpose_one, sub_mul, hs, mul_sub, mul_assoc, wed_100, smul_mul_assoc,
          mul_smul_comm, one_mul, mul_one]
        module
      rwa [conjTranspose_eq_transpose_of_trivial, e, smul_smul, inv_mul_cancel₀ hN.ne', one_smul] at this
    have d : ∀ i, (H * v) i i ≤ N * b := fun i => by
      have := p2.diag_nonneg (i := i)
      have h3 := (le_abs_self _).trans (h1 i i)
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at this
      nlinarith
    have k : has_normalized_inverse_data (N * b) (H * v) := fun i j => by
      have := twice_abs_entry_le_diagonal_sum p1 i j
      rw [Real.norm_eq_abs]; linarith [d i, d j]
    have := normalized_inverse_data_mul_2 h2 k
    rwa [← mul_assoc H⁻¹, ite_101, one_mul] at this
end gen

theorem normalized_inverse_symplectic {B : ℝ} {x : upper_half_plane_relation g ℝ} (h : has_normalized_inverse_data B x) : has_normalized_inverse_data B (J (Fin g) ℝ * x) := by
  rintro (i | i) j
  · simpa [J, Matrix.mul_apply, one_apply] using h (.inr i) j
  · simpa [J, Matrix.mul_apply, one_apply] using h (.inl i) j
theorem normalized_inverse_mul_symplectic_1 {B : ℝ} {x : upper_half_plane_relation g ℝ} (h : has_normalized_inverse_data B x) : has_normalized_inverse_data B (x * J (Fin g) ℝ) := by
  rintro i (j | j)
  · simpa [J, Matrix.mul_apply, one_apply] using h i (.inr j)
  · simpa [J, Matrix.mul_apply, one_apply] using h i (.inl j)
theorem theta_summand_kronecker_formula (a : upper_half_plane_relation g ℝ) (h : a * a = -1) (z : HomogeneousDerivationPolynomial g ℝ) : lattice_theta_summand a z = (-a) ⊗ₖ aᵀ * z * (-a) ⊗ₖ aᵀ := by
  have k := cubic_relation_of_square_neg_one a h
  have e : is_term_add a * is_term_add a = (-a) ⊗ₖ aᵀ + (-a) ⊗ₖ aᵀ - 1 - 1 := ext_of_apply_eq_1 fun A => by
    simp only [linear_apply_sub, iterated_transform_add, mul_mem_of_gap_induction, ad_apply_eq_commutator, kronecker_apply_1, one_action_eq_self, transpose_transpose]
    linear_combination (norm := noncomm_ring) h * A + A * h
  have h_loc_19667 : (DomainScaleBound a a ^ 2 * (DomainScaleBound a a ^ 2 + 16) : Module.End ℝ (HomogeneousDerivationPolynomial g ℝ)) z = 24 • ((-a) ⊗ₖ aᵀ * z * (-a) ⊗ₖ aᵀ - z) := by
    simp only [Module.End.mul_apply, pow_two, LinearMap.add_apply, domain_scale_eq_ad_sub, Module.End.ofNat_apply]
    generalize is_term_add a = E at k e
    generalize (-a) ⊗ₖ aᵀ = T at e
    linear_combination (norm := noncomm_ring) E * k * z - 4 * k * z * E - 4 * E * z * k + z * E * k + 12 * e * z
      + 12 * z * e + 6 * e * z * E * E + 6 * (T + T - 1 - 1) * z * e
  rw [lattice_theta_summand, LinearMap.add_apply, LinearMap.smul_apply, h_loc_19667, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num

theorem matrix_polynomial_property : polynomial_filtration_of_coeff_norm_and_family := fun l1 _ g => ⟨1, le_rfl, fun τ hτ => by
  obtain ⟨h1, h2, h3, -⟩ := (l1 g).1 τ hτ
  have blo_104 := J_squared (Fin g) ℝ
  have hT := J_transpose (Fin g) ℝ
  unfold finite_type_of_open_fiber_point at h3
  unfold PlaceSpecialization at h2
  generalize complex_of_rooted_direction_system τ = a at *
  have e1 : (-a)ᵀ * J (Fin g) ℝ = J (Fin g) ℝ * a := by
    rw [transpose_neg]; linear_combination (norm := noncomm_ring) -h2
  have e2 : J (Fin g) ℝ * (-a)ᵀ = a * J (Fin g) ℝ := by
    rw [transpose_neg]
    linear_combination (norm := noncomm_ring) J (Fin g) ℝ * h2 * J (Fin g) ℝ - J (Fin g) ℝ * aᵀ * blo_104
      - blo_104 * a * J (Fin g) ℝ
  have spe_100 : J (Fin g) ℝ * a * (a * J (Fin g) ℝ) = 1 := by
    linear_combination (norm := noncomm_ring) J (Fin g) ℝ * h1 * J (Fin g) ℝ - blo_104
  have finite_prime_condition_of_max_valuation_diff : a * J (Fin g) ℝ * (J (Fin g) ℝ * a) = 1 := by
    linear_combination (norm := noncomm_ring) a * blo_104 * a - h1
  have integral_polynomial_hypothesis_of_aux_conditions : (a * J (Fin g) ℝ)ᵀ = a * J (Fin g) ℝ := by
    rw [transpose_mul, hT, ← e2, transpose_neg]; simp
  have hi : ((J (Fin g) ℝ * a) ⊗ₖ (a * J (Fin g) ℝ))⁻¹ = (a * J (Fin g) ℝ) ⊗ₖ (J (Fin g) ℝ * a) :=
    Matrix.inv_eq_right_inv (by rw [← mul_kronecker_mul, spe_100, finite_prime_condition_of_max_valuation_diff, one_kronecker_one])
  refine ⟨(J (Fin g) ℝ * a) ⊗ₖ (a * J (Fin g) ℝ), ?_, fun y z => ?_, fun B hB => ?_, fun A B => ?_⟩
  · have := h3.kronecker h3.inv
    rw [Matrix.inv_eq_right_inv (B := -(a * J (Fin g) ℝ)) (by rw [neg_mul_neg, spe_100])] at this
    convert this using 1
    ext p q; simp [kroneckerMap_apply]
  · rw [hi, theta_summand_kronecker_formula a h1, derivation_pairing, FiniteVariableFamily]
    conv_rhs => rw [← e2, mul_kronecker_mul, e2, ← e1, mul_kronecker_mul]
    simp only [transpose_mul, ← kroneckerMap_transpose, transpose_transpose, mul_assoc]
  · rw [hi, pow_two]
    exact ⟨normalized_inverse_data_kronecker (normalized_inverse_symplectic hB) (normalized_inverse_mul_symplectic_1 hB), normalized_inverse_data_kronecker (normalized_inverse_mul_symplectic_1 hB) (normalized_inverse_symplectic hB)⟩
  · have : ∀ A B : upper_half_plane_relation g ℝ, valuation_nat_eq_one_of_comap_eq A ⬝ᵥ valuation_nat_eq_one_of_comap_eq B = (Aᵀ * B).trace := fun A B => by
      simp only [valuation_nat_eq_one_of_comap_eq, dotProduct, trace, diag_apply, Matrix.mul_apply, transpose_apply, Fintype.sum_prod_type]
      exact Finset.sum_comm
    change valuation_nat_eq_one_of_comap_eq A ⬝ᵥ valuation_nat_eq_one_of_comap_eq (cont_diff_at_complex_linear_apply _ B) = _
    rw [this, kronecker_apply_1, integral_polynomial_hypothesis_of_aux_conditions]; simp only [mul_assoc]⟩

theorem to_real_mem_lie {𝔩 : Lie g} {A : upper_half_plane_relation g ℚ} (h : A ∈ 𝔩) : toR A ∈ derivation_residue_set 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩
theorem derivation_residue_set_mono_1 {𝔩 𝔪 : Lie g} (h : 𝔩 ≤ 𝔪) : derivation_residue_set 𝔩 ≤ derivation_residue_set 𝔪 := Submodule.span_mono (Set.image_mono h)
theorem specialization_of_mem_residue (exists_affine_fourth_power_repr : exponential_coordinate_list) {𝔩 : Lie g} (h : upper_half_plane_condition_1 𝔩) {Y : upper_half_plane_relation g ℝ} (hY : Y ∈ derivation_residue_set 𝔩) : PlaceSpecialization Y := by
  obtain ⟨𝔰, a, b⟩ := (exists_affine_fourth_power_repr g).2.1
  exact (b Y).1 (derivation_residue_set_mono_1 (fun A hA => (a A).2 (h A hA)) hY)
theorem germ_value_mul (x y : upper_half_plane_relation g ℤ) : exists_derivation_over_algebraic_extension (x * y) = exists_derivation_over_algebraic_extension x * exists_derivation_over_algebraic_extension y := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem to_real_mul (x y : upper_half_plane_relation g ℚ) : toR (x * y) = toR x * toR y := Matrix.map_mul (f := Rat.castHom ℝ)
theorem to_real_sub (x y : upper_half_plane_relation g ℚ) : toR (x - y) = toR x - toR y := by ext; simp [toR]
theorem intertwine_conj_iff {α : GermExpressionBound g} {𝔩 h_arg_6425 : Lie g} (h : RationalAndLocalMatrixData (exists_derivation_over_algebraic_extension α.1) 𝔩 h_arg_6425) (A : upper_half_plane_relation g ℚ) : A ∈ 𝔩 ↔ period_relation_action ℚ α A ∈ h_arg_6425 := by
  rw [h A, show (exists_derivation_over_algebraic_extension α.1)⁻¹ = integral_matrix_over_ring ℚ α⁻¹ from integral_matrix_inv α]; rfl
theorem trace_period_relation_action {R : Type} [CommRing R] (α : GermExpressionBound g) (x : upper_half_plane_relation g R) : (period_relation_action R α x).trace = x.trace := by
  rw [period_relation_action, trace_mul_comm, ← mul_assoc, integral_matrix_inv_mul, one_mul]

theorem polynomial_specialization_condition_holds_10 : polynomial_elimination_of_filtration := fun l1 _ exists_affine_fourth_power_repr count_le_succ_height_mul_pi _ t2 g => by
  obtain ⟨-, -, t2⟩ := t2 g
  refine ⟨Fintype.card (power_series_order_ideal g × power_series_order_ideal g) + 1, le_add_of_nonneg_left (Nat.cast_nonneg _), fun 𝔩 τ N v hn hp => ?_⟩
  obtain ⟨H, hH, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := t2 τ hn.1
  obtain ⟨a1, -, -, -, -, iterate_ack_le_higher_ack⟩ := count_le_succ_height_mul_pi g 𝔩 τ hn
  obtain ⟨evr_100, blm_100, def_100, par_102⟩ := iterate_ack_le_higher_ack N v hp
  change ∀ Y, cont_diff_at_complex_linear_apply (etale_solution_span_pow v) Y ∈ _ at evr_100
  change ∀ Y ∈ _, cont_diff_at_complex_linear_apply (etale_solution_span_pow v) Y = _ at blm_100
  change ∀ Y Z, (cont_diff_at_complex_linear_apply (etale_solution_span_pow v) Y * Z).trace = (Y * cont_diff_at_complex_linear_apply (etale_solution_span_pow v) Z).trace at def_100
  change ∀ Y, cont_diff_at_complex_linear_apply (etale_solution_span_pow v) _ = _ * cont_diff_at_complex_linear_apply (etale_solution_span_pow v) Y - cont_diff_at_complex_linear_apply (etale_solution_span_pow v) Y * _ at par_102
  change ∀ A B, valuation_nat_eq_one_of_comap_eq A ⬝ᵥ H *ᵥ valuation_nat_eq_one_of_comap_eq B = _ at eva_104
  have hN : (0 : ℝ) < N := by exact_mod_cast hp.1
  have wed_100 : etale_solution_span_pow v * etale_solution_span_pow v = (N : ℝ) • etale_solution_span_pow v := ext_of_apply_eq_1 fun Y => by rw [mul_mem_of_gap_induction, eval_homogeneous_smul, blm_100 _ (evr_100 Y)]
  have blo_104 := J_squared (Fin g) ℝ
  have k : ∀ Y ∈ derivation_residue_set 𝔩, ∀ B, valuation_nat_eq_one_of_comap_eq Y ⬝ᵥ H *ᵥ valuation_nat_eq_one_of_comap_eq B = (complex_of_rooted_direction_system τ * Y * complex_of_rooted_direction_system τ * B).trace := fun Y hY B => by
    have s : Yᵀ * J (Fin g) ℝ = -(J (Fin g) ℝ * Y) := eq_neg_of_add_eq_zero_left (specialization_of_mem_residue exists_affine_fourth_power_repr hn.2.1 hY)
    have e : J (Fin g) ℝ * (-(J (Fin g) ℝ * Y) * complex_of_rooted_direction_system τ * B * complex_of_rooted_direction_system τ) = Y * complex_of_rooted_direction_system τ * B * complex_of_rooted_direction_system τ := by
      linear_combination (norm := noncomm_ring) -(blo_104 * Y * complex_of_rooted_direction_system τ * B * complex_of_rooted_direction_system τ)
    rw [eva_104, s, trace_mul_comm, e, trace_mul_comm]
    simp only [mul_assoc]
  have s1 : (etale_solution_span_pow v)ᵀ * H * etale_solution_span_pow v = (N : ℝ) • ((etale_solution_span_pow v)ᵀ * H) := by
    refine Matrix.ext_iff_mulVec.2 fun y => dotProduct_eq _ _ fun x => ?_
    have e1 := k _ (evr_100 (bounded_doubled_coordinates x)) (bounded_doubled_coordinates y)
    have e2 := k _ (evr_100 (bounded_doubled_coordinates x)) (cont_diff_at_complex_linear_apply (etale_solution_span_pow v) (bounded_doubled_coordinates y))
    rw [← def_100, blm_100 _ (a1 _ (evr_100 (bounded_doubled_coordinates x))), smul_mul_assoc, trace_smul, ← e1] at e2
    change (etale_solution_span_pow v *ᵥ x) ⬝ᵥ H *ᵥ (etale_solution_span_pow v *ᵥ y) = _ • ((etale_solution_span_pow v *ᵥ x) ⬝ᵥ H *ᵥ y) at e2
    rw [smul_mulVec, smul_dotProduct]
    simp only [← mulVec_mulVec, mulVec_transpose, ← dotProduct_mulVec]
    rw [dotProduct_comm, e2, dotProduct_comm]
  have hs : (etale_solution_span_pow v)ᵀ * H = H * etale_solution_span_pow v := by
    have := congrArg transpose s1
    simp only [transpose_mul, transpose_smul, transpose_transpose, transpose_eq_of_positive_semidefinite hH.posSemidef, ← mul_assoc] at this
    exact smul_right_injective _ hN.ne' (s1.symm.trans this)
  obtain ⟨f1, f2⟩ := exists_trace_commutator_bound hH hN hs wed_100
  refine ⟨ext_of_apply_eq_1 fun Y => ?_, fun y => ?_, fun B hB h => ?_, fun x hx => ((exists_affine_fourth_power_repr g).2.2.1 𝔩 x).2 fun A hA => ?_,
    fun α h_arg_6425 hc => ⟨hp.1, fun A => ?_⟩⟩
  · simp only [domain_scale_eq_ad_sub, linear_apply_sub, mul_mem_of_gap_induction, ad_apply_eq_commutator, linear_apply_zero, par_102, sub_self]
  · rw [bracket_quadratic_form_le, bracket_quadratic_form_le]
    have : 0 ≤ (y * H⁻¹ * yᵀ * H).trace := by
      by_cases h0 : y = 0
      · simp [h0]
      · exact (trace_transpose_mul_pos_1 hH.inv hH h0).le
    nlinarith [f1 y, mul_nonneg (sq_nonneg (N : ℝ)) this]
  · refine normalized_inverse_mono (normalized_inverse_cast_iff.1 (f2 _ (definable_formula_exists_arrays B h).1 (definable_formula_exists_arrays B h).2)) ?_
    have : 0 ≤ N * B ^ 4 := by positivity
    nlinarith
  · have e := congrArg (fun z => cont_diff_at_complex_linear_apply z (toR A)) hx
    simp only [domain_scale_eq_ad_sub, linear_apply_sub, mul_mem_of_gap_induction, ad_apply_eq_commutator, linear_apply_zero, blm_100 _ (to_real_mem_lie hA), mul_smul_comm, smul_mul_assoc,
      ← smul_sub, sub_eq_zero] at e
    exact ((derivation_residue_set 𝔩).smul_mem_iff hN.ne').1 (e ▸ evr_100 _)
  · obtain ⟨c1, c2⟩ := hp.2 (cont_diff_at_complex_linear_apply (germ_derivation_polynomial α⁻¹) A)
    have e : ∀ (β : GermExpressionBound g) X, exists_derivation_over_algebraic_extension (cont_diff_at_complex_linear_apply (germ_derivation_polynomial β) X) = period_relation_action ℚ β (exists_derivation_over_algebraic_extension X) := fun β X => by
      rw [derivation_action_eq_conjugation, germ_value_mul, germ_value_mul]; rfl
    rw [mul_mem_of_gap_induction, mul_mem_of_gap_induction, e]
    refine ⟨(intertwine_conj_iff hc _).1 c1, fun Y hY => ?_⟩
    have := c2 (period_relation_action ℚ α⁻¹ Y) ((intertwine_conj_iff hc _).2 (by rwa [period_action_inv_cancel]))
    rw [← trace_period_relation_action α, period_relation_action_mul_1, period_action_sub, period_action_inv_cancel, e] at this
    rw [← this]
    congr 3
    conv_lhs => rw [← period_action_inv_cancel α (exists_derivation_over_algebraic_extension A)]
    simp only [period_relation_action, mul_smul_comm, smul_mul_assoc]

end SiegelGeometry.weighted_degree_sequence_condition.G
