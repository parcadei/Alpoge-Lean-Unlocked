import P.AdjointOrbitApproximation_M31225
import P.ExistsQuarticThetaRelation_M07759
import P.ValuationComparisonOfLinearForms_M96277

set_option autoImplicit false
noncomputable section
namespace differentiable_function_integral_estimate.ProjectiveVarieties_1
open Matrix Complex MvPolynomial Filter Topology
open SiegelGeometry is_admissible_matrix SiegelGeometry.finite_place_chordal_distance_properties.T
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def inv_smul_labelled_row_array {m n : Type} (A : Matrix m n ℝ) : Prop := ∃ B : Matrix m n ℤ, B.map (Int.cast : ℤ → ℝ) = A
section
variable {m n o : Type} {A B : Matrix m n ℝ}
theorem inv_smul_labelled_row_array.add (h : inv_smul_labelled_row_array A) (h' : inv_smul_labelled_row_array B) : inv_smul_labelled_row_array (A + B) :=
  let ⟨a, e⟩ := h; let ⟨b, e'⟩ := h'; ⟨a + b, by rw [← e, ← e']; ext; simp⟩
theorem inv_smul_labelled_row_array.smul (h : inv_smul_labelled_row_array A) (k : ℤ) : inv_smul_labelled_row_array ((k : ℝ) • A) := let ⟨a, e⟩ := h; ⟨k • a, by rw [← e]; ext; simp⟩
theorem inv_smul_labelled_row_array.mul [Fintype n] {C : Matrix n o ℝ} (h : inv_smul_labelled_row_array A) (h' : inv_smul_labelled_row_array C) : inv_smul_labelled_row_array (A * C) :=
  let ⟨a, e⟩ := h; let ⟨b, e'⟩ := h'; ⟨a * b, by rw [← e, ← e']; exact Matrix.map_mul (f := Int.castRingHom ℝ)⟩
theorem inv_smul_labelled_row_array.trdeg_of_independent_coordinate_polynomials (h : inv_smul_labelled_row_array A) : inv_smul_labelled_row_array Aᵀ := let ⟨a, e⟩ := h; ⟨aᵀ, e ▸ rfl⟩
theorem inv_smul_labelled_row_array.pol_100 {ι : Type} [Fintype ι] (k : ι → ℤ) (C : ι → Matrix m n ℤ) :
    inv_smul_labelled_row_array (∑ i, (k i : ℝ) • (C i).map (Int.cast : ℤ → ℝ)) := ⟨∑ i, k i • C i, by ext; simp [Matrix.sum_apply]⟩
theorem inv_smul_labelled_row_array.bilinear_operation_bound {a b : is_projective_tensor_power g r ℝ} (h : inv_smul_labelled_row_array a) (h' : inv_smul_labelled_row_array b) : inv_smul_labelled_row_array (bilinear_operation_bound a b) := by
  have j : inv_smul_labelled_row_array (J (Fin g) ℝ) := ⟨_, Matrix.map_J _ (Int.castRingHom ℝ)⟩
  simpa [is_admissible_matrix.bilinear_operation_bound, sub_eq_add_neg] using ((h'.trdeg_of_independent_coordinate_polynomials.mul j).mul h).add (((h.trdeg_of_independent_coordinate_polynomials.mul j).mul h').smul (-1))
end

def witt_coordinate_bound (q Y : ℕ) (T : WittCoordinateLift (g + r)) : Prop := T ∈ theta_coordinate_value_pow_four_transform g r ∧ (∃ t : upper_half_plane_relation g ℤ, PlaceSpecialization t ∧ finite_place_chordal_distance_properties.ComplexVectorPairData ⊤ t (local_component_lifting T) ∧
  |(t * t).trace| ≤ Y) ∧ inv_smul_labelled_row_array ((q : ℝ) • elliptic_quotient_parameter T) ∧ ∃ s, is_semisimple_ad_of_commuting T = exists_nonzero_twisted_power_sum s ∧ inv_smul_labelled_row_array ((q : ℝ) • s)

theorem exists_pow_ex_eq_ex {N : ℕ} {z : ℂ} (n : ℤ) (h : N * z = n) : ex z ^ N = 1 := by
  rw [ex, ← exp_nat_mul, mul_left_comm, h, mul_comm, exp_int_mul_two_pi_mul_I]

theorem complex_transform_eq_cast (τ : WittCoordinateLift g) : is_admissible_matrix.complex_series_value τ = finite_place_chordal_distance_properties.complex_series_value τ := funext fun y => by unfold is_admissible_matrix.complex_series_value finite_place_chordal_distance_properties.complex_series_value; rfl

variable (f : finite_place_chordal_distance_properties.Frame)
include f

theorem witt_coordinate_bound.arithmeticAction_1 (exists_square_decomposition_of_quartic : matrix_translation_half_bound) (exi_119 : exists_action_period_matrix_bound) {q Y : ℕ} {T : WittCoordinateLift (g + r)} (h : witt_coordinate_bound q Y T) {γ : GermExpressionBound (g + r)} (i : laurent_series_compatible γ) :
    witt_coordinate_bound (2 * q) Y (arithmeticAction_1 γ.1 T) := by
  obtain ⟨hT, ⟨t, t1, t2, matrix_submodule_bound_combined⟩, wed_100, s, s1, s2⟩ := h
  obtain ⟨-, γ₀, b, c, -, e⟩ := (exists_square_decomposition_of_quartic g r).2.2.1 γ i
  obtain ⟨a1, a2, a3, le_one_sub_inv_mul⟩ := exists_lift_of_arithmetic_action f exi_119 (symmetric_of_level_decomposition exists_square_decomposition_of_quartic i e) e hT
  have analytic_action_of_algebraic_data : inv_smul_labelled_row_array (exists_positive_trace_ratio (b.map Int.cast)) := ⟨b, by ext; simp [exists_positive_trace_ratio]⟩
  have mixed_monomial_coordinate := (show inv_smul_labelled_row_array (real_matrix_of_int γ₀.1) from ⟨_, rfl⟩).mul wed_100
  refine ⟨a1, ⟨γ₀.1 * t * γ₀⁻¹.1, real_specialization_iff_int.1 (by rw [real_matrix_of_int_mul_3, real_matrix_of_int_mul_3]; exact place_specialization_mul_1 γ₀ (real_specialization_iff_int.2 t1)),
    a2 ▸ complex_pair_conjugate f.hL2 (γ := γ₀) (h_arg_6425 := ⊤) (fun _ => Iff.rfl) hT.2 t2, ?_⟩, ?_,
    s + (exists_positive_trace_ratio ((2 : ℚ)⁻¹ • c.map Int.cast) + (2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio (b.map Int.cast)) (real_matrix_of_int γ₀.1 * elliptic_quotient_parameter T)),
    le_one_sub_inv_mul.trans (by rw [s1]; exact (Matrix.map_add _ ofReal_add _ _).symm), ?_⟩
  · rwa [mul_assoc, ← mul_assoc γ₀⁻¹.1, ← mul_assoc γ₀⁻¹.1, inverse_product_iterate_bound, one_mul, ← mul_assoc, trace_mul_comm,
      ← mul_assoc, ← mul_assoc, inverse_product_iterate_bound, one_mul]
  · convert (mixed_monomial_coordinate.add (analytic_action_of_algebraic_data.smul q)).smul 2 using 1
    rw [a3, Matrix.mul_smul]
    push_cast
    module
  · convert (s2.smul 2).add (((show inv_smul_labelled_row_array _ from ⟨c, rfl⟩).smul q).add (analytic_action_of_algebraic_data.bilinear_operation_bound mixed_monomial_coordinate)) using 1
    generalize exists_positive_trace_ratio (b.map Int.cast) = y
    ext
    simp [exists_positive_trace_ratio, bilinear_operation_bound]
    ring

theorem witt_coordinate_bound.auxiliary_quartic_bounds (evr_100 : vector_submodule_of_matrix) {M q R : ℕ} (G : PolynomialMatrix_4.Num_100 g (M * q) R) (H : PolynomialMatrix_4.theta_frame_condition_2 g (M * q) R) {T : WittCoordinateLift (g + r)}
    (h : witt_coordinate_bound q R T) : ∃ (k : finite_place_chordal_distance_properties.Equ_100) (s : ℂ), (FiniteDimensional ℚ k ∧ Module.finrank ℚ k ≤ PolynomialMatrix_4.E 9 R) ∧ s ≠ 0 ∧
      ∀ i, s * is_admissible_matrix.co M T i ∈ k ∧ IsIntegral ℤ (s * is_admissible_matrix.co M T i) ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ (s * is_admissible_matrix.co M T i)‖ ≤ Real.exp (PolynomialMatrix_4.E 17 R) := by
  obtain ⟨hT, ⟨t, t1, t2, matrix_submodule_bound_combined⟩, ⟨v, wed_100⟩, S, s1, S', s2⟩ := h
  obtain ⟨k, ist_101, ite_101, -, s, s0, hs⟩ := exists_generated_field_of_trace_bound f G H hT.2 t1 t2 matrix_submodule_bound_combined
  refine ⟨k, s, ⟨ist_101.2.1, ite_101⟩, s0, fun i => ?_⟩
  have hM := G.field_tower_polynomial_criterion.1
  have M0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (mul_ne_zero_iff.1 hM.ne').1
  have q0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (mul_ne_zero_iff.1 hM.ne').2
  have d1 := finite_place_chordal_distance_properties.complex_matrix_reduction_consequences.finite_index_identity_1 f.coefficient_norm_4 f.absolute_value_compatibility_15 (finite_place_chordal_distance_properties.complex_matrix_reduction_consequences.hD1 f.coefficient_norm_4)
  obtain ⟨m, hm⟩ : ∃ m : Fin r → ℤ, ∀ j, is_admissible_matrix.exi_110 i.1 j = m j :=
    ⟨fun j => i.1.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then 1 else 0, fun j => by cases i.1 <;> simp [is_admissible_matrix.exi_110]⟩
  obtain ⟨c, ζ, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := shift d1 hM hT.2 fun a => (i.2 a : ℕ) * q + M * (v *ᵥ m) a
  have e1 : (elliptic_quotient_parameter T *ᵥ fun j => (is_admissible_matrix.exi_110 i.1 j : ℝ)) = fun a => ((v *ᵥ m) a : ℝ) / q := funext fun a => by
    have : ∀ j, (v a j : ℝ) = q * elliptic_quotient_parameter T a j := fun j => congrFun (congrFun wed_100 a) j
    rw [eq_div_iff q0]
    simp only [mulVec, dotProduct, hm, Int.cast_sum, Int.cast_mul, this, Finset.sum_mul, Rat.cast_intCast]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : is_admissible_matrix.complex_series_value (local_component_lifting T) ((fun a => ((i.2 a : ℕ) : ℝ) / M) + fun a => ((v *ᵥ m) a : ℝ) / q) =
      ζ * number_field_evaluation_estimate (M * q) (local_component_lifting T) c := by
    refine Eq.trans ?_ ((((d1 g).2 _ hT.2).2 _).trans determinant_product_equations_of_fintype)
    rw [complex_transform_eq_cast]
    refine congrArg (finite_place_chordal_distance_properties.complex_series_value (local_component_lifting T)) (funext fun a => ?_)
    rw [Pi.add_apply]
    generalize (v *ᵥ m) a = y
    push_cast
    field_simp
  obtain ⟨ξ, x1, deformed_anticommutator⟩ : ∃ ξ : ℂ, ξ ^ (8 * (M * q) ^ 2) = 1 ∧ is_admissible_matrix.co M T i = ξ * number_field_evaluation_estimate (M * q) (local_component_lifting T) c := by
    rw [(((evr_100 g r).1 T hT).2.2.2 M i).1, e1, exi_113, is_admissible_matrix.weight_lt_of_boundary_bound, e2]
    refine ⟨_, ?_, (mul_right_comm _ _ _).trans (mul_assoc _ _ _).symm⟩
    rw [mul_pow, mul_pow, map_zeta_ratio_inv_action, exists_pow_ex_eq_ex (-(4 * (M * q) * ((fun a => ((i.2 a : ℕ) : ℤ)) ⬝ᵥ J (Fin g) ℤ *ᵥ v *ᵥ m))),
      exists_pow_ex_eq_ex (4 * M ^ 2 * q * (m ⬝ᵥ S' *ᵥ m)), one_mul, one_mul]
    · have : ∀ a b, (S' a b : ℂ) = q * is_semisimple_ad_of_commuting T a b := fun a b => by
        have h : (S' a b : ℝ) = q * S a b := congrFun (congrFun s2 a) b
        rw [s1]
        exact (show (S' a b : ℂ) = q * (S a b : ℝ) by exact_mod_cast h)
      have spe_100 : ((m ⬝ᵥ S' *ᵥ m : ℤ) : ℂ) = q * ((fun j => (is_admissible_matrix.exi_110 i.1 j : ℂ)) ⬝ᵥ is_semisimple_ad_of_commuting T *ᵥ fun j => (is_admissible_matrix.exi_110 i.1 j : ℂ)) := by
        simp only [mulVec, dotProduct, hm, Int.cast_sum, Int.cast_mul, this, Finset.mul_sum, Rat.cast_intCast]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [Int.cast_mul, spe_100]
      push_cast
      ring
    · generalize v *ᵥ m = y
      rw [show ((fun a => ((i.2 a : ℕ) : ℝ) / M) ⬝ᵥ J (Fin g) ℝ *ᵥ fun a => (y a : ℝ) / q) =
        ((fun a => ((i.2 a : ℕ) : ℤ)) ⬝ᵥ J (Fin g) ℤ *ᵥ y : ℤ) / (M * q) by
        rw [← Matrix.map_J _ (Int.castRingHom ℝ)]
        simp only [mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by simp; ring]
      have FreeGradedGenerators : (M : ℂ) ≠ 0 := by exact_mod_cast M0
      have bracket_quadratic_form_le : (q : ℂ) ≠ 0 := by exact_mod_cast q0
      generalize ((fun a => ((i.2 a : ℕ) : ℤ)) ⬝ᵥ J (Fin g) ℤ *ᵥ y) = Z
      push_cast
      field_simp
      try ring
  have p : 0 < 8 * (M * q) ^ 2 := by positivity
  rw [deformed_anticommutator, mul_left_comm]
  refine ⟨mul_mem (finite_place_chordal_distance_properties.root_eq_zero_or_mem hM ist_101.2.2.1 x1) (hs c).1, (IsIntegral.of_pow p (x1 ▸ isIntegral_one)).mul (hs c).2.1,
    fun σ => ?_⟩
  rw [map_mul, norm_mul, norm_eq_one_of_pow_eq_one (show σ ξ ^ _ = 1 by rw [← map_pow, x1, map_one]) p.ne', one_mul]
  exact (hs c).2.2 σ

theorem estimate_of_small_range_sequence (l : ComplexMatrixIdentities) {𝔩 h_arg_6425 : Lie (g + r)} {b : is_projective_tensor_power g r ℚ} {c : IteratedIdealBounds r ℚ} (hc : c.IsSymm) (exists_alg_equiv_of_fixed_values : RationalAndLocalMatrixData (rel_index_bound_and_finite_cover 1 b c) h_arg_6425 𝔩)
    (w : quotient_curve_label g r ∈ h_arg_6425) {T₀} (h : is_admissible_matrix.SmallRangeSequence 𝔩 T₀) : (∀ S ∈ ana_101 h_arg_6425, S.IsSymm) ∧ (∀ T, is_admissible_matrix.SmallRangeSequence 𝔩 T → ∃ τ v s, s.IsSymm ∧
      (SiegelGeometry.SmallRangeSequence (ad_sq_sub_two_i_smul_ad_eq_zero h_arg_6425) τ ∧ v ∈ extend_matrix_subspace ℝ (analytic_composition_bound h_arg_6425) ∧ s ∈ extend_matrix_subspace ℂ (ana_101 h_arg_6425)) ∧
      T = field_range_le_of_ratios_generate τ (v + exists_positive_trace_ratio b) (s + exists_nonzero_twisted_power_sum (exists_positive_trace_ratio c + (2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio b) v))) ∧ ∀ τ v s, s.IsSymm →
      SiegelGeometry.SmallRangeSequence (ad_sq_sub_two_i_smul_ad_eq_zero h_arg_6425) τ ∧ v ∈ extend_matrix_subspace ℝ (analytic_composition_bound h_arg_6425) ∧ s ∈ extend_matrix_subspace ℂ (ana_101 h_arg_6425) →
      is_admissible_matrix.SmallRangeSequence 𝔩 (field_range_le_of_ratios_generate τ (v + exists_positive_trace_ratio b) (s + exists_nonzero_twisted_power_sum (exists_positive_trace_ratio c + (2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio b) v))) := by
  have exists_coordinate_slice_degree_lt_three : map_matrix_projector_formulas (rel_index_bound_and_finite_cover 1 b c) := (((l.group_field_condition g r).1 ℚ).1 _).2 ⟨1, one_mem _, b, c, hc, rfl⟩
  have u := SymplecticGroup.symplectic_det exists_coordinate_slice_degree_lt_three.1
  have e : ∀ τ ∈ exi_130 g, ∀ v s, s.IsSymm → upper_half_plane_action (rel_index_bound_and_finite_cover 1 b c) (field_range_le_of_ratios_generate τ v s) =
      field_range_le_of_ratios_generate τ (v + exists_positive_trace_ratio b) (s + exists_nonzero_twisted_power_sum (exists_positive_trace_ratio c + (2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio b) v)) := fun τ h v s hs => by
    rw [((l.continuous_group_condition g r).2.1 τ h v s hs).2.2.2.2 1 (one_mem _) b c hc, ((f.hL2 g).2.2.1 τ).1,
      show toR (1 : upper_half_plane_relation g ℚ) = 1 from Matrix.map_one _ (by simp) (by simp), Matrix.one_mul]
  generalize rel_index_bound_and_finite_cover 1 b c = α at *
  have pq' := (l.analytic_matrix_condition_3 g r α exists_coordinate_slice_degree_lt_three).1
  have k := fun T (h : is_admissible_matrix.SmallRangeSequence 𝔩 T) => (((l.analytic_matrix_condition_3 g r _ pq').2.2.2 𝔩 h_arg_6425 fun A => by
    rw [exists_alg_equiv_of_fixed_values, nonsing_inv_nonsing_inv _ u, ← mul_assoc, mul_nonsing_inv_cancel_left _ _ u,
      mul_nonsing_inv_cancel_right _ _ u]).2.2 T h.1).2.1 h
  obtain ⟨exi_200, -, eq, -⟩ := (l.analytic_continuity_19 g r _ h.1).2.2.1 h_arg_6425 (k _ h).2.1 (h_arg_6425.le_normalizer w)
  have mul_106 := fun T (h : T ∈ theta_coordinate_value_pow_four_transform g r) => ((l.analytic_continuity_19 g r T h).2.1 _ _ _ exi_200).1
  simp only [← eq w] at mul_106
  refine ⟨exi_200.2.1, fun T hT => ?_, fun τ v s hs a => ?_⟩
  · have m := (k T hT).1
    obtain ⟨a1, a2, -⟩ := (l.continuous_group_condition g r).1 _ m
    refine ⟨_, _, _, a2, (mul_106 _ m).1 (k T hT), ?_⟩
    rw [← e (local_component_lifting (upper_half_plane_action α⁻¹ T)) m.2 _ _ a2, a1,
      ← ((l.analytic_matrix_condition_20 g r T hT.1).2.2.2 _ pq').2.2 α exists_coordinate_slice_degree_lt_three, mul_nonsing_inv _ u, ((f.hL2 _).2.2.1 T).1]
  · obtain ⟨m, a1, a2, a3, -⟩ := (l.continuous_group_condition g r).2.1 τ a.1.1 v s hs
    exact e τ a.1.1 v s hs ▸ (((l.analytic_matrix_condition_3 g r α exists_coordinate_slice_degree_lt_three).2.2.2 _ _ exists_alg_equiv_of_fixed_values).2.2 _ m).2.1 ((mul_106 _ m).2 (by rwa [a1, a2, a3]))

end differentiable_function_integral_estimate.ProjectiveVarieties_1
