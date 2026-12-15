import Mathlib
import P.IntegralLieBracketBasis_M30578
import P.DiscriminantErrorAbsorption_M51529
import P.WeierstrassEvaluationMatrixConditionHo_M51009
import P.EventuallySiegelFamilyEstimate_M06559
import P.DerivEqSubBaseValue_M40863
import P.DetDenNeZero_M11879
import P.IsAlgebraicOfAdjoinEqTop_M05613

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.G.WeierstrassCoordinates_2

open WeierstrassCurve.Affine residue_matrix_condition_6.WeierstrassPolynomials_1.U

noncomputable section

theorem exists_scale_for_eventual_cubic_difference (τ : ℂ) (hτ : τ ∈ matrix_point_compatibility) (l : ℂ) (hlo_200 : l ≠ 0) (level_ne_one : l ≠ 1)
    (hjl : (residue_matrix_condition_6.MarkedLabel l).c₄ ^ 3 / (residue_matrix_condition_6.MarkedLabel l).Δ = complex_differential_factor τ) :
    ∃ (s : ℂ) (hs : s ≠ 0), residue_matrix_condition_6.WeierstrassPolynomials_1.eventually_cubic_difference_relation (scale_period_pair (IntegralLieBracketBasis τ hτ) s hs) (residue_matrix_condition_6.exists_adjoin_generator_smul_sq l) = residue_matrix_condition_6.f l := by
  obtain ⟨h_loc_19327, -, h_arg_5478⟩ := residue_matrix_condition_6.WeierstrassPolynomials_1.weierstrass_zeta_criterion l hlo_200 level_ne_one
  obtain ⟨hJ1, hJ2, complex_real_data⟩ := EllipticFunctionArithmetic.J.elliptic_derivative_bound_1.2.1
  have h_loc_5157 : EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity (IntegralLieBracketBasis τ hτ) = EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity h_loc_19327 := by
    rw [hJ2 h_loc_19327 l h_arg_5478, hjl, hJ1 (IntegralLieBracketBasis τ hτ) (by show 0 < (τ / 1).im; simpa using (show 0 < τ.im from hτ))]
    show complex_differential_factor (τ / 1) = complex_differential_factor τ
    rw [div_one]
  obtain ⟨s, hs, hsL⟩ := complex_real_data _ _ h_loc_5157
  refine ⟨s, hs, ?_⟩
  have h_loc_22181 : (scale_period_pair (IntegralLieBracketBasis τ hτ) s hs).lattice = h_loc_19327.lattice := by
    ext z
    rw [mem_scaled_lattice_iff_inv_mul_mem_1]
    constructor
    · intro h
      have : z ∈ (h_loc_19327.lattice : Set ℂ) := by
        rw [hsL]
        exact ⟨s⁻¹ * z, h, mul_inv_cancel_left₀ hs z⟩
      exact this
    · intro h
      have h' : z ∈ (h_loc_19327.lattice : Set ℂ) := h
      rw [hsL] at h'
      obtain ⟨y, hy, rfl⟩ := h'
      show s⁻¹ * (s * y) ∈ (IntegralLieBracketBasis τ hτ).lattice
      rwa [inv_mul_cancel_left₀ hs]
  obtain ⟨e2, spe_100⟩ := value_eq_of_range_eq _ h_loc_19327 h_loc_22181
  unfold residue_matrix_condition_6.WeierstrassPolynomials_1.eventually_cubic_difference_relation
  rw [e2, spe_100]
  exact h_arg_5478

theorem quadratic_root_height_bound (A : ℝ) (B : ℕ) (hA : 1 ≤ A) (hU : residue_matrix_condition_6.witt_lift_weierstrass_height_condition A B)
    (fixed_subfield : IntermediateField ℚ ℂ) (hF0 : FiniteDimensional ℚ fixed_subfield) (h_lt_532 : ℂ) (b c : ℤ) (h_le_4907 : h_lt_532 ∈ matrix_point_compatibility)
    (hq : h_lt_532 ^ 2 + (b : ℂ) * h_lt_532 + (c : ℂ) = 0) (hj0 : complex_differential_factor h_lt_532 ∈ fixed_subfield) (r : ℂ) (h_arg_7994 : r ∈ fixed_subfield)
    (rea_104 : r ^ 2 = ((b ^ 2 - 4 * c : ℤ) : ℂ)) :
    ∃ d1 N : ℕ, d1 ≤ 6 * Module.finrank ℚ fixed_subfield ∧ 1 ≤ N ∧ (N : ℤ) ≤ |b ^ 2 - 4 * c| ∧
      |b ^ 2 - 4 * c| ≤ 4 * (N : ℤ) ∧
      (N ≤ residue_matrix_condition_6.is_admissible_complex_vector A B d1 ^ residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero ∨
        Real.log ‖complex_differential_factor h_lt_532‖ ≤ (d1 : ℝ) * ((residue_matrix_condition_6.is_admissible_complex_vector A B d1 : ℝ) ^ residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero * Real.log (6 * N))) := by
  have h_mem_1221 : h_lt_532 ∈ fixed_subfield := by
    have h_loc_5090 : r ^ 2 = (b : ℂ) ^ 2 - 4 * c := by rw [rea_104]; push_cast; ring
    have e : (2 * h_lt_532 + b - r) * (2 * h_lt_532 + b + r) = 0 := by linear_combination 4 * hq - h_loc_5090
    have h2 : ((2 : ℤ) : ℂ)⁻¹ ∈ fixed_subfield := inv_mem (intCast_mem fixed_subfield 2)
    rcases mul_eq_zero.mp e with e | e
    · have e' : h_lt_532 = (r - b) * ((2 : ℤ) : ℂ)⁻¹ := by push_cast; linear_combination e / 2
      rw [e']
      exact mul_mem (sub_mem h_arg_7994 (intCast_mem fixed_subfield b)) h2
    · have e' : h_lt_532 = (-r - b) * ((2 : ℤ) : ℂ)⁻¹ := by push_cast; linear_combination e / 2
      rw [e']
      exact mul_mem (sub_mem (neg_mem h_arg_7994) (intCast_mem fixed_subfield b)) h2
  obtain ⟨l, hlo_200, level_ne_one, hjl, constraint_indicator_product, h_arg_11646, h_ne_2, dimension_eq, h_loc_18111⟩ := intermediate_field_integer_bound_2 fixed_subfield hF0 (complex_differential_factor h_lt_532) hj0
  obtain ⟨s, hs, h_loc_2947⟩ := exists_scale_for_eventual_cubic_difference h_lt_532 h_le_4907 l hlo_200 level_ne_one hjl
  set L := scale_period_pair (IntegralLieBracketBasis h_lt_532 h_le_4907) s hs with hL
  set κ : ℤ := (3 - b) / 2 with h_loc_12486
  have hκ : 2 * κ + b = 2 ∨ 2 * κ + b = 3 := by omega
  have tangent_size_one_of_height_axioms : ((1 : ℤ) : ℂ) * h_lt_532 ^ 2 + (b : ℂ) * h_lt_532 + (c : ℂ) = 0 := by
    push_cast
    linear_combination hq
  have hp1 : ∀ e : ℤ, e ∣ 1 → e ∣ b → e ∣ c → IsUnit e := fun e h _ _ => isUnit_of_dvd_one h
  obtain ⟨-, -, hlo, hhi⟩ := EllipticFunctionArithmetic.J.polynomial_matrix_condition_holds_2.2.2.2.1 h_lt_532 1 b c κ h_le_4907 one_ne_zero tangent_size_one_of_height_axioms hp1 hκ
  rw [EllipticFunctionArithmetic.J.det_binary_matrix] at hlo hhi
  set β : ℂ := h_lt_532 + ((κ + b : ℤ) : ℂ) with hβ
  set g : Matrix (Fin 2) (Fin 2) ℤ := !![κ + b, 1; -c, κ] with hg
  have h_lt_1143 : g.det = κ * (κ + b) + 1 * c := by
    rw [hg, Matrix.det_fin_two_of]
    ring
  have h_loc_21022 : (2 : ℝ) ≤ ((κ * (κ + b) + 1 * c : ℤ) : ℝ) := le_trans (le_max_left _ _) hlo
  have h_lt_593 : 0 < g.det := by
    rw [h_lt_1143]
    have : (0 : ℝ) < ((κ * (κ + b) + 1 * c : ℤ) : ℝ) := by linarith
    exact_mod_cast this
  have h_loc_5630 : EllipticFunctionArithmetic.J.satisfies_hypersurface_equations g := fun d hd => isUnit_of_dvd_one (by simpa [hg] using hd 0 1)
  have hb1 : β * L.ω₁ = (g 0 0 : ℂ) * L.ω₁ + (g 0 1 : ℂ) * L.ω₂ := by
    show (h_lt_532 + ((κ + b : ℤ) : ℂ)) * (s * 1) = ((κ + b : ℤ) : ℂ) * (s * 1) + ((1 : ℤ) : ℂ) * (s * h_lt_532)
    push_cast
    ring
  have hb2 : β * L.ω₂ = (g 1 0 : ℂ) * L.ω₁ + (g 1 1 : ℂ) * L.ω₂ := by
    show (h_lt_532 + ((κ + b : ℤ) : ℂ)) * (s * h_lt_532) = ((-c : ℤ) : ℂ) * (s * 1) + (κ : ℂ) * (s * h_lt_532)
    push_cast
    linear_combination s * hq
  obtain ⟨w, hw⟩ := weierstrass_coordinate_matrix_condition L β g h_loc_5630 h_lt_593 hb1 hb2
  have h_mem_647 : β ∈ constraint_indicator_product := add_mem (h_arg_11646 h_mem_1221) (intCast_mem constraint_indicator_product _)
  have h_mem_1305 : l ∈ constraint_indicator_product := h_ne_2
  have h_ne_zero_1056 : β ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    rw [hβ] at this
    simp only [Complex.add_im, Complex.intCast_im, add_zero, Complex.zero_im] at this
    exact absurd this (ne_of_gt (show 0 < h_lt_532.im from h_le_4907))
  have h_loc_21710 : ∀ z ∈ L.lattice, β * z ∈ L.lattice := fun z hz => (hw z).2 ⟨0, by simpa using hz⟩
  have h_mem_1424 : β * w ∈ L.lattice := (hw w).2 ⟨1, by simp⟩
  have hcyc := period_field_of_weierstrass_condition analytic_weierstrass_field_criterion constraint_indicator_product l β h_mem_1305 h_mem_647 h_ne_zero_1056 L h_loc_2947 h_loc_21710 w hw
  set L' := scale_period_pair L β⁻¹ (inv_ne_zero h_ne_zero_1056) with hL'
  have h_iff_10 : ∀ z, z ∈ L'.lattice ↔ β * z ∈ L.lattice := fun z => by rw [mem_scaled_lattice_iff_inv_mul_mem_1, inv_inv]
  have h_loc_2541 : residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_kernel_subgroup L L' (residue_matrix_condition_6.exists_adjoin_generator_smul_sq l) (residue_matrix_condition_6.MarkedLabel l) = AddSubgroup.zmultiples (period_point L l w) := by
    obtain ⟨log_height_add_le_of_finrank_le, exists_det_difference_representation, -⟩ := period_point_uniformization l L h_loc_2947
    apply le_antisymm
    · rw [residue_matrix_condition_6.WeierstrassPolynomials_1.U.period_kernel_subgroup, AddSubgroup.closure_le]
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨k, hk⟩ := (hw z).1 ((h_iff_10 z).1 hz)
      have e : z = (k : ℂ) * w + (z - (k : ℂ) * w) := by ring
      show period_point L l z ∈ AddSubgroup.zmultiples (period_point L l w)
      rw [e, log_height_add_le_of_finrank_le, period_point_int_mul l L h_loc_2947, (exists_det_difference_representation _).2 hk, add_zero]
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, rfl⟩
    · rw [AddSubgroup.zmultiples_le]
      apply AddSubgroup.subset_closure
      exact ⟨w, (h_iff_10 w).2 h_mem_1424, rfl⟩
  have h_loc_17721 : L.ω₁ = (g 0 0 : ℂ) * L'.ω₁ + (g 0 1 : ℂ) * L'.ω₂ := by
    show L.ω₁ = (g 0 0 : ℂ) * (β⁻¹ * L.ω₁) + (g 0 1 : ℂ) * (β⁻¹ * L.ω₂)
    rw [show (g 0 0 : ℂ) * (β⁻¹ * L.ω₁) + (g 0 1 : ℂ) * (β⁻¹ * L.ω₂) = β⁻¹ * (β * L.ω₁) by
      rw [hb1]; ring, inv_mul_cancel_left₀ h_ne_zero_1056]
  have h_loc_7827 : L.ω₂ = (g 1 0 : ℂ) * L'.ω₁ + (g 1 1 : ℂ) * L'.ω₂ := by
    show L.ω₂ = (g 1 0 : ℂ) * (β⁻¹ * L.ω₁) + (g 1 1 : ℂ) * (β⁻¹ * L.ω₂)
    rw [show (g 1 0 : ℂ) * (β⁻¹ * L.ω₁) + (g 1 1 : ℂ) * (β⁻¹ * L.ω₂) = β⁻¹ * (β * L.ω₂) by
      rw [hb2]; ring, inv_mul_cancel_left₀ h_ne_zero_1056]
  have h_loc_11950 := residue_matrix_condition_6.WeierstrassPolynomials_1.weierstrass_matrix_condition l L L' g h_loc_2947 h_loc_17721 h_loc_7827
  rw [h_loc_2541] at h_loc_11950
  have hao : addOrderOf (period_point L l w) = g.det.natAbs := by
    rw [← h_loc_11950]
    unfold residue_matrix_condition_6.valuation_pow_degree_le_of_total_degree_le
    rw [Nat.card_zmultiples]
  set N := g.det.natAbs with hN
  have hN1 : 1 ≤ N := Int.natAbs_pos.mpr h_lt_593.ne'
  have h_loc_21998 : (N : ℤ) = g.det := Int.natAbs_of_nonneg h_lt_593.le
  set lF : constraint_indicator_product := ⟨l, h_ne_2⟩ with h_loc_20849
  have hst : residue_matrix_condition_6.curve_level_condition (residue_matrix_condition_6.MarkedLabel lF) N :=
    EllipticFunctionArithmetic.G.weierstrass_series_ideal_1 constraint_indicator_product dimension_eq lF hlo_200 level_ne_one (period_point L l w) N hN1 hao (fun σ hσ => hcyc σ hσ)
  have : NumberField constraint_indicator_product := {}
  have hΔ : (residue_matrix_condition_6.MarkedLabel lF).Δ ≠ 0 := by
    intro h
    have e := congrArg (algebraMap constraint_indicator_product ℂ) h
    rw [map_zero, ← WeierstrassCurve.map_Δ, EllipticFunctionArithmetic.G.WeierstrassReduction.marked_label_algebra_map, (EllipticFunctionArithmetic.G.WeierstrassReduction.legendre_invariants _).2] at e
    have : l - 1 ≠ 0 := sub_ne_zero.2 level_ne_one
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hlo_200)) (pow_ne_zero _ this) e
  have : (residue_matrix_condition_6.MarkedLabel lF).IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
  have htop := residue_matrix_condition_6.GeometricAuxiliaryHypotheses.modular_weierstrass_bound_2 A B hA hU constraint_indicator_product (residue_matrix_condition_6.MarkedLabel lF) N hst
  have h_le_1990 : b ^ 2 - 4 * 1 * c = b ^ 2 - 4 * c := by ring
  rw [h_le_1990] at hlo hhi
  refine ⟨Module.finrank ℚ constraint_indicator_product, N, h_loc_18111, hN1, ?_, ?_, ?_⟩
  · rw [h_loc_21998, h_lt_1143]
    exact hhi
  · rw [h_loc_21998, h_lt_1143]
    have h1 : ((|b ^ 2 - 4 * c| : ℤ) : ℝ) / 4 ≤ ((κ * (κ + b) + 1 * c : ℤ) : ℝ) :=
      le_trans (le_max_right _ _) hlo
    have h2 : ((|b ^ 2 - 4 * c| : ℤ) : ℝ) ≤ 4 * ((κ * (κ + b) + 1 * c : ℤ) : ℝ) := by linarith
    exact_mod_cast h2
  · rcases htop with h | h
    · exact Or.inl h
    · right
      have h_loc_6421 : (residue_matrix_condition_6.MarkedLabel lF).j = (residue_matrix_condition_6.MarkedLabel lF).c₄ ^ 3 / (residue_matrix_condition_6.MarkedLabel lF).Δ := by
        rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', inv_mul_eq_div]
      have h_loc_15441 : (((residue_matrix_condition_6.MarkedLabel lF).j : constraint_indicator_product) : ℂ) = complex_differential_factor h_lt_532 := by
        rw [h_loc_6421, ← hjl]
        exact (EllipticFunctionArithmetic.G.WeierstrassReduction.marked_j_invariant_eq (algebraMap constraint_indicator_product ℂ) lF).symm
      have hli := weierstrass_coordinate_log_bound constraint_indicator_product dimension_eq (residue_matrix_condition_6.MarkedLabel lF).j
      rw [h_loc_15441] at hli
      refine le_trans hli ?_
      exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

theorem fourth_power_bound (X y C1 P Z C : ℝ) (hy : 0 < y) (h_loc_4533 : X = 4 * y ^ 2) (hX1 : 1 ≤ X)
    (hP : 0 ≤ P) (h_loc_3635 : 8 * P + C ≤ Z) (hC : C1 + 1 ≤ C) (integral_finset : 1 ≤ C)
    (exh_100 : 2 * Real.pi * y - C1 ≤ 8 * P * X ^ ((1 : ℝ) / 4)) : X ≤ Z ^ 4 := by
  set t : ℝ := X ^ ((1 : ℝ) / 4) with ht
  have exc_101 : 0 ≤ t := Real.rpow_nonneg (by linarith) _
  have analytic_estimate_of_local_bounds : t ^ 4 = X := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have height_pair_one : t ^ 2 = 2 * y := by
    have e : (t ^ 2 - 2 * y) * (t ^ 2 + 2 * y) = 0 := by
      linear_combination analytic_estimate_of_local_bounds + h_loc_4533
    rcases mul_eq_zero.mp e with e | e
    · linarith
    · nlinarith [sq_nonneg t]
  have h_loc_3471 : Real.pi * t ^ 2 - C1 ≤ 8 * P * t := by
    rw [height_pair_one]
    linarith
  have h_le_3558 : t ≤ Z := by
    by_contra h
    push Not at h
    have mem_base_of_mem_dvr_localizations : 1 ≤ t := by linarith
    have hpi := Real.pi_gt_three
    have e1 : t * Z < t * t := mul_lt_mul_of_pos_left h (by linarith)
    have e2 : (8 * P + C) * t ≤ Z * t := mul_le_mul_of_nonneg_right h_loc_3635 exc_101
    have spe_100 : C ≤ C * t := le_mul_of_one_le_right (by linarith) mem_base_of_mem_dvr_localizations
    have finite_prime_condition_of_max_valuation_diff : t * t ≤ Real.pi * t ^ 2 := by
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ Real.pi - 1) (sq_nonneg t)]
    linarith
  rw [← analytic_estimate_of_local_bounds]
  exact pow_le_pow_left₀ exc_101 h_le_3558 4

theorem weierstrass_intermediate_field_integrality : weierstrass_coordinate_condition_4 := by
  obtain ⟨-, -, -, -, -, pol_105, C1, blo_104⟩ := EllipticFunctionArithmetic.J.elliptic_complex_sequence_estimate
  refine ⟨1 + 2 * |pol_105| + |C1|, by positivity, ?_⟩
  intro A B hA hU fixed_subfield hF0 h_lt_532 b c h_le_4907 hq hj0 hsq
  obtain ⟨r, h_arg_7994, rea_104⟩ := hsq
  have has_matrix_derivative_at_ratio : 1 ≤ Module.finrank ℚ fixed_subfield := Module.finrank_pos
  have hKc : 1024 ≤ residue_matrix_condition_6.is_admissible_complex_vector A B (6 * Module.finrank ℚ fixed_subfield) := residue_matrix_condition_6.admissible_bound_ge_thousand_twenty_four hA B (by omega)
  have h_le_7422 : (1 : ℝ) ≤ (residue_matrix_condition_6.is_admissible_complex_vector A B (6 * Module.finrank ℚ fixed_subfield) : ℝ) ^ residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ residue_matrix_condition_6.is_admissible_complex_vector A B (6 * Module.finrank ℚ fixed_subfield) by omega))
  set K' : ℝ := (residue_matrix_condition_6.is_admissible_complex_vector A B (6 * Module.finrank ℚ fixed_subfield) : ℝ) ^ residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero with hK'
  set d0 : ℝ := (Module.finrank ℚ fixed_subfield : ℝ) with h_loc_17356
  have h_le_3240 : (1 : ℝ) ≤ d0 := by rw [h_loc_17356]; exact_mod_cast has_matrix_derivative_at_ratio
  set C := 1 + 2 * |pol_105| + |C1| with hC
  have integral_finset : 1 + |C1| ≤ C := by linarith [abs_nonneg pol_105]
  have h_loc_13304 : 1 + 2 * |pol_105| ≤ C := by linarith [abs_nonneg C1]
  set Z : ℝ := 8 * (6 * d0) * K' + C with int_109
  have hZC : C ≤ Z := by nlinarith
  have hy : 0 < h_lt_532.im := h_le_4907
  have h_loc_4533 : ((|b ^ 2 - 4 * c| : ℤ) : ℝ) = 4 * h_lt_532.im ^ 2 := by
    have twisted_real_part_cosine_bound := congrArg Complex.re hq
    have has_fderiv_at_im_of_has_deriv_at := congrArg Complex.im hq
    simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, pow_two,
      Complex.add_im, Complex.mul_im, Complex.zero_re, Complex.zero_im] at twisted_real_part_cosine_bound has_fderiv_at_im_of_has_deriv_at
    have hb : (b : ℝ) = -2 * h_lt_532.re := by
      have e : ((b : ℝ) + 2 * h_lt_532.re) * h_lt_532.im = 0 := by linear_combination has_fderiv_at_im_of_has_deriv_at
      rcases mul_eq_zero.mp e with e | e
      · linarith
      · exact absurd e hy.ne'
    have hD : ((b ^ 2 - 4 * c : ℤ) : ℝ) = -4 * h_lt_532.im ^ 2 := by
      push_cast
      rw [hb] at twisted_real_part_cosine_bound ⊢
      linear_combination (-4) * twisted_real_part_cosine_bound
    rw [Int.cast_abs, hD, abs_of_nonpos (by nlinarith)]
    ring
  set X : ℝ := ((|b ^ 2 - 4 * c| : ℤ) : ℝ) with hX
  by_cases hY : pol_105 ≤ h_lt_532.im
  · have exh_100 := (blo_104 h_lt_532 hY).2
    obtain ⟨d1, N, exists_normalized_moment_derivative, hN1, hNX, h_le_5481, h_mem_2233⟩ :=
      quadratic_root_height_bound A B hA hU fixed_subfield hF0 h_lt_532 b c h_le_4907 hq hj0 r h_arg_7994 rea_104
    have h_loc_16338 : (N : ℝ) ≤ X := by rw [hX]; exact_mod_cast hNX
    have h_le_2399 : X ≤ 4 * (N : ℝ) := by rw [hX]; exact_mod_cast h_le_5481
    have h_loc_15806 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hX1 : 1 ≤ X := le_trans h_loc_15806 h_loc_16338
    have h_le_7632 : (residue_matrix_condition_6.is_admissible_complex_vector A B d1 : ℝ) ^ residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero ≤ K' :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast admissible_vector_mono (by linarith) B exists_normalized_moment_derivative) _
    have hK0 : (0 : ℝ) ≤ (residue_matrix_condition_6.is_admissible_complex_vector A B d1 : ℝ) ^ residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero := pow_nonneg (Nat.cast_nonneg _) _
    rcases h_mem_2233 with hc1 | nor_101
    · have h1 : (N : ℝ) ≤ (residue_matrix_condition_6.is_admissible_complex_vector A B d1 : ℝ) ^ residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero := by exact_mod_cast hc1
      have map_zeta_ratio : 1 ≤ Z := by linarith
      have hXZ : X ≤ Z := by nlinarith
      calc X ≤ Z := hXZ
        _ ≤ Z ^ 4 := le_self_pow₀ map_zeta_ratio (by norm_num)
    · have h_le_5243 : Real.log (6 * N) ≤ Real.log (6 * X) :=
        Real.log_le_log (by positivity) (by linarith)
      have hq4 := weierstrass_evaluation_matrix_condition_holds X hX1
      have h_le_4231 : 0 ≤ (d1 : ℝ) * (residue_matrix_condition_6.is_admissible_complex_vector A B d1 : ℝ) ^ residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero := mul_nonneg (Nat.cast_nonneg _) hK0
      have h_diff_20 : (d1 : ℝ) * (residue_matrix_condition_6.is_admissible_complex_vector A B d1 : ℝ) ^ residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero ≤ 6 * d0 * K' :=
        mul_le_mul (by rw [h_loc_17356]; exact_mod_cast exists_normalized_moment_derivative) h_le_7632 hK0 (by positivity)
      have h2 : (d1 : ℝ) * ((residue_matrix_condition_6.is_admissible_complex_vector A B d1 : ℝ) ^ residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero * Real.log (6 * N)) ≤
          (d1 : ℝ) * (residue_matrix_condition_6.is_admissible_complex_vector A B d1 : ℝ) ^ residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero * (8 * X ^ ((1 : ℝ) / 4)) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_trans h_le_5243 hq4) h_le_4231
      have h_loc_10335 : 2 * Real.pi * h_lt_532.im - C1 ≤
          8 * ((d1 : ℝ) * (residue_matrix_condition_6.is_admissible_complex_vector A B d1 : ℝ) ^ residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero) * X ^ ((1 : ℝ) / 4) := by
        have := le_trans (le_trans exh_100 nor_101) h2
        linarith
      have h_loc_3635 : 8 * ((d1 : ℝ) * (residue_matrix_condition_6.is_admissible_complex_vector A B d1 : ℝ) ^ residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero) + C ≤ Z := by
        rw [int_109]
        linarith
      exact fourth_power_bound X h_lt_532.im C1 _ Z C hy h_loc_4533 hX1 h_le_4231 h_loc_3635 (by linarith [le_abs_self C1])
        (by linarith [abs_nonneg C1]) h_loc_10335
  · push Not at hY
    have h1 : X ≤ C ^ 4 := by
      rw [h_loc_4533]
      have : h_lt_532.im ≤ |pol_105| := le_trans hY.le (le_abs_self _)
      have h2 : 2 * h_lt_532.im ≤ C := by linarith
      have h3 : 4 * h_lt_532.im ^ 2 ≤ C ^ 2 := by nlinarith
      have h4 : C ^ 2 ≤ C ^ 4 := by
        have h_le_8029 : 1 ≤ C := by linarith [abs_nonneg C1, abs_nonneg pol_105]
        have h5 : C ^ 2 ≤ (C ^ 2) ^ 2 := le_self_pow₀ (one_le_pow₀ h_le_8029) (by norm_num)
        have e : (C ^ 2) ^ 2 = C ^ 4 := by ring
        linarith
      linarith
    calc X ≤ C ^ 4 := h1
      _ ≤ Z ^ 4 := pow_le_pow_left₀ (by linarith) hZC 4

end

end EllipticFunctionArithmetic.G.WeierstrassCoordinates_2

namespace EllipticFunctionArithmetic.G

theorem weierstrass_integrality_alternative : weierstrass_coordinate_condition_4 := WeierstrassCoordinates_2.weierstrass_intermediate_field_integrality

theorem analytic_level_subgroup : level_subgroup := level_subgroup_of_arithmetic_bounds weierstrass_intermediate_field_principle weierstrass_integrality_alternative

end EllipticFunctionArithmetic.G

