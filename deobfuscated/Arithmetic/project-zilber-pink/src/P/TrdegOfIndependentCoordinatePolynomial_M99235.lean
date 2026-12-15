import P.ExistsIntermediateFieldWithIndepGenera_M47350
import P.IntegralBaseOfPositiveLevel_M92028
import P.MapZetaRatioInvAction_M57996
import P.PowerBasisDifferentBound_M17474
import P.ExistsComplexAutomorphismExtending_M52192
import P.ExistsBoxDivisorOfRationalSpan_M32496
import P.ToRealMul_M14486
import P.ToRealMul_M50828
import P.DyadicBoundMono_M64650
import P.PrescribedLocalFactors_M31547
import P.BinaryPolynomialRelations_M87296
import P.ArithmeticPolynomialEstimate_M06889
import P.PolynomialConditionOfMatrixSubmodule_M67527

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.T
open Matrix Complex SiegelGeometry SiegelGeometry.finite_place_chordal_distance_properties SiegelGeometry.finite_place_chordal_distance_properties.T IntermediateField
open W (BoundedAlgebraicInteger bounded_complex_family)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g m N : ℕ} {τ τ' : WittCoordinateLift g} {V : Fin m → upper_half_plane_relation g ℤ}

structure ModularBranchData (N : ℕ) (τ : WittCoordinateLift g) (V : Fin m → upper_half_plane_relation g ℤ) : Prop where
  pt : τ ∈ exi_130 g
  en : ∀ k, exists_derivation_over_algebraic_extension (V k) ∈ exists_matrix_of_integral_pairing τ ∧ eval_ratio_field_descent (V k) ≤ N
  ce : ∀ A : upper_half_plane_relation g ℤ, (∀ k, A * V k = V k * A) → exists_derivation_over_algebraic_extension A ∈ exists_matrix_of_integral_pairing τ

theorem descent_eq_neg_trace (x : upper_half_plane_relation g ℤ) : eval_ratio_field_descent x = -(xᵀ * J _ ℤ * x * J _ ℤ).trace := by
  rw [eval_ratio_field_descent, trace_mul_comm _ (J _ _)]
  simp only [mul_assoc]
theorem ModularBranchData.trdeg_of_independent_coordinate_polynomials (h : ModularBranchData N τ V) (h' : τ' ∈ exi_130 g) {u u' : ℕ → upper_half_plane_relation g ℤ} (exists_uniform_adjoint_residual_bound : ∀ n, 0 < n → congruent_at_prime n (u' n * u n) 1)
    (scaled_det_eq_of_mem_span : ∀ n, 0 < n → ∃ k : ℤ, congruent_at_prime n ((u n)ᵀ * J _ ℤ * u n) (k • J _ ℤ))
    (transcendence_basis_specialization_step : ∀ φ, exists_derivation_over_algebraic_extension φ ∈ exists_matrix_of_integral_pairing τ → ∃ ψ, exists_derivation_over_algebraic_extension ψ ∈ exists_matrix_of_integral_pairing τ' ∧ ∀ n, 0 < n → congruent_at_prime n (u n * φ) (ψ * u n)) :
    ∃ V' : Fin m → upper_half_plane_relation g ℤ, ModularBranchData N τ' V' := by
  classical
  choose V' v1 v2 using fun k => transcendence_basis_specialization_step _ (h.en k).1
  refine ⟨V', h', fun k => ⟨v1 k, ?_⟩, fun A' hA => (MatrixSubmoduleGeometry.com_109 (power_series_order_ideal g)).2 (exists_matrix_of_integral_pairing τ') A' fun n hn => ?_⟩
  · refine le_of_eq_of_le ?_ (h.en k).2
    rw [descent_eq_neg_trace, descent_eq_neg_trace, exists_ring_hom_extension_of_integral_injective fun n n0 => congruent_at_prime_intertwine (scaled_det_eq_of_mem_span n n0).choose_spec (exists_uniform_adjoint_residual_bound n n0) (v2 k n n0) (v2 k n n0)]
  have mul_106 : ∀ (t A : upper_half_plane_relation g ℤ) i j, ((single j i 1 * t - t * single j i 1) * A).trace =
      (t * A - A * t) i j := fun t A i j => by rw [trace_commutator_mul, trace_single_mul, one_smul]
  obtain ⟨e, he, H⟩ := (MatrixSubmoduleGeometry.com_109 (power_series_order_ideal g)).1 (Finset.univ.image fun p : Fin m × power_series_order_ideal g × power_series_order_ideal g =>
    single p.2.2 p.2.1 1 * V p.1 - V p.1 * single p.2.2 p.2.1 1)
  simp only [Finset.forall_mem_image, mul_106] at H
  have hp := Nat.mul_pos he hn
  obtain ⟨A₀, a1, a2⟩ := H n (u' (e * n) * A' * u (e * n)) fun p _ => by
    refine Nat.cast_mul (α := ℤ) e n ▸ (T.congruent_iff_eq_add_smul.2 ?_ : congruent_at_prime (e * n) _ _) p.2.1 p.2.2
    have derivation_coordinate_eq_sum := T.congruent_iff_eq_add_smul.1 (exists_uniform_adjoint_residual_bound _ hp)
    have tensor_valuation_bound := T.congruent_iff_eq_add_smul.1 (v2 p.1 _ hp)
    have coordinate_ratio_bound := congrArg (dist_le_of_rare_residue_error (e * n)) (hA p.1)
    simp only [map_mul, map_one] at derivation_coordinate_eq_sum tensor_valuation_bound coordinate_ratio_bound ⊢
    have deriv_eq_sub_base_value := mul_eq_one_comm.1 derivation_coordinate_eq_sum
    generalize dist_le_of_rare_residue_error (e * n) (u _) = a, dist_le_of_rare_residue_error (e * n) (u' _) = a', dist_le_of_rare_residue_error (e * n) (V _) = s, dist_le_of_rare_residue_error (e * n) (V' _) = s',
      dist_le_of_rare_residue_error (e * n) A' = b at *
    have f2 : s = a' * s' * a := by rw [mul_assoc, ← tensor_valuation_bound, ← mul_assoc, derivation_coordinate_eq_sum, one_mul]
    rw [f2]
    linear_combination (norm := noncomm_ring) a' * (s' * deriv_eq_sub_base_value * b - b * deriv_eq_sub_base_value * s' - coordinate_ratio_bound) * a
  obtain ⟨ψ, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := transcendence_basis_specialization_step A₀ (h.ce _ fun k => (sub_eq_zero.1 (Matrix.ext fun i j => a1 (Finset.mem_univ (k, i, j)))).symm)
  refine ⟨ψ, bracket_quadratic_form_le, T.congruent_iff_eq_add_smul.2 ?_⟩
  have f2 := congruent_of_mul_modulus (definable_formula_exists_arrays _ hp)
  have map_ring_bifiltration_exp_mul_exp := congruent_of_mul_modulus (exists_uniform_adjoint_residual_bound _ hp)
  replace a2 := T.congruent_iff_eq_add_smul.1 a2
  simp only [T.congruent_iff_eq_add_smul, map_mul, map_one] at f2 map_ring_bifiltration_exp_mul_exp a2
  rw [← mul_one (dist_le_of_rare_residue_error n ψ), ← mul_eq_one_comm.1 map_ring_bifiltration_exp_mul_exp, ← mul_assoc, ← f2, ← a2, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 map_ring_bifiltration_exp_mul_exp,
    one_mul, mul_assoc, mul_eq_one_comm.1 map_ring_bifiltration_exp_mul_exp, mul_one]

theorem exists_alg_equiv_of_fixed_values (γ : SiegelGeometry.GermExpressionBound g) (hτ : τ ∈ exi_130 g) {φ : upper_half_plane_relation g ℤ} (h : exists_derivation_over_algebraic_extension φ ∈ exists_matrix_of_integral_pairing τ) : exists_derivation_over_algebraic_extension (γ.1 * φ * γ⁻¹.1) ∈ exists_matrix_of_integral_pairing (SiegelGeometry.arithmeticAction_1 γ.1 τ) := by
  change _ = _ at h ⊢
  rw [to_real_of_int] at h ⊢
  rw [T.symplectic_action_mem_and_intertwine nondegenerate_matrix_conditions_hold γ hτ, real_matrix_of_int_mul_3, real_matrix_of_int_mul_3]
  linear_combination (norm := noncomm_ring) real_matrix_of_int γ.1 * (complex_of_rooted_direction_system τ * real_matrix_inv_mul γ * real_matrix_of_int φ - real_matrix_of_int φ * real_matrix_inv_mul γ * complex_of_rooted_direction_system τ + h) * real_matrix_of_int γ⁻¹.1
theorem symplectic_congruences (γ : SiegelGeometry.GermExpressionBound g) (n : ℕ) : congruent_at_prime n (γ⁻¹.1 * γ.1) 1 ∧ congruent_at_prime n (γ.1ᵀ * J _ ℤ * γ.1) ((1 : ℤ) • J _ ℤ) ∧
    ∀ φ, congruent_at_prime n (γ.1 * φ) (γ.1 * φ * γ⁻¹.1 * γ.1) :=
  ⟨T.congruent_iff_eq_add_smul.2 (by rw [T.inverse_product_iterate_bound]), T.congruent_iff_eq_add_smul.2 (by rw [SymplecticGroup.mem_iff'.1 γ.2, one_smul]),
    fun φ => T.congruent_iff_eq_add_smul.2 (by rw [mul_assoc _ _ γ.1, T.inverse_product_iterate_bound, mul_one])⟩

theorem ModularBranchData.paired_splitting_comparison (h : ModularBranchData N τ V) (h' : ModularBranchData N τ' V) : τ' = τ := by
  obtain ⟨𝔷, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := (exponential_coordinate_list_holds g).2.2.2.1 (Set.range fun k => exists_derivation_over_algebraic_extension (V k))
  obtain ⟨derivation_coordinate_eq_sum, -, deriv_eq_sub_base_value, -⟩ := (coefficient_norm_estimate g).1 τ h.pt
  obtain ⟨tensor_valuation_bound, -, coordinate_ratio_bound, -⟩ := (coefficient_norm_estimate g).1 τ' h'.pt
  have k := ad_mul_vec_eq_zero_of_mem (𝔩 := 𝔷) (Z := complex_of_rooted_direction_system τ) (Y := complex_of_rooted_direction_system τ') (fun A hA => by
    obtain ⟨c, A', hc, e1⟩ := T.eval_weighted_homogeneous_scale A
    refine ((exists_matrix_of_integral_pairing τ).smul_mem_iff hc).1 (e1 ▸ h.ce A' fun k => T.integral_matrix_transform_injective ?_)
    rw [T.germ_value_mul, T.germ_value_mul, e1, smul_mul_assoc, mul_smul_comm, (map_zeta_ratio_inv_action A).1 hA _ ⟨k, rfl⟩])
    ((determinant_product_equations_of_fintype _).2 (by rintro _ ⟨k, rfl⟩; exact (h'.en k).1))
  refine (coefficient_norm_estimate g).2.1 h'.pt h.pt ((deriv_eq_sub_base_value.add coordinate_ratio_bound).isUnit.mul_left_cancel ?_)
  rw [finite_type_of_open_fiber_point, finite_type_of_open_fiber_point]
  linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (derivation_coordinate_eq_sum - tensor_valuation_bound - k)

theorem exists_uniform_residue_bound (g : ℕ) {c : ℝ} (hc : 0 < c) : ∃ C : ℕ, ∀ (τ : WittCoordinateLift g) (A : upper_half_plane_relation g ℤ) (N : ℕ), Med_100 c τ → exists_derivation_over_algebraic_extension A ∈ exists_matrix_of_integral_pairing τ → eval_ratio_field_descent A ≤ N →
    ∀ i j, |(A i j : ℝ)| ≤ (C * (N + 1) : ℕ) := by
  obtain ⟨c', hc', determinant_product_equations_of_pos⟩ := binary_polynomial_relations g c hc
  obtain ⟨C, det_102⟩ := arithmetic_polynomial_estimate (power_series_order_ideal g) c' hc'
  refine ⟨⌈C⌉₊, fun τ A N r a1 a2 i j => ?_⟩
  obtain ⟨-, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, -⟩ := (coefficient_norm_estimate g).1 τ r.1
  replace derivation_coordinate_eq_sum : _ = _ := derivation_coordinate_eq_sum
  have ad_intertwine_mul_vec : real_matrix_of_int (J (Fin g) ℤ) = J (Fin g) ℝ := Matrix.map_J _ (Int.castRingHom ℝ)
  have sec_103 := J_squared (Fin g) ℝ
  have ad : ∀ A : upper_half_plane_relation g ℤ, real_matrix_of_int (-(J _ ℤ * Aᵀ * J _ ℤ)) = -(J _ ℝ * (real_matrix_of_int A)ᵀ * J _ ℝ) := fun A => by
    rw [← ad_intertwine_mul_vec, show (real_matrix_of_int A)ᵀ = real_matrix_of_int Aᵀ from rfl, ← real_matrix_of_int_mul_3, ← real_matrix_of_int_mul_3]
    exact Matrix.map_neg _ (by simp) _
  have shifted_commutator_sandwich_eq_zero : ∀ A : upper_half_plane_relation g ℤ, exists_derivation_over_algebraic_extension A ∈ exists_matrix_of_integral_pairing τ → exists_derivation_over_algebraic_extension (-(J _ ℤ * Aᵀ * J _ ℤ)) ∈ exists_matrix_of_integral_pairing τ := fun A (h : _ = _) => by
    have := congrArg transpose h
    rw [to_real_of_int, transpose_mul, transpose_mul] at this
    change _ = _
    rw [to_real_of_int, ad]
    have h_loc_22924 : J (Fin g) ℝ * (complex_of_rooted_direction_system τ)ᵀ + complex_of_rooted_direction_system τ * J (Fin g) ℝ = 0 := by
      linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (complex_of_rooted_direction_system τ)ᵀ * sec_103 + sec_103 * complex_of_rooted_direction_system τ * J (Fin g) ℝ -
        J (Fin g) ℝ * derivation_coordinate_eq_sum * J (Fin g) ℝ
    linear_combination (norm := noncomm_ring) J (Fin g) ℝ * (real_matrix_of_int A)ᵀ * derivation_coordinate_eq_sum - h_loc_22924 * (real_matrix_of_int A)ᵀ * J (Fin g) ℝ -
      J (Fin g) ℝ * this * J (Fin g) ℝ
  have mul_106 : ∀ A : upper_half_plane_relation g ℤ, exists_derivation_over_algebraic_extension A ∈ exists_matrix_of_integral_pairing τ → (finite_type_of_open_fiber_point τ)⁻¹ * (real_matrix_of_int A)ᵀ * finite_type_of_open_fiber_point τ = real_matrix_of_int (-(J _ ℤ * Aᵀ * J _ ℤ)) := fun A h => by
    have : _ = _ := shifted_commutator_sandwich_eq_zero A h
    rw [to_real_of_int] at this
    rw [mul_assoc, ← nonsing_inv_mul_cancel_left _ (real_matrix_of_int (-_)) deriv_eq_sub_base_value.det_pos.ne'.isUnit, finite_type_of_open_fiber_point, neg_mul, mul_assoc (J _ _), this, ad]
    congr 1
    linear_combination (norm := noncomm_ring) -sec_103 * (real_matrix_of_int A)ᵀ * J (Fin g) ℝ * complex_of_rooted_direction_system τ
  refine (det_102 _ _ (N + 1) {A | exists_derivation_over_algebraic_extension A ∈ exists_matrix_of_integral_pairing τ ∧ eval_ratio_field_descent A ≤ N} (determinant_product_equations_of_pos τ r).1 (by positivity) (fun A hA => ?_) A ⟨a1, a2⟩
    (Submodule.subset_span ⟨_, ⟨shifted_commutator_sandwich_eq_zero A a1, le_of_eq_of_le ?_ a2⟩, (mul_106 A a1).symm⟩) i j).trans ?_
  · rw [trace_mul_comm, ← mul_assoc, ← mul_assoc, mul_106 A hA.1, ← real_matrix_of_int_mul_3, ← to_real_of_int, T.trace_to_real_1, trace_extension, neg_mul, trace_neg]
    exact_mod_cast Int.le_add_one hA.2
  · rw [eval_ratio_field_descent, eval_ratio_field_descent, trace_mul_comm]
    simp only [transpose_neg, transpose_mul, J_transpose, transpose_transpose, mul_neg, neg_mul, neg_neg, mul_assoc, J_squared,
      ← mul_assoc (J (Fin g) ℤ) (J _ _), one_mul, mul_one]
  · push_cast
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity)

theorem abel (hV : ∀ k l, V k * V l = V l * V k) (h : complex_of_rooted_direction_system τ ∈ Submodule.span ℝ (Set.range fun k => real_matrix_of_int (V k))) :
    ∃ 𝔞 : Lie g, 𝔞.toSubmodule = Submodule.span ℚ (Set.range fun k => exists_derivation_over_algebraic_extension (V k)) ∧ complex_of_rooted_direction_system τ ∈ SiegelGeometry.derivation_residue_set 𝔞 ∧
      ∀ A ∈ 𝔞, ∀ B ∈ 𝔞, A * B - B * A = 0 := by
  have k : ∀ A ∈ Submodule.span ℚ (Set.range fun k => exists_derivation_over_algebraic_extension (V k)), ∀ B ∈ Submodule.span ℚ (Set.range fun k => exists_derivation_over_algebraic_extension (V k)),
      A * B - B * A = 0 := fun A hA B hB => sub_eq_zero.2 (Commute.span_left (by
    rintro _ ⟨k, rfl⟩
    exact Commute.span_right (by rintro _ ⟨l, rfl⟩; exact (T.germ_value_mul _ _).symm.trans ((congrArg exists_derivation_over_algebraic_extension (hV k l)).trans
      (T.germ_value_mul _ _))) B hB) A hA).eq
  refine ⟨⟨_, fun {A B} hA hB => Set.mem_of_eq_of_mem (k A hA B hB) (Submodule.zero_mem _)⟩, rfl, Submodule.span_le.2 ?_ h, k⟩
  rintro _ ⟨k, rfl⟩
  exact Set.mem_of_eq_of_mem (to_real_of_int (V k)).symm (mem_real_span_of_rational_duals (Submodule.subset_span ⟨k, rfl⟩))

theorem commuting_integral_family_bound (base : SiegelGeometry.absolute_value_hypothesis) (g : ℕ) {c : ℝ} (hc : 0 < c) : ∃ κ : ℕ, ∀ (τ : WittCoordinateLift g) m (V : Fin m → upper_half_plane_relation g ℤ) (N : ℕ), Med_100 c τ →
    (∀ k, exists_derivation_over_algebraic_extension (V k) ∈ exists_matrix_of_integral_pairing τ ∧ eval_ratio_field_descent (V k) ≤ N) → (∀ k l, V k * V l = V l * V k) →
    complex_of_rooted_direction_system τ ∈ Submodule.span ℝ (Set.range fun k => real_matrix_of_int (V k)) → ∃ N', BoundedCoefficientFamily τ N' ∧ (N' : ℝ) ≤ (N + 2) ^ κ := by
  obtain ⟨C, en⟩ := exists_uniform_residue_bound g hc
  obtain ⟨b, Z⟩ := MatrixSubmoduleGeometry.Z.determinant_product_equations_of_fintype MatrixSubmoduleGeometry.intertwine_and_conjugate_hom MatrixSubmoduleGeometry.Z.map_zeta_ratio_inv_action (power_series_order_ideal g)
  obtain ⟨κ, H⟩ := determinant_bounds_of_local_subgroups lie_trace_nondegenerate (polynomial_condition_of_matrix_submodule coefficient_norm_estimate period_coordinate_list_holds lie_trace_nondegenerate coordinate_degree_holds type_a_root_relations_1 binary_polynomial_relations arithmetic_polynomial_estimate) MatrixSubmoduleGeometry.Z.map_zeta_ratio_inv_action g c hc
  refine ⟨((C + 1 + b + 2) * b + 2) * κ, fun τ m V N r h1 h2 h3 => ?_⟩
  obtain ⟨𝔞, a1, a2, a3⟩ := abel h2 h3
  obtain ⟨𝔰, s1, s2⟩ := (exponential_coordinate_list_holds g).2.1
  have ad : SmallRangeSequence (𝔞 ⊓ 𝔰) τ := ⟨r.1, fun A hA => (s1 A).1 hA.2, (derivation_residue_inf exponential_coordinate_list_holds _ _).ge ⟨a2, (s2 _).2 ((coefficient_norm_estimate g).1 τ r.1).2.1⟩⟩
  have is_compatible_lie_extension : (0 : ℝ) ≤ N := N.cast_nonneg
  have deformed_anticommutator : (2 : ℝ) ≤ N + 2 := by linarith
  have x1 := one_le_two.trans deformed_anticommutator
  have t2 : MatrixSubmoduleGeometry.projective_point_field_condition (optional_place_transition 𝔰) ((N + 2) ^ b) := by
    convert (Z N is_compatible_lie_extension).2.1 _ (finite_bound_of_coefficient_norm coefficient_norm_estimate base (is_term_conditional_prod coefficient_norm_estimate) g).1 using 1
    refine Set.ext fun A => (s1 A).trans ?_
    change _ ↔ Aᵀ * exists_derivation_over_algebraic_extension _ + exists_derivation_over_algebraic_extension _ * A = 0
    rw [← zero_sub, matrix_extension_sub, T.map_symplectic_form_rat_1, show exists_derivation_over_algebraic_extension (0 : upper_half_plane_relation g ℤ) = 0 from Matrix.map_zero _ Int.cast_zero,
      zero_sub, mul_neg, neg_mul, ← neg_add, neg_eq_zero, PlaceSpecialization]
  obtain ⟨N', evr_100, blm_100⟩ := (H _ τ ((polynomial_continuity_holds g τ).2.1 _ ad).1).2 _ (by positivity) ((Z ((N + 2) ^ (C + 1 + b)) (by positivity)).2.2
    𝔞.toSubmodule 𝔰.toSubmodule (fun A hA => Submodule.span_mono (by
      rintro _ ⟨k, rfl⟩
      refine ⟨a1.ge (Submodule.subset_span ⟨k, rfl⟩), V k, rfl, fun i j => (en τ _ N r (h1 k).1 (h1 k).2 i j).trans
        (le_trans ?_ ((map_pow_and_aeval_of_map_mul_right C 1 deformed_anticommutator).trans (pow_le_pow_right₀ x1 (Nat.le_add_right _ _))))⟩
      push_cast
      exact mul_le_mul_of_nonneg_left (by linarith) C.cast_nonneg) (a1.le hA))
    ((Z _ (by positivity)).1 _ _ (pow_le_pow_right₀ x1 (Nat.le_add_left _ _)) t2)).2.1
  exact ⟨N', ⟨_, ⟨ad, fun A hA B hB => (a3 A hA.1 B hB.1).symm ▸ zero_mem _⟩, evr_100⟩,
    blm_100.trans (T.up deformed_anticommutator (by positivity) (T.up deformed_anticommutator (by positivity) le_rfl b) κ)⟩

theorem submodule_condition_of_degree (base : SiegelGeometry.absolute_value_hypothesis) (pow_100 : SiegelGeometry.valuation_reduction_principle) (g1 : unlikely_intersection_height_bound_2) (ht : finite_place_chordal_distance_properties.weighted_degree_sequence_condition) : polynomial_system_condition_28 := fun g => by
  obtain ⟨c, hc, pow_100⟩ := pow_100 g
  obtain ⟨M₀, m0, bs⟩ := base g c hc
  obtain ⟨M₁, m1, ht⟩ := ht g
  obtain ⟨M₂, dot_product_singleton_words, g1⟩ := g1 g
  obtain ⟨C, en⟩ := exists_uniform_residue_bound g hc
  obtain ⟨κ, cs⟩ := commuting_integral_family_bound base g hc
  refine ⟨M₀ * M₁, by positivity, fun M hM hd => ?_⟩
  obtain ⟨-, 𝒯, b⟩ := bs M hM (dvd_of_mul_right_dvd hd)
  obtain ⟨c₁, ht⟩ := ht M hM (dvd_of_mul_left_dvd hd)
  obtain ⟨C', integral_base_of_positive_level⟩ := integral_base_of_positive_level nondegenerate_matrix_conditions_hold (finite_bound_of_coefficient_norm coefficient_norm_estimate base (is_term_conditional_prod coefficient_norm_estimate)) (MatrixSubmoduleGeometry.coordinate_reduction_hom MatrixSubmoduleGeometry.exists_box_divisor_of_rational_span) g M c 𝒯 b hM
  have sum_imaginary_smul_eq : IsIntegral ℚ _ := ((exponential_is_primitive_root hM).isIntegral (by positivity)).tower_top
  have := adjoin.finiteDimensional sum_imaginary_smul_eq
  refine ⟨(Module.finrank ℚ ℚ⟮ex (1 / (8 * M ^ 2))⟯ * C' * 3 + ((2 * C + 1 + 1) * (g + g) ^ 4 + κ) + 2) * c₁,
    fun τ hτ N U hU hs => ?_⟩
  obtain ⟨f, f1, f2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ ((fun A : upper_half_plane_relation g ℤ => A.map (Int.cast : ℤ → ℝ)) '' U)
  choose V v1 v2 using f1
  have hm := (Submodule.span ℝ ((fun A : upper_half_plane_relation g ℤ => A.map (Int.cast : ℤ → ℝ)) '' U)).finrank_le
  rw [← f2, ← funext v2] at hs
  clear v2 f2 f
  generalize Module.finrank ℝ (Submodule.span ℝ ((fun A : upper_half_plane_relation g ℤ => A.map (Int.cast : ℤ → ℝ)) '' U)) = m at hm V v1 hs
  have p : ModularBranchData N τ V := ⟨hτ, fun k => ⟨show _ = _ from to_real_of_int (V k) ▸ (hU _ (v1 k)).2.1, (hU _ (v1 k)).2.2⟩, fun A hA =>
    (Commute.span_left (by
      rintro _ ⟨k, rfl⟩
      rw [to_real_of_int]
      exact (real_matrix_of_int_mul_3 _ _).symm.trans ((congrArg real_matrix_of_int (hA k).symm).trans (real_matrix_of_int_mul_3 _ _))) _ hs).eq⟩
  have valuation_nat_eq_one_of_comap_eq : ∀ k l, V k * V l = V l * V k := fun k l => (hU _ (v1 k)).1 _ (v1 l)
  obtain ⟨S, s1, s2⟩ := T.count_1 (ι := Fin m × power_series_order_ideal g × power_series_order_ideal g) (C * (N + 1))
    (fun d (σ : WittCoordinateLift g) => ModularBranchData N σ fun k => Matrix.of fun i j => d (k, i, j)) fun d p q hp hq => hq.paired_splitting_comparison hp
  obtain ⟨k₁, shifted_commutator_sandwich_eq_zero, mul_106⟩ := integral_base_of_positive_level τ _ S this (mem_adjoin_simple_self _ _) fun σ _ => by
    obtain ⟨τ', u, mk, -⟩ := g1 M₂ dot_product_singleton_words dvd_rfl σ τ hτ
    obtain ⟨γ, r⟩ := pow_100 τ' mk.tgt
    obtain ⟨u', -, exists_uniform_adjoint_residual_bound⟩ := (number_field_prime_condition_16.differential_property_of_coeff_norm coefficient_norm_estimate g σ τ τ' u mk).1
    obtain ⟨V', p'⟩ := p.trdeg_of_independent_coordinate_polynomials mk.tgt exists_uniform_adjoint_residual_bound (fun n hn => (mk.mul n hn).imp fun _ h => h.2) fun φ => T.matrix_relation_of_modular_compatibility (number_field_prime_condition_16.differential_property_of_coeff_norm coefficient_norm_estimate) mk
    obtain ⟨V'', p''⟩ := p'.trdeg_of_independent_coordinate_polynomials r.1 (fun n _ => (symplectic_congruences γ n).1) (fun n _ => ⟨1, (symplectic_congruences γ n).2.1⟩) fun φ h =>
      ⟨_, exists_alg_equiv_of_fixed_values γ mk.tgt h, fun n _ => (symplectic_congruences γ n).2.2 φ⟩
    exact ⟨τ', u, γ, mk, s2 (fun q => V'' q.1 q.2.1 q.2.2) _ (fun q => en _ _ N r (p''.en _).1 (p''.en _).2 _ _) p''⟩
  obtain ⟨γ, r⟩ := pow_100 τ hτ
  obtain ⟨N', n1, power_growth_estimate_of_le_pow⟩ := cs _ m (fun k => γ.1 * V k * γ⁻¹.1) N r (fun k => ⟨exists_alg_equiv_of_fixed_values γ hτ (p.en k).1, le_of_eq_of_le (by
      rw [descent_eq_neg_trace, descent_eq_neg_trace, exists_ring_hom_extension_of_integral_injective fun n _ => congruent_at_prime_intertwine (symplectic_congruences γ n).2.1 (symplectic_congruences γ n).1 ((symplectic_congruences γ n).2.2 _) ((symplectic_congruences γ n).2.2 _)]) (p.en k).2⟩)
    (fun k l => by
      linear_combination (norm := noncomm_ring) γ.1 * (V k * T.inverse_product_iterate_bound γ * V l - V l * T.inverse_product_iterate_bound γ * V k + valuation_nat_eq_one_of_comap_eq k l) * γ⁻¹.1) (by
      rw [T.symplectic_action_mem_and_intertwine nondegenerate_matrix_conditions_hold γ hτ]
      refine Submodule.mem_comap (f := LinearMap.mulRight ℝ (real_matrix_of_int γ⁻¹.1) ∘ₗ LinearMap.mulLeft ℝ (real_matrix_of_int γ.1)).1
        (Submodule.span_le.2 ?_ hs)
      rintro _ ⟨k, rfl⟩
      exact Submodule.subset_span ⟨k, (real_matrix_of_int_mul_3 _ _).trans (congrArg (· * _) (real_matrix_of_int_mul_3 _ _))⟩)
  replace n1 := (level_subgroup_of_matrix_and_polynomial nondegenerate_matrix_conditions_hold continuous_polynomial_condition_holds_1 g γ⁻¹ _).1 _ n1
  obtain ⟨l1, exists_square_decomposition_of_quartic, exi_119, exists_affine_fourth_power_repr⟩ := nondegenerate_matrix_conditions_hold g
  rw [l1, l1, ← ((exists_affine_fourth_power_repr _ (exists_square_decomposition_of_quartic γ).1).2 τ hτ).2.2 _ (exists_square_decomposition_of_quartic γ⁻¹).1, ← T.germ_value_mul, T.inverse_product_iterate_bound, extension_map_one, (exi_119 τ).1] at n1
  obtain ⟨-, s, s0, hs⟩ | ⟨𝔫, X, x0, x1, deformed_anticommutator, -⟩ := ht τ k₁ N' shifted_commutator_sandwich_eq_zero n1
  · refine ⟨Function.ne_iff.2 (exists_evaluation_ne_zero_1 b hτ), s, s0, fun i => W.IntegralLinearIndependence.mono (hs i).2 ?_⟩
    have is_compatible_lie_extension : (0 : ℝ) ≤ N := N.cast_nonneg
    have deformed_anticommutator : (2 : ℝ) ≤ N + 2 := by linarith
    have eta_100 : 0 ≤ Real.log (3 * N') := by exact_mod_cast Real.log_natCast_nonneg (3 * N')
    refine T.up deformed_anticommutator (by positivity) (le_trans ?_ (map_pow_and_aeval_of_map_mul_right _ _ deformed_anticommutator)) _
    have mixed_anticommutator_eq_scaled_delta : (S.card : ℝ) ≤ (N + 2) ^ ((2 * C + 1 + 1) * (g + g) ^ 4) := by
      have : S.card ≤ ((2 * C + 1) * (N + 2) ^ 1) ^ (g + g) ^ 4 := s1.trans ((Nat.pow_le_pow_left (by nlinarith) _).trans
        (Nat.pow_le_pow_right (by positivity) (by
          simp only [Module.finrank_matrix, Module.finrank_self, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] at hm ⊢
          nlinarith [Nat.mul_le_mul_right ((g + g) * (g + g)) hm])))
      rw [pow_mul]
      exact le_trans (by exact_mod_cast this) (pow_le_pow_left₀ (by positivity) (map_pow_and_aeval_of_map_mul_right (2 * C + 1) 1 deformed_anticommutator) _)
    have y2 : Real.log (3 * N') ≤ 3 * (N + 2) ^ κ := (Real.log_le_self (by positivity)).trans (by linarith)
    refine (mul_le_mul (Nat.cast_le.2 mul_106) y2 eta_100 (by positivity)).trans ?_
    rw [pow_add]
    push_cast
    refine le_of_le_of_eq (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left mixed_anticommutator_eq_scaled_delta C'.cast_nonneg)
      (Nat.cast_nonneg _)) (by positivity)) (by ring)
  · obtain ⟨𝔞, -, a2, a3⟩ := abel valuation_nat_eq_one_of_comap_eq hs
    have le := deformed_anticommutator.trans (((exponential_coordinate_list_holds g).2.2.2.2 τ hτ).2 𝔞 a2)
    refine absurd (eq_bot_iff.2 fun A hA => Submodule.span_le (p := ⊥).2 ?_ (x1 hA)) x0
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact a3 x (le hx) y (le hy)

end finite_scale_index.polynomial_differentiation_condition_1.T
