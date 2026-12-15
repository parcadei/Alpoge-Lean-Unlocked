import P.FiniteMatrixCondition_M19929
import P.ProjectiveFieldBoundsForMatrixSubgroup_M10278
import P.PolynomialMatrixCriterion_M49751
import P.PolynomialSpecializationConditionHolds_M60207
import P.IntegralBaseOfPositiveLevel_M92028

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.finite_place_chordal_distance_properties.T
open Matrix Complex Filter Topology Kronecker
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

section
variable {κ : Type} [Fintype κ] [DecidableEq κ]


theorem exists_differential_height_constant {c : ℝ} (hc : 0 < c) {R₀ : ℕ} (hR : PolynomialMatrix_4.ContainsSpecialLinear_1 R₀) (hκ : Fintype.card κ ≤ R₀) (hcR : c⁻¹ ≤ R₀) :
    ∃ C : ℝ, C ≤ PolynomialMatrix_4.E 5 R₀ ∧ ∀ (Q : Matrix κ κ ℝ) χ
    (A : Matrix κ κ ℤ) (ε ν : ℝ), DifferentialHeightData c Q χ → 0 < ν → (real_matrix_of_int A)ᵀ * Q = ε • (Q * real_matrix_of_int A) →
    ε * (real_matrix_of_int A * real_matrix_of_int A).trace ≤ ν → ∀ i j, |(A i j : ℝ)| ≤ C * ν := by
  obtain ⟨C, evr_100, H⟩ := polynomial_specialization_condition_holds_6 κ c hc R₀ hR hκ hcR
  obtain ⟨_, -, -, H'⟩ := matrix_finiteness_holds κ c hc R₀ hR hκ hcR
  refine ⟨C, evr_100, fun Q χ A ε ν w hν h1 h2 => ?_⟩
  have u := (isUnit_iff_isUnit_det _).1 (H' Q χ w).1.isUnit
  refine H Q χ ν {A} w hν (fun B hB => ?_) A rfl ?_
  · rwa [hB, h1, trace_mul_comm, smul_mul_assoc, mul_smul_comm, mul_assoc,
      nonsing_inv_mul_cancel_left _ _ u, trace_smul]
  · rw [mul_assoc, h1, mul_smul_comm, nonsing_inv_mul_cancel_left _ _ u]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨A, rfl, rfl⟩)

theorem exists_matrix_entry_bound_of_trace_le (mul_vec_eq_zero_of_det_ne_zero : TypeARootRelations) {c : ℝ} (hc : 0 < c) {R₀ : ℕ} (hR : PolynomialMatrix_4.ContainsSpecialLinear_1 R₀) (hκ : Fintype.card (κ ⊕ κ) ≤ R₀) (hcR : c⁻¹ ≤ R₀) :
    ∃ C : ℝ, C ≤ PolynomialMatrix_4.E 5 R₀ ∧ ∀ (Q Q' : Matrix κ κ ℝ) χ χ'
    (B B' : Matrix κ κ ℤ) (ν : ℝ), DifferentialHeightData c Q χ → DifferentialHeightData c Q' χ' → 0 < ν → Q * real_matrix_of_int B' = (Q' * real_matrix_of_int B)ᵀ →
    2 * (real_matrix_of_int B' * real_matrix_of_int B).trace ≤ ν → ∀ i j, |(B i j : ℝ)| ≤ C * ν := by
  obtain ⟨C, evr_100, H⟩ := exists_differential_height_constant (κ := κ ⊕ κ) hc hR hκ hcR
  refine ⟨C, evr_100, fun Q Q' χ χ' B B' ν w w' hν h1 h2 i j => ?_⟩
  have e : real_matrix_of_int (fromBlocks 0 B' B 0) = fromBlocks 0 (real_matrix_of_int B') (real_matrix_of_int B) 0 := by
    simp [real_matrix_of_int, fromBlocks_map]
  have h3 := congrArg transpose h1
  rw [transpose_transpose, transpose_mul, w.1.eq] at h3
  rw [transpose_mul, w'.1.eq] at h1
  refine H _ _ (fromBlocks 0 B' B 0) 1 ν ((mul_vec_eq_zero_of_det_ne_zero κ κ c Q χ hc w).2 Q' χ' w').2 hν
    (by simp [e, fromBlocks_transpose, fromBlocks_multiply, h1, h3]) ?_ (.inr i) (.inl j)
  rw [e, fromBlocks_multiply, show ∀ a b c d : Matrix κ κ ℝ, (fromBlocks a b c d).trace =
    a.trace + d.trace from fun _ _ _ _ => Fintype.sum_sum_type _]
  simpa [trace_mul_comm (real_matrix_of_int B), two_mul] using h2

end

theorem exists_differential_height_data (mul_vec_eq_zero_of_det_ne_zero : TypeARootRelations) {c : ℝ} (hc : 0 < c) {R₀ : ℕ} (hR : PolynomialMatrix_4.ContainsSpecialLinear_1 R₀) (hκ : g ≤ R₀) (hcR : c⁻¹ ≤ R₀) :
    ∃ c' : ℝ, c'⁻¹ ≤ PolynomialMatrix_4.E 4 R₀ ∧ 0 < c' ∧ ∀ τ : WittCoordinateLift g,
    Med_100 c τ → ∃ χ, DifferentialHeightData c' (finite_type_of_open_fiber_point τ ⊗ₖ (finite_type_of_open_fiber_point τ)⁻¹) χ := by
  obtain ⟨a, evr_100, ha, H⟩ := polynomial_matrix_criterion_2 g c hc R₀ hR hκ hcR
  obtain ⟨b, blm_100, hb, H'⟩ := matrix_finiteness_holds (power_series_order_ideal g) a ha _ (hR.E 2) (PolynomialMatrix_4.up (PolynomialMatrix_4.card_order_ideal_le hR hκ)) evr_100
  rw [PolynomialMatrix_4.exp_iterate_add] at blm_100
  have := lt_min ha hb
  exact ⟨_, PolynomialMatrix_4.le_succ_iterate_of_abs_le (k := 3) hR (by have := PolynomialMatrix_4.inv_min_le (PolynomialMatrix_4.le_exp_bound_of_le (k := 3) evr_100) (PolynomialMatrix_4.le_exp_bound_of_le blm_100); repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | exact PolynomialMatrix_4.abs_le_iterate.exists_sqrt_congr_or_neg (by with_reducible assumption) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters),
    pow_pos this 2, fun τ h => ⟨_, ((mul_vec_eq_zero_of_det_ne_zero _ _ _ _ _ this ((mul_vec_eq_zero_of_det_ne_zero _ Unit _ _ _ ha (H τ h).1).1 _ this
    (min_le_left _ _))).2 _ _ ((mul_vec_eq_zero_of_det_ne_zero _ Unit _ _ _ hb (H' _ _ (H τ h).1).2).1 _ this (min_le_right _ _))).1⟩⟩

theorem matrix_condition_of_root_relations (h1 : coefficientNorm_1) (h2 : nondegenerate_matrix_conditions) (h5 : lie_trace_nondegeneracy) (mul_vec_eq_zero_of_det_ne_zero : TypeARootRelations) : conjugated_matrix_entry_quadratic_bound := fun g c hc R₀ hR hκ hcR => by
  obtain ⟨c', evr_100, hc', w⟩ := exists_differential_height_data (g := g) mul_vec_eq_zero_of_det_ne_zero hc hR hκ hcR
  obtain ⟨C, blm_100, H⟩ := exists_matrix_entry_bound_of_trace_le (κ := power_series_order_ideal g × power_series_order_ideal g) mul_vec_eq_zero_of_det_ne_zero hc' (hR.E 4) (PolynomialMatrix_4.up (PolynomialMatrix_4.period_index_size_le hR hκ)) evr_100
  rw [PolynomialMatrix_4.exp_iterate_add] at blm_100
  refine ⟨C * (2 * (Fintype.card (power_series_order_ideal g × power_series_order_ideal g) + 1)), PolynomialMatrix_4.mul_le_succ_bound (k := 11) hR (PolynomialMatrix_4.le_exp_bound_of_le blm_100) (by positivity) (by have := PolynomialMatrix_4.up (k := 11) (PolynomialMatrix_4.card_order_ideal_pair_le hR hκ); repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | exact PolynomialMatrix_4.abs_le_iterate.exists_sqrt_congr_or_neg (by with_reducible assumption) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters),
    fun 𝔫 𝔷 τ τ' γ D v r hn hz hc hw r' p a b i j => ?_⟩
  clear evr_100 blm_100 hcR hκ hR
  obtain ⟨χ, tez_100⟩ := w τ r
  obtain ⟨χ', twm_100⟩ := w _ r'
  obtain ⟨q0, -, -, -, -, q⟩ := h5 g 𝔷 τ hz
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, -⟩ : (∀ Y, cont_diff_at_complex_linear_apply (real_matrix_of_int v) Y ∈ derivation_residue_set 𝔷) ∧ (∀ Y ∈ derivation_residue_set 𝔷, cont_diff_at_complex_linear_apply (real_matrix_of_int v) Y = (D : ℝ) • Y) ∧
    (∀ Y Z, (cont_diff_at_complex_linear_apply (real_matrix_of_int v) Y * Z).trace = (Y * cont_diff_at_complex_linear_apply (real_matrix_of_int v) Z).trace) ∧ _ := q D v p
  have padic_field_derivation : (0 : ℝ) < D := Nat.cast_pos.2 p.1
  have exists_bounded_integer_kernel_generators : ∀ P Q : upper_half_plane_relation g ℤ, real_matrix_of_int (P ⊗ₖ Qᵀ) = real_matrix_of_int P ⊗ₖ (real_matrix_of_int Q)ᵀ := fun P Q =>
    Matrix.ext fun _ _ => Int.cast_mul _ _
  have ist_101 := real_matrix_inv_mul γ
  have := H _ _ χ χ' (γ.1 ⊗ₖ γ⁻¹.1ᵀ * v) (v * γ⁻¹.1 ⊗ₖ γ.1ᵀ)
    (2 * (Fintype.card (power_series_order_ideal g × power_series_order_ideal g) + 1) * D ^ 2) tez_100 twm_100 (by positivity) (eq_transpose_of_trace_pairing fun Y Z => ?_) ?_
    (i, j) (a, b)
  · rwa [← matrix_action_single_1 (γ.1 ⊗ₖ γ⁻¹.1ᵀ * v), mul_mem_of_gap_induction, kronecker_apply_1, transpose_transpose, ← mul_assoc C] at this
  · simp only [real_matrix_of_int_mul_3, exists_bounded_integer_kernel_generators, mul_mem_of_gap_induction, kronecker_apply_1, transpose_transpose]
    rw [exists_spanning_families_of_power_bound h1 r.1 (specialization_of_upper_half_plane hz.2.1 (bracket_quadratic_form_le _)), exists_spanning_families_of_power_bound h1 r'.1 (place_specialization_mul_1 γ (specialization_of_upper_half_plane hz.2.1 (bracket_quadratic_form_le _))), symplectic_action_mem_and_intertwine h2 γ hw.1]
    have k : ∀ W ∈ derivation_residue_set 𝔷, (complex_of_rooted_direction_system τ' - complex_of_rooted_direction_system τ) * W = W * (complex_of_rooted_direction_system τ' - complex_of_rooted_direction_system τ) := fun W hW => ad_mul_vec_eq_zero_of_mem (fun B hB =>
      (ad_mul_vec_eq_zero_of_mem (fun A hA => by rw [← to_real_mul, ← to_real_mul, hc A hA B hB]) hw.2).symm) hW
    have shifted_commutator_sandwich_eq_zero : ∀ W ∈ derivation_residue_set 𝔷, complex_of_rooted_direction_system τ' * W * complex_of_rooted_direction_system τ' = complex_of_rooted_direction_system τ * W * complex_of_rooted_direction_system τ := fun W hW => by
      have j := ((h1 g).1 τ r.1).1
      have j' := ((h1 g).1 τ' hw.1).1
      refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
      simp only [two_smul]
      linear_combination (norm := noncomm_ring) (j' - j) * W + W * (j' - j) - complex_of_rooted_direction_system τ' * k W hW +
        k W hW * complex_of_rooted_direction_system τ' - k _ (ad_stable_of_generators hz hW)
    have mul_106 : ∀ Y Z, D * (complex_of_rooted_direction_system τ * cont_diff_at_complex_linear_apply (real_matrix_of_int v) Y * complex_of_rooted_direction_system τ * Z).trace =
        (complex_of_rooted_direction_system τ * cont_diff_at_complex_linear_apply (real_matrix_of_int v) Y * (complex_of_rooted_direction_system τ * cont_diff_at_complex_linear_apply (real_matrix_of_int v) Z)).trace := fun Y Z => by
      rw [← mul_assoc, ← eva_104, definable_formula_exists_arrays _ (q0 _ (bracket_quadratic_form_le Y)), smul_mul_assoc, trace_smul, smul_eq_mul]
    refine mul_left_cancel₀ padic_field_derivation.ne' ?_
    rw [mul_106, trace_mul_comm, ← mul_106, ← shifted_commutator_sandwich_eq_zero _ (bracket_quadratic_form_le Y), ← mul_assoc _ _ (real_matrix_of_int γ.1), trace_mul_comm]
    simp only [← mul_assoc, show ∀ x, x * real_matrix_of_int γ⁻¹.1 * real_matrix_of_int γ.1 = x from fun x => by
      rw [mul_assoc, ist_101, mul_one]]
  · have e : real_matrix_of_int v * real_matrix_of_int v = (D : ℝ) • real_matrix_of_int v := Matrix.ext fun p q => by
      rw [← matrix_action_single_1 (real_matrix_of_int v * real_matrix_of_int v), mul_mem_of_gap_induction, definable_formula_exists_arrays _ (bracket_quadratic_form_le _), Matrix.smul_apply, matrix_action_single_1, Matrix.smul_apply]
    have := exists_idempotent_of_prime_components (P := (D : ℝ)⁻¹ • real_matrix_of_int v) (by
      rw [smul_mul_assoc, mul_smul_comm, e, inv_smul_smul₀ padic_field_derivation.ne'])
    rw [trace_smul, smul_eq_mul, inv_mul_le_iff₀ padic_field_derivation] at this
    rw [real_matrix_of_int_mul_3, real_matrix_of_int_mul_3, exists_bounded_integer_kernel_generators, exists_bounded_integer_kernel_generators, mul_assoc (real_matrix_of_int v), ← mul_assoc _ _ (real_matrix_of_int v), ← mul_kronecker_mul,
      ← transpose_mul, ist_101, transpose_one, one_kronecker_one, one_mul, e, trace_smul, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left this padic_field_derivation.le]

theorem exists_bounded_matrix_exponent (h1 : coefficientNorm_1) (h3 : period_coordinate_list) (h4 : exponential_coordinate_list) (d1 : integral_extension_condition_3) (determinant_product_equations_of_fintype : MatrixSubmoduleGeometry.projective_field_bounds_for_matrix_subgroups) (determinant_bounds_of_local_subgroups : finite_matrix_condition_3) {c : ℝ} (hc : 0 < c)
    {R₀ : ℕ} (hR : PolynomialMatrix_4.ContainsSpecialLinear_1 R₀) (hκ : g ≤ R₀) (hcR : c⁻¹ ≤ R₀) :
    ∃ a : ℕ, a ≤ PolynomialMatrix_4.E 14 R₀ ∧ ∀ (𝔫 : Lie g) τ (X : ℕ) (x : ℝ), X + 2 ≤ x → Med_100 c τ → lie_subspace_compatible 𝔫 τ → subalgebra_compatibility (optional_place_transition 𝔫) X →
    ∃ (𝔷 : Lie g) (D : ℕ), lie_subspace_compatible 𝔷 τ ∧ (∀ A ∈ 𝔫, ∀ B ∈ 𝔷, A * B = B * A) ∧
      (∀ Y, PlaceSpecialization Y → (∀ A ∈ 𝔫, Y * toR A = toR A * Y) → Y ∈ derivation_residue_set 𝔷) ∧ subalgebra_compatibility (optional_place_transition 𝔷) D ∧ D ≤ x ^ a := by
  obtain ⟨κ, h_le_6287, H⟩ := determinant_bounds_of_local_subgroups g c hc R₀ hR hκ hcR
  obtain ⟨b, h_le_977, Z⟩ := determinant_product_equations_of_fintype (power_series_order_ideal g) _ (hR.E 1) (PolynomialMatrix_4.card_order_ideal_le hR hκ)
  rw [PolynomialMatrix_4.exp_iterate_add] at h_le_977
  obtain ⟨-, ⟨𝔰, s1, s2⟩, -, mul_vec_eq_zero_of_det_ne_zero, -⟩ := h4 g
  refine ⟨(((κ + 2) * b + 2) * b + 2) * κ, PolynomialMatrix_4.con_101 (k := 13) hR (by have := PolynomialMatrix_4.up (k := 13) h_le_977; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | exact PolynomialMatrix_4.abs_le_iterate.exists_sqrt_congr_or_neg (by with_reducible assumption) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters),
    fun 𝔫 τ X x hx r n d => ?_⟩
  clear h_le_6287 h_le_977 hcR hκ hR
  obtain ⟨𝔷, map_zeta_ratio_inv_action, unit_equation_ratio_height_le⟩ := mul_vec_eq_zero_of_det_ne_zero (optional_place_transition 𝔫)
  have n' : lie_subspace_compatible (𝔰 ⊓ 𝔷) τ := ⟨r.1, fun A hA => (s1 A).1 hA.1, fun A hA => (derivation_residue_inf h4 _ _).ge
    ⟨((h3 g).2.2 𝔰).2.2.1 _ ((s2 _).2 ((h1 g).1 τ r.1).2.1) _ (mem_real_span_of_rational_duals hA.1), (unit_equation_ratio_height_le _).2 fun B hB => by
      have k := (unit_equation_ratio_height_le _).1 (mem_real_span_of_rational_duals hA.2)
      linear_combination (norm := noncomm_ring) complex_of_rooted_direction_system τ * k B hB - k B hB * complex_of_rooted_direction_system τ -
        ad_mul_vec_eq_zero_of_mem k (n.2.2 B hB)⟩⟩
  obtain ⟨-, a1, a2⟩ := Z ((X + 2) ^ κ) (by positivity)
  obtain ⟨D, evr_100, blm_100⟩ := (H _ τ n').2 _ (by positivity) ((Z (((X + 2) ^ κ + 2) ^ b)
    (by positivity)).2.2 𝔰.toSubmodule 𝔷.toSubmodule (by
      convert a1 _ (d1 g).1 using 1
      refine Set.ext fun A => (s1 A).trans ?_
      change _ ↔ Aᵀ * exists_derivation_over_algebraic_extension _ + exists_derivation_over_algebraic_extension _ * A = 0
      rw [← zero_sub, matrix_extension_sub, map_symplectic_form_rat_1, show exists_derivation_over_algebraic_extension (0 : upper_half_plane_relation g ℤ) = 0 from Matrix.map_zero _ Int.cast_zero,
        zero_sub, mul_neg, neg_mul, ← neg_add, neg_eq_zero, PlaceSpecialization]) (by
      convert (a2 𝔫.toSubmodule ⊥ ((H 𝔫 τ n).1 X r d) fun A (hA : A = 0) => hA ▸ zero_mem _).2.2 using 1
      exact Set.ext fun A => (map_zeta_ratio_inv_action A).trans (forall₂_congr fun B _ => sub_eq_zero.symm))).2.1
  have deformed_anticommutator : 2 ≤ x := le_trans (le_add_of_nonneg_left X.cast_nonneg) hx
  exact ⟨_, D, n', fun A hA B hB => ((map_zeta_ratio_inv_action B).1 hB.2 A hA).symm, fun Y mixed_anticommutator_eq_scaled_delta y2 => (derivation_residue_inf h4 _ _).ge
    ⟨(s2 Y).2 mixed_anticommutator_eq_scaled_delta, (unit_equation_ratio_height_le Y).2 y2⟩, evr_100, blm_100.trans (up deformed_anticommutator (by positivity) (up deformed_anticommutator (by positivity)
      (up deformed_anticommutator (by positivity) (pow_le_pow_left₀ (by positivity) hx κ) b) b) κ)⟩

theorem local_subgroup_determinant_estimate (h1 : coefficientNorm_1) (h2 : nondegenerate_matrix_conditions) (h3 : period_coordinate_list) (h4 : exponential_coordinate_list) (h5 : lie_trace_nondegeneracy) (h_loc_102 : polynomial_continuity_condition_17) (hlo_156 : lie_normalizer_reduction_2) (h12 : continuous_polynomial_condition_36)
    (separating_coordinates_smul : PolynomialMatrix_4.arithmetic_analytic_condition_1) (d1 : integral_extension_condition_3) (determinant_product_equations_of_fintype : MatrixSubmoduleGeometry.projective_field_bounds_for_matrix_subgroups) (determinant_bounds_of_local_subgroups : finite_matrix_condition_3) (ta : conjugated_matrix_entry_quadratic_bound) (tb : analytic_subfield_condition_1) : matrix_finset_bound_1 :=
    fun g c hc R₀ hR hκ hcR => by
  obtain ⟨a, h_ne_zero_720, Ha⟩ := exists_bounded_matrix_exponent (g := g) h1 h3 h4 d1 determinant_product_equations_of_fintype determinant_bounds_of_local_subgroups hc hR hκ hcR
  obtain ⟨C1, h_le_6287, H1⟩ := ta g c hc R₀ hR hκ hcR
  obtain ⟨card_common_zeros_le_of_not_dvd, h_le_977, H2⟩ : ∃ C : ℝ, C ≤ PolynomialMatrix_4.E 12 R₀ ∧ PolynomialMatrix_4.matrix_transform_bounds g c C := ⟨_, le_rfl, separating_coordinates_smul g c R₀ hR hκ hc hcR⟩
  obtain ⟨c', h_le_4920, hc', w⟩ := polynomial_matrix_criterion_2 g c hc R₀ hR hκ hcR
  obtain ⟨vanishing_of_many_curve_points_2, h_le_8825, binary_cubic_covariant⟩ := polynomial_specialization_condition_holds_6 (power_series_order_ideal g) c' hc' _ (hR.E 2) (PolynomialMatrix_4.up (PolynomialMatrix_4.card_order_ideal_le hR hκ)) h_le_4920
  rw [PolynomialMatrix_4.exp_iterate_add] at h_le_8825
  obtain ⟨k, h_le_4047, hk⟩ : ∃ k : ℕ, k ≤ PolynomialMatrix_4.E 12 R₀ ∧ max (max C1 card_common_zeros_le_of_not_dvd) (max vanishing_of_many_curve_points_2 1) < 2 ^ k := ⟨_, le_rfl,
    PolynomialMatrix_4.lt_two_pow_of_le (max_le (max_le h_le_6287 h_le_977) (max_le (PolynomialMatrix_4.le_exp_bound_of_le h_le_8825) (inv_one.symm.trans_le (hR.E 12).inv_one_le_of_contains_special_linear)))⟩
  simp only [max_lt_iff] at hk
  let ι := Option ((power_series_order_ideal g × power_series_order_ideal g) × power_series_order_ideal g × power_series_order_ideal g ⊕ (power_series_order_ideal g × power_series_order_ideal g) × power_series_order_ideal g × power_series_order_ideal g ⊕ power_series_order_ideal g × power_series_order_ideal g)
  refine ⟨(k + (a + 1) * 2 + 2) * Fintype.card ι, PolynomialMatrix_4.con_101 (k := 14) hR (by
    simp only [ι, Fintype.card_option, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]; have := PolynomialMatrix_4.up (k := 14) h_le_4047; have := PolynomialMatrix_4.exists_alg_hom_of_relations 14 hκ; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | exact PolynomialMatrix_4.abs_le_iterate.exists_sqrt_congr_or_neg (by with_reducible assumption) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters), fun τ X Y r => ?_⟩
  clear h_ne_zero_720 h_le_6287 h_le_977 h_le_4920 h_le_8825 h_le_4047 hcR hκ hR
  obtain ⟨S, S1, paired_coordinate_locus_1⟩ := count_1 ((X + Y + 2) ^ (k + (a + 1) * 2)) (fun (d : ι → ℤ) (p : WittCoordinateLift g) =>
    ∃ 𝔩, lie_subspace_compatible 𝔩 p ∧ HomogeneousMetricData 𝔩 X (of fun i j => d (some (.inr (.inl (i, j))))) ∧
      ComplexVectorPairData 𝔩 (of fun i j => d (some (.inr (.inr (i, j))))) p ∧ (d none : ℝ) ≠ 0 ∧
      (d none : ℝ) • complex_of_rooted_direction_system p - cont_diff_at_complex_linear_apply (real_matrix_of_int (of fun i j => d (some (.inl (i, j))))) (complex_of_rooted_direction_system τ) ∈ derivation_residue_set 𝔩) (by
    rintro d p q ⟨𝔩, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, closed_pair_orbit_bound⟩ ⟨h_arg_6425, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, -, normal_level_polynomial_bound⟩
    obtain rfl := le_antisymm (tensor_projection_error_le h3 h5 p1 bracket_quadratic_form_le p2 definable_formula_exists_arrays) (tensor_projection_error_le h3 h5 bracket_quadratic_form_le p1 definable_formula_exists_arrays p2)
    refine tb g 𝔩 _ q p bracket_quadratic_form_le ⟨p1.1, ((derivation_residue_set 𝔩).smul_mem_iff transpose_mul_form_eq_form_mul).1 ?_⟩ eva_104 projection_eq_of_bracket_eq_zero
    simpa only [smul_sub, sub_sub_sub_cancel_right] using sub_mem closed_pair_orbit_bound normal_level_polynomial_bound)
  refine ⟨S, S1.trans ?_, fun 𝔫 t τ' γ h d hw p hY r' => ?_⟩
  · rw [pow_mul _ (_ + 2), pow_add _ _ 2]
    refine Nat.pow_le_pow_left ?_ _
    have := Nat.one_le_pow (k + (a + 1) * 2) (X + Y + 2) (by omega)
    have := Nat.mul_le_mul_left ((X + Y + 2) ^ (k + (a + 1) * 2))
      (Nat.pow_le_pow_left (Nat.le_add_left 2 (X + Y)) 2)
    omega
  have first_variable_not_mem_ideal : (0 : ℝ) ≤ X := X.cast_nonneg
  have pol_105 : (0 : ℝ) ≤ Y := Y.cast_nonneg
  obtain ⟨𝔷, D, map_zeta_ratio_inv_action, unit_equation_ratio_height_le, four_tuple_coordinates, h_loc_6351, h_le_5733⟩ := Ha 𝔫 τ X (X + Y + 2) (by linarith) r h.1 d
  obtain ⟨v, complex_coordinate_components⟩ := ((h5 g 𝔷 τ map_zeta_ratio_inv_action).2.2.2.1 D).1 h_loc_6351
  obtain ⟨a1, -, a2⟩ := h12 g _ ((h2 g).2.1 γ).1
  obtain ⟨𝔩, exists_alg_equiv_of_fixed_values⟩ := a1 𝔫
  obtain ⟨-, a3, le_one_sub_inv_mul⟩ := a2 _ _ exists_alg_equiv_of_fixed_values
  have n' := (le_one_sub_inv_mul τ' hw.1).1 ((h_loc_102 g 𝔫 τ h.1).2.1 τ' hw).1
  rw [← (h2 g).1] at n'
  obtain ⟨v', evr_100, blm_100⟩ := H2 𝔩 _ X r' n' (a3 γ rfl X d)
  have p' := complex_pair_conjugate h2 exists_alg_equiv_of_fixed_values hw.1 p
  refine paired_coordinate_locus_1 (fun o => o.elim D (Sum.elim (fun i => (kroneckerMap (· * ·) γ.1 γ⁻¹.1ᵀ * v) i.1 i.2)
    (Sum.elim (fun i => v' i.1 i.2) fun i => (γ.1 * t * γ⁻¹.1) i.1 i.2))) _ ?_
    ⟨𝔩, n', ⟨d.1, blm_100⟩, p', by simpa using h_loc_6351.1.ne', ?_⟩
  · have x1 : (1 : ℝ) ≤ X + Y + 2 := by linarith
    have e1 := le_self_pow₀ x1 a.succ_ne_zero
    have e2 := h_le_5733.trans (pow_le_pow_right₀ x1 a.le_succ)
    have spe_100 := le_self_pow₀ (x1.trans e1) two_ne_zero
    have fin : ∀ {s C y : ℝ}, s ≤ C * y → C < 2 ^ k → 0 ≤ y → y ≤ ((X + Y + 2) ^ (a + 1)) ^ 2 →
        s ≤ ((X + Y + 2) ^ (k + (a + 1) * 2) : ℕ) := fun h0 h1 h2 h3 => h0.trans (by
      push_cast
      rw [pow_add _ k, pow_mul]
      exact mul_le_mul (h1.le.trans (pow_le_pow_left₀ zero_le_two (by linarith) k)) h3 h2
        (by positivity))
    rintro (_ | ⟨i, j⟩ | ⟨i, j⟩ | ⟨i, j⟩)
    · exact fin (by simp) hk.2.2 D.cast_nonneg (e2.trans spe_100)
    · refine fin ?_ hk.1.1 (sq_nonneg _) (pow_le_pow_left₀ D.cast_nonneg e2 2)
      have := H1 𝔫 𝔷 τ τ' γ D v r h.1 map_zeta_ratio_inv_action unit_equation_ratio_height_le hw r' complex_coordinate_components j.1 j.2 i.1 i.2
      rwa [← transpose_transpose γ⁻¹.1, ← kronecker_apply_1, ← mul_mem_of_gap_induction, matrix_action_single_1] at this
    · exact fin (evr_100 i j) hk.1.2 (sq_nonneg _) (pow_le_pow_left₀ first_variable_not_mem_ideal (le_trans (by linarith) e1) 2)
    · have u := (isUnit_iff_isUnit_det _).1 ((h1 g).1 _ r'.1).2.2.1.isUnit
      have s : _ = _ := specialization_of_upper_half_plane n'.2.1 (mem_real_span_of_rational_duals p'.1)
      have s' := p'.2 _ p'.1 rfl
      rw [to_real_of_int] at s s'
      have e : (real_matrix_of_int (γ.1 * t * γ⁻¹.1))ᵀ * finite_type_of_open_fiber_point (arithmeticAction_1 γ.1 τ') =
          -(finite_type_of_open_fiber_point (arithmeticAction_1 γ.1 τ') * real_matrix_of_int (γ.1 * t * γ⁻¹.1)) := by
        rw [finite_type_of_open_fiber_point]
        linear_combination (norm := noncomm_ring) -(s * complex_of_rooted_direction_system (arithmeticAction_1 γ.1 τ')) - J (Fin g) ℝ * s'
      refine fin (binary_cubic_covariant _ _ (Y + 1) {γ.1 * t * γ⁻¹.1} (w _ r').1 (by linarith) (fun B hB => ?_) _ rfl ?_ i j)
        hk.2.1 (by linarith) (le_trans (by linarith) (e1.trans spe_100))
      · rw [hB, e, trace_mul_comm, neg_mul, mul_neg, mul_assoc (finite_type_of_open_fiber_point _), nonsing_inv_mul_cancel_left _ _ u,
          ← real_matrix_of_int_mul_3, trace_neg, ← to_real_of_int, trace_to_real_1, trace_extension, ← mul_assoc, trace_mul_comm]
        simp only [← mul_assoc, inverse_product_iterate_bound, one_mul, show ∀ x, x * γ⁻¹.1 * γ.1 = x from fun x => by
          rw [mul_assoc, inverse_product_iterate_bound, mul_one]]
        exact_mod_cast ((neg_le_abs _).trans hY).trans (Int.le_add_one le_rfl)
      · rw [mul_assoc _ _ (finite_type_of_open_fiber_point _), e, mul_neg, nonsing_inv_mul_cancel_left _ _ u]
        exact neg_mem (Submodule.subset_span ⟨_, rfl, rfl⟩)
  · change ((D : ℤ) : ℝ) • _ - cont_diff_at_complex_linear_apply (real_matrix_of_int (kroneckerMap (· * ·) γ.1 γ⁻¹.1ᵀ * v)) _ ∈ _
    rw [real_matrix_of_int_mul_3, mul_mem_of_gap_induction, show real_matrix_of_int (kroneckerMap (· * ·) γ.1 γ⁻¹.1ᵀ) = kroneckerMap (· * ·) (real_matrix_of_int γ.1)
      (real_matrix_of_int γ⁻¹.1)ᵀ from Matrix.ext fun _ _ => Int.cast_mul _ _, kronecker_apply_1, transpose_transpose,
      symplectic_action_mem_and_intertwine h2 γ hw.1, ← smul_mul_assoc, ← mul_smul_comm, ← sub_mul, ← mul_sub, Int.cast_natCast]
    refine conjugate_mem_residue_set exists_alg_equiv_of_fixed_values ?_
    simpa only [smul_sub, sub_add_sub_cancel] using add_mem (Submodule.smul_mem _ (D : ℝ) hw.2)
      (exists_common_exceptional_integer h1 h5 hlo_156 h map_zeta_ratio_inv_action unit_equation_ratio_height_le four_tuple_coordinates complex_coordinate_components)

theorem exists_bounded_matrix_exponent_1 (h4 : exponential_coordinate_list) (h_loc_102 : polynomial_continuity_condition_17) (h_loc_5274 : small_range_lie_subspace_laws) (determinant_product_equations_of_fintype : MatrixSubmoduleGeometry.projective_field_bounds_for_matrix_subgroups) (determinant_bounds_of_local_subgroups : finite_matrix_condition_3) {c : ℝ} (hc : 0 < c)
    {R₀ : ℕ} (hR : PolynomialMatrix_4.ContainsSpecialLinear_1 R₀) (hκ : g ≤ R₀) (hcR : c⁻¹ ≤ R₀) :
    ∃ κ : ℕ, κ ≤ PolynomialMatrix_4.E 14 R₀ ∧ ∀ (𝔫 : Lie g) τ τ₁ X N₁, Med_100 c τ₁ → lie_subspace_compatible 𝔫 τ → 𝔫 ≤ subobject_of_weighted_submodule τ → τ₁ ∈ analytic_sequence_of_auxiliary_hypotheses 𝔫 τ → subalgebra_compatibility (optional_place_transition 𝔫) X →
      BoundedCoefficientFamily τ₁ N₁ → ∃ N, BoundedCoefficientFamily τ N ∧ N ≤ (X + N₁ + 2) ^ κ := by
  obtain ⟨κ, h_le_6287, H⟩ := determinant_bounds_of_local_subgroups g c hc R₀ hR hκ hcR
  obtain ⟨b, h_le_977, Z⟩ := determinant_product_equations_of_fintype (power_series_order_ideal g) _ (hR.E 1) (PolynomialMatrix_4.card_order_ideal_le hR hκ)
  rw [PolynomialMatrix_4.exp_iterate_add] at h_le_977
  refine ⟨(((κ + 2) * b + κ + 2) * b + κ + 2) * κ, PolynomialMatrix_4.con_101 (k := 13) hR (by have := PolynomialMatrix_4.up (k := 13) h_le_977; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | exact PolynomialMatrix_4.abs_le_iterate.exists_sqrt_congr_or_neg (by with_reducible assumption) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters),
    fun 𝔫 τ τ₁ X N₁ r n hm hw d ⟨𝔨, ⟨a1, a2⟩, d'⟩ => ?_⟩
  clear h_le_6287 h_le_977 hcR hκ hR
  have n1 := ((h_loc_102 g 𝔫 τ n).2.1 τ₁ hw).1
  have key : ∀ x ∈ 𝔫.toSubmodule ⊔ (𝔨 ⊓ 𝔫.normalizer).toSubmodule,
      ∀ y ∈ 𝔫.toSubmodule ⊔ (𝔨 ⊓ 𝔫.normalizer).toSubmodule, ∃ a ∈ 𝔫, ∃ b ∈ 𝔨 ⊓ 𝔫.normalizer,
        ∃ b' ∈ 𝔨 ⊓ 𝔫.normalizer, x * y - y * x = a + (b * b' - b' * b) := fun x hx y hy => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hy
    refine ⟨_, sub_mem (add_mem (𝔫.lie_mem ha ha') ((𝔫.mem_normalizer_iff b).1 hb.2 a' ha'))
      ((𝔫.mem_normalizer_iff b').1 hb'.2 a ha), b, hb, b', hb', ?_⟩
    simp only [Ring.lie_def]
    noncomm_ring
  let 𝔥 : Lie g := { 𝔫.toSubmodule ⊔ (𝔨 ⊓ 𝔫.normalizer).toSubmodule with
    lie_mem' := fun {x y} hx hy => by
      obtain ⟨a, ha, b, hb, b', hb', e⟩ := key x hx y hy
      exact Submodule.mem_sup.2 ⟨a, ha, _, (𝔨 ⊓ 𝔫.normalizer).lie_mem hb hb', e.symm⟩ }
  have ad : SmallRangeSequence 𝔥 τ := ⟨n.1, fun x hx => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    have s1 : _ = _ := n.2.1 a ha
    have s2 : _ = _ := a1.2.1 b hb.1
    rw [PlaceSpecialization, transpose_add]
    linear_combination (norm := noncomm_ring) s1 + s2, sub_sub_cancel (complex_of_rooted_direction_system τ₁) (complex_of_rooted_direction_system τ) ▸ sub_mem
      (derivation_residue_set_mono_1 (h_arg_6425 := 𝔥) (fun _ h => Submodule.mem_sup_right h) ((derivation_residue_inf h4 _ _).ge
        ⟨a1.2.2, ((h4 g).2.2.1 𝔫 _).2 n1.2.2⟩))
      (derivation_residue_set_mono_1 (h_arg_6425 := 𝔥) (fun _ h => Submodule.mem_sup_left h) hw.2)⟩
  have first_variable_not_mem_ideal : (0 : ℝ) ≤ X := X.cast_nonneg
  have is_compatible_lie_extension : (0 : ℝ) ≤ N₁ := N₁.cast_nonneg
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = X + N₁ + 2 := ⟨_, rfl⟩
  have deformed_anticommutator : 2 ≤ x := by linarith
  have x1 := one_le_two.trans deformed_anticommutator
  have tripotent_period_estimate := fun a => pow_nonneg (zero_le_one.trans x1) a
  have local_congruence_of_intertwining : ∀ {U : Set (upper_half_plane_relation g ℚ)} {y : ℝ} {e a a' : ℕ}, MatrixSubmoduleGeometry.projective_point_field_condition U ((y + 2) ^ e) → 0 ≤ y →
      (y + 2) ^ e ≤ x ^ a → a ≤ a' → MatrixSubmoduleGeometry.projective_point_field_condition U (x ^ a') := fun h h0 h1 h2 =>
    (Z _ (by positivity)).1 _ _ (h1.trans (pow_le_pow_right₀ x1 h2)) h
  have s1 := fun a => local_congruence_of_intertwining (a' := a + κ) ((H 𝔫 τ₁ n1).1 X r d) first_variable_not_mem_ideal
    (pow_le_pow_left₀ (by positivity) (by linarith) κ) (Nat.le_add_left κ a)
  have s2 := local_congruence_of_intertwining ((H 𝔨 τ₁ ((h_loc_5274 g τ₁).2.1 𝔨 a1).1).1 N₁ r d') is_compatible_lie_extension
    (pow_le_pow_left₀ (by positivity) (by linarith) κ) (Nat.le_add_left κ ((κ + 2) * b))
  have mul_vec_eq_zero_of_det_ne_zero := local_congruence_of_intertwining ((Z _ (tripotent_period_estimate _)).2.2 𝔫.toSubmodule 𝔫.toSubmodule (s1 0) (s1 0)).2.2 (tripotent_period_estimate _)
    (up deformed_anticommutator (tripotent_period_estimate _) (by rw [zero_add]) b) (Nat.le_add_right _ κ)
  have determinant_product_equations_of_pos := local_congruence_of_intertwining ((Z _ (tripotent_period_estimate _)).2.2 𝔨.toSubmodule 𝔫.normalizer.toSubmodule s2 (by
    convert mul_vec_eq_zero_of_det_ne_zero using 1
    exact Set.ext fun A => 𝔫.mem_normalizer_iff A)).2.1 (tripotent_period_estimate _) (up deformed_anticommutator (tripotent_period_estimate _) le_rfl b)
      (Nat.le_add_right _ κ)
  obtain ⟨N, evr_100, blm_100⟩ := (H 𝔥 τ ((h_loc_5274 g τ).2.1 𝔥 ad).1).2 _ (tripotent_period_estimate _)
    ((Z _ (tripotent_period_estimate _)).2.2 𝔫.toSubmodule (𝔨 ⊓ 𝔫.normalizer).toSubmodule (s1 _) determinant_product_equations_of_pos).1
  refine ⟨N, ⟨𝔥, ⟨ad, fun x hx y hy => ?_⟩, evr_100⟩, ?_⟩
  · obtain ⟨a, ha, b, hb, b', hb', e⟩ := key x hx y hy
    exact e ▸ add_mem (hm ha) (((h4 g).2.2.2.2 τ₁ hw.1).2 _ (sub_add_cancel (complex_of_rooted_direction_system τ₁) (complex_of_rooted_direction_system τ) ▸ add_mem
      (derivation_residue_set_mono_1 hm hw.2) ((h4 g).2.2.2.2 τ n.1).1.2.2) (a2 b hb.1 b' hb'.1))
  · exact_mod_cast hx ▸ blm_100.trans (up deformed_anticommutator (tripotent_period_estimate _) le_rfl κ)

theorem germ_bound_of_cone_relations (h2 : nondegenerate_matrix_conditions) (h4 : exponential_coordinate_list) (h_loc_102 : polynomial_continuity_condition_17) (h_loc_5274 : small_range_lie_subspace_laws) (h12 : continuous_polynomial_condition_36) (determinant_product_equations_of_fintype : MatrixSubmoduleGeometry.projective_field_bounds_for_matrix_subgroups) (level_subgroup_of_matrix_and_polynomial : level_subgroup)
    (determinant_bounds_of_local_subgroups : finite_matrix_condition_3) {c : ℝ} (hc : 0 < c) (R : ∀ τ ∈ exi_130 g, ∃ γ : GermExpressionBound g, Med_100 c (arithmeticAction_1 γ.1 τ))
    {R₀ : ℕ} (hR : PolynomialMatrix_4.ContainsSpecialLinear_1 R₀) (hκ : g ≤ R₀) (hcR : c⁻¹ ≤ R₀) : ∃ κ : ℕ, κ ≤ PolynomialMatrix_4.E 14 R₀ ∧
    ∀ (𝔫 : Lie g) τ τ₁ X N₁, lie_subspace_compatible 𝔫 τ → 𝔫 ≤ subobject_of_weighted_submodule τ → τ₁ ∈ analytic_sequence_of_auxiliary_hypotheses 𝔫 τ → subalgebra_compatibility (optional_place_transition 𝔫) X →
      BoundedCoefficientFamily τ₁ N₁ → ∃ N, BoundedCoefficientFamily τ N ∧ N ≤ (X + N₁ + 2) ^ κ := by
  obtain ⟨κ, β, H⟩ := exists_bounded_matrix_exponent_1 (g := g) h4 h_loc_102 h_loc_5274 determinant_product_equations_of_fintype determinant_bounds_of_local_subgroups hc hR hκ hcR
  refine ⟨κ, β, fun 𝔫 τ τ₁ X N₁ n hm hw d x => ?_⟩
  obtain ⟨γ, r⟩ := R τ₁ hw.1
  have s := ((h2 g).2.1 γ).1
  obtain ⟨a1, a0, a2⟩ := h12 g _ s
  obtain ⟨𝔩, exists_alg_equiv_of_fixed_values⟩ := a1 𝔫
  obtain ⟨-, a3, le_one_sub_inv_mul⟩ := a2 _ _ exists_alg_equiv_of_fixed_values
  obtain ⟨iterate_two_pow_le_ack, -, -, iterate_ack_le_higher_ack, -⟩ := le_one_sub_inv_mul τ n.1
  have u : IsUnit (exists_derivation_over_algebraic_extension γ.1).det := SymplecticGroup.symplectic_det s
  obtain ⟨N, evr_100, blm_100⟩ := H 𝔩 _ _ X N₁ r (iterate_two_pow_le_ack n) (fun A hA => by
    have e : exists_derivation_over_algebraic_extension γ.1 * ((exists_derivation_over_algebraic_extension γ.1)⁻¹ * (A * exists_derivation_over_algebraic_extension γ.1)) * (exists_derivation_over_algebraic_extension γ.1)⁻¹ = A := by
      rw [mul_nonsing_inv_cancel_left _ _ u, mul_nonsing_inv_cancel_right _ _ u]
    exact e ▸ ((a0 τ n.1).1 _).1 (hm ((exists_alg_equiv_of_fixed_values _).2 (e.symm ▸ hA)))) (iterate_ack_le_higher_ack.subset ⟨τ₁, hw, ((h2 g).1 _ _).symm⟩)
    (a3 γ rfl X d) ((level_subgroup_of_matrix_and_polynomial g γ τ₁).1 N₁ x)
  have := (level_subgroup_of_matrix_and_polynomial g γ⁻¹ _).1 N evr_100
  rw [(h2 g).1, ← (((h2 g).2.2.2 _ s).2 τ n.1).2.2 _ ((h2 g).2.1 γ⁻¹).1, ← germ_value_mul, inverse_product_iterate_bound, extension_map_one,
    ((h2 g).2.2.1 τ).1] at this
  exact ⟨N, this, blm_100⟩

theorem matrix_bound_of_lie_reduction (h4 : exponential_coordinate_list) (h_loc_5274 : small_range_lie_subspace_laws) (d1 : integral_extension_condition_3) (determinant_product_equations_of_fintype : MatrixSubmoduleGeometry.projective_field_bounds_for_matrix_subgroups) (determinant_bounds_of_local_subgroups : finite_matrix_condition_3) (continuous_polynomial_of_lie_reduction : coordinate_algebra_intermediate_integrality) : reduced_period_coefficient_family_bound :=
    fun g c hc R₀ hR hκ hcR => by
  obtain ⟨κ, h_le_6287, H⟩ := determinant_bounds_of_local_subgroups g c hc R₀ hR hκ hcR
  obtain ⟨b, h_le_977, Z⟩ := determinant_product_equations_of_fintype (power_series_order_ideal g) _ (hR.E 1) (PolynomialMatrix_4.card_order_ideal_le hR hκ)
  rw [PolynomialMatrix_4.exp_iterate_add] at h_le_977
  obtain ⟨-, ⟨𝔰, s1, -⟩, -, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos⟩ := h4 g
  refine ⟨(((b + 1 + 2) * b + b + 2) * b + κ + 2) * κ, PolynomialMatrix_4.con_101 (k := 13) hR (by have := PolynomialMatrix_4.up (k := 13) h_le_977; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | exact PolynomialMatrix_4.abs_le_iterate.exists_sqrt_congr_or_neg (by with_reducible assumption) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters),
    fun 𝔩 τ N X r h d hX cont_diff_at_smul_fderiv_apply => ?_⟩
  clear h_le_6287 h_le_977 hcR hκ hR
  obtain ⟨𝔢, e1, -⟩ := mul_vec_eq_zero_of_det_ne_zero (optional_place_transition (subobject_of_weighted_submodule τ))
  obtain ⟨𝔷, map_zeta_ratio_inv_action, -⟩ := mul_vec_eq_zero_of_det_ne_zero (optional_place_transition 𝔢)
  obtain ⟨m1, -⟩ := determinant_product_equations_of_pos τ r.1
  have e2 : ∀ A, A ∈ 𝔢 ↔ complex_of_rooted_direction_system τ * toR A = toR A * complex_of_rooted_direction_system τ := fun A => (e1 A).trans
    ⟨fun h => (ad_mul_vec_eq_zero_of_mem (fun B hB => by rw [← to_real_mul, h B hB, to_real_mul]) m1.2.2).symm,
      fun h B hB => (commute_of_mem_subobject h4 r.1 h hB).symm⟩
  have key : ∀ x ∈ 𝔩.toSubmodule ⊔ (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule,
      ∀ y ∈ 𝔩.toSubmodule ⊔ (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule, x * y - y * x ∈ 𝔩 := fun x hx y hy => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨a', ha', b', hb', rfl⟩ := Submodule.mem_sup.1 hy
    rw [show (a + b) * (a' + b') - (a' + b') * (a + b) = a * a' - a' * a by
      linear_combination (norm := noncomm_ring) (e1 b).1 hb.2.1 a' (h.2.1 ha') -
        (e1 b').1 hb'.2.1 a (h.2.1 ha) + (map_zeta_ratio_inv_action b).1 hb.2.2 b' hb'.2.1]
    exact 𝔩.lie_mem ha ha'
  let 𝔥 : Lie g := { 𝔩.toSubmodule ⊔ (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule with
    lie_mem' := fun {x y} hx hy => Submodule.mem_sup_left (key x hx y hy) }
  have ad : SmallRangeSequence 𝔥 τ := ⟨r.1, fun x hx => (s1 x).1 (sup_le (a := 𝔩.toSubmodule)
    (b := (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule) (c := 𝔰.toSubmodule) (fun A hA => (s1 A).2 (h.1.1.2.1 A hA)) (fun A hA => hA.1) hx), derivation_residue_set_mono_1 (h_arg_6425 := 𝔥) (fun A hA => by
      obtain ⟨B, evr_100, blm_100⟩ := (continuous_polynomial_of_lie_reduction g τ r.1).2.2.2.1 𝔩 h A hA
      have := sub_mem hA (h.2.1 evr_100)
      exact Submodule.mem_sup.2 ⟨B, evr_100, A - B, ⟨(s1 _).2 (m1.2.1 _ this), (e2 _).2 blm_100, (map_zeta_ratio_inv_action _).2
        fun C hC => ((e1 C).1 hC _ this).symm⟩, add_sub_cancel _ _⟩) m1.2.2⟩
  have first_variable_not_mem_ideal := N.cast_nonneg.trans hX
  have deformed_anticommutator : 2 ≤ X + 2 := by linarith
  have x1 := one_le_two.trans deformed_anticommutator
  have tripotent_period_estimate := fun a => pow_nonneg (zero_le_one.trans x1) a
  have local_congruence_of_intertwining : ∀ {U : Set (upper_half_plane_relation g ℚ)} {y : ℝ} {a a' : ℕ}, MatrixSubmoduleGeometry.projective_point_field_condition U y → 0 ≤ y →
      y ≤ (X + 2) ^ a → a ≤ a' → MatrixSubmoduleGeometry.projective_point_field_condition U ((X + 2) ^ a') := fun h h0 h1 h2 =>
    (Z _ h0).1 _ _ (h1.trans (pow_le_pow_right₀ x1 h2)) h
  replace cont_diff_at_smul_fderiv_apply : MatrixSubmoduleGeometry.projective_point_field_condition (optional_place_transition 𝔢) X := by
    convert cont_diff_at_smul_fderiv_apply using 1
    refine Set.ext fun A => (e2 A).trans ?_
    change _ ↔ -complex_of_rooted_direction_system τ * toR A = toR A * -complex_of_rooted_direction_system τ
    rw [neg_mul, mul_neg, neg_inj]
  have t1 : MatrixSubmoduleGeometry.projective_point_field_condition (optional_place_transition 𝔷) ((X + 2) ^ b) := by
    convert ((Z X first_variable_not_mem_ideal).2.2 𝔢.toSubmodule ⊥ cont_diff_at_smul_fderiv_apply fun A (hA : A = 0) => hA ▸ zero_mem _).2.2 using 1
    exact Set.ext fun A => (map_zeta_ratio_inv_action A).trans (forall₂_congr fun B _ => sub_eq_zero.symm)
  have t2 : MatrixSubmoduleGeometry.projective_point_field_condition (optional_place_transition 𝔰) ((X + 2) ^ b) := by
    convert (Z X first_variable_not_mem_ideal).2.1 _ (d1 g).1 using 1
    refine Set.ext fun A => (s1 A).trans ?_
    change _ ↔ Aᵀ * exists_derivation_over_algebraic_extension _ + exists_derivation_over_algebraic_extension _ * A = 0
    rw [← zero_sub, matrix_extension_sub, map_symplectic_form_rat_1, show exists_derivation_over_algebraic_extension (0 : upper_half_plane_relation g ℤ) = 0 from Matrix.map_zero _ Int.cast_zero,
      zero_sub, mul_neg, neg_mul, ← neg_add, neg_eq_zero, PlaceSpecialization]
  have matrix_submodule_bound_combined := local_congruence_of_intertwining ((Z _ (tripotent_period_estimate _)).2.2 𝔢.toSubmodule 𝔷.toSubmodule (local_congruence_of_intertwining (a := 1) cont_diff_at_smul_fderiv_apply first_variable_not_mem_ideal (by linarith)
    (Nat.le_add_left 1 b)) (local_congruence_of_intertwining t1 (tripotent_period_estimate _) le_rfl b.le_succ)).2.1 (by positivity) (up deformed_anticommutator (tripotent_period_estimate _) le_rfl b)
    (Nat.le_add_right _ b)
  have integral_base_of_positive_level := local_congruence_of_intertwining ((Z _ (tripotent_period_estimate _)).2.2 𝔰.toSubmodule (𝔢 ⊓ 𝔷).toSubmodule (local_congruence_of_intertwining t2 (tripotent_period_estimate _) le_rfl
    (Nat.le_add_left b _)) matrix_submodule_bound_combined).2.1 (by positivity) (up deformed_anticommutator (tripotent_period_estimate _) le_rfl b) (Nat.le_add_right _ κ)
  obtain ⟨N', evr_100, blm_100⟩ := (H 𝔥 τ ((h_loc_5274 g τ).2.1 𝔥 ad).1).2 _ (tripotent_period_estimate _) ((Z _ (tripotent_period_estimate _)).2.2 𝔩.toSubmodule
    (𝔰 ⊓ (𝔢 ⊓ 𝔷)).toSubmodule (local_congruence_of_intertwining ((H 𝔩 τ h.1.1).1 N r d) (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith) κ) (Nat.le_add_left κ _)) integral_base_of_positive_level).1
  exact ⟨N', ⟨𝔥, ⟨ad, fun x hx y hy => h.2.1 (key x hx y hy)⟩, evr_100⟩, blm_100.trans (up deformed_anticommutator (tripotent_period_estimate _) le_rfl κ)⟩

theorem modular_condition_of_indicator_product (h2 : nondegenerate_matrix_conditions) (d1 : integral_extension_condition_3) (f1 : MatrixSubmoduleGeometry.constraint_indicator_product) : finite_matrix_hypothesis_1 := fun g M c 𝒯 b hM R₀ hR h_le_6287 h_le_977 => by
  classical
  have arithmetic_polynomial_condition_5 : 0 < 8 * M ^ 2 := by positivity
  let F := (Finset.univ : Finset (FiniteRelationWitnesses g M → FiniteRelationWitnesses g M)) ×ˢ
    Fintype.piFinset fun _ : FiniteRelationWitnesses g M => Polynomial.nthRootsFinset (8 * M ^ 2) (1 : ℂ)
  have h_le_4920 : F.card ≤ (M ^ (2 * g)) ^ M ^ (2 * g) * (8 * M ^ 2) ^ M ^ (2 * g) := by
    simp only [F, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_piFinset, Finset.prod_const,
      Fintype.card_fin, Fintype.card_sum, ← two_mul]
    gcongr
    rw [Polynomial.nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  refine ⟨F.card, h_le_4920.trans (PolynomialMatrix_4.valuation_comparison_of_relations hR (by repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | exact PolynomialMatrix_4.abs_le_iterate.exists_sqrt_congr_or_neg (by with_reducible assumption) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters)), fun τ k S hk hζ H => ?_⟩
  obtain ⟨_, _, -, m, -⟩ := H (RingEquiv.refl ℂ) fun _ _ => rfl
  obtain ⟨k₁, a1, a2, a3, le_one_sub_inv_mul⟩ := f1 k (FiniteRelationWitnesses g M × FiniteRelationWitnesses g M) (fun p => tangent_minor_cross_identity M p.1 τ p.2) ((F ×ˢ S).image
    fun w p => w.1.2 p.2 * number_field_evaluation_estimate M w.2 (w.1.1 p.2) / (w.1.2 p.1 * number_field_evaluation_estimate M w.2 (w.1.1 p.1))) fun σ hσ => by
      obtain ⟨τ', u, γ, m, hS⟩ := H σ hσ
      obtain ⟨κ, h_ne_zero_319, v⟩ := m.val
      obtain ⟨π, ζ, map_zeta_ratio_inv_action, -, determinant_product_equations_of_fintype⟩ := b.mono γ
      obtain ⟨s, s1, s2⟩ := determinant_product_equations_of_fintype τ' m.tgt
      have s0 : s ≠ 0 := fun h => (((h2 g).2.1 γ).2 τ' m.tgt).1 (pow_eq_zero_iff arithmetic_polynomial_condition_5.ne' |>.1 (by
        rw [← s1, h, zero_pow (by positivity)]))
      choose f ξ x1 deformed_anticommutator using fun c : FiniteRelationWitnesses g M => shift d1 hM m.tgt (u (2 * M ^ 2) *ᵥ fun i => (c i : ℕ))
      have k : ∀ c, σ (number_field_evaluation_estimate M τ c) = κ / s * (ξ c / ζ (f c) * number_field_evaluation_estimate M (arithmeticAction_1 γ.1 τ') (π (f c))) := fun c => by
        have := v M _ (by positivity) dvd_rfl fun i => (c i : ℕ)
        have z0 : ζ (f c) ≠ 0 := fun h => by simpa [h, hM.ne'] using map_zeta_ratio_inv_action (f c)
        rw [deformed_anticommutator] at this
        rw [s2, show σ (number_field_evaluation_estimate M τ c) = _ from this]
        field_simp
      refine Finset.mem_image.2 ⟨((fun c => π (f c), fun c => ξ c / ζ (f c)), arithmeticAction_1 γ.1 τ'),
        Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Fintype.mem_piFinset.2 fun c =>
          (Polynomial.mem_nthRootsFinset arithmetic_polynomial_condition_5 _).2 (by rw [div_pow, x1, map_zeta_ratio_inv_action, div_one])⟩, hS⟩,
        funext fun p => ?_⟩
      rw [tangent_minor_cross_identity, map_div₀, k, k, mul_div_mul_left _ _ (div_ne_zero h_ne_zero_319 s0)]
  exact ⟨k₁, ⟨m.src, a1, a2 hζ, fun c₀ c => le_one_sub_inv_mul (c₀, c)⟩, a3.trans (Nat.mul_le_mul_left _
    (Finset.card_image_le.trans (Finset.card_product _ _).le))⟩

end SiegelGeometry.finite_place_chordal_distance_properties.T
