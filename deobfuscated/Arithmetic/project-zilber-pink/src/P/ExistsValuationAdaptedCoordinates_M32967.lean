import P.TrdegOfIndependentCoordinatePolynomial_M59598
import P.MemOfCoordinateExtension_M72275
import P.ArithmeticRelationOfHeightHypotheses_M74978

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.finite_place_chordal_distance_properties.T
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem exists_place_specialization (h3 : period_coordinate_list) (lift_compatibility_of_intertwining : elimination_zilber_pink_height_bound) (com_109 : MatrixSubmoduleGeometry.matrix_submodule) {σ} {τ₁ τ₁' : WittCoordinateLift g} {v} (m₁ : GaloisLevelCompatibility σ τ₁ τ₁' v) {t : upper_half_plane_relation g ℤ}
    (p : ComplexVectorPairData ⊤ t τ₁) (hs : PlaceSpecialization t) : ∃ t', PlaceSpecialization t' ∧ ComplexVectorPairData ⊤ t' τ₁' ∧ (t' * t').trace = (t * t).trace := by
  obtain ⟨v', -, wed_100⟩ := (lift_compatibility_of_intertwining g σ τ₁ τ₁' v m₁).1
  obtain ⟨t', -, valuation_extension_of_approximation⟩ := matrix_relation_of_modular_compatibility lift_compatibility_of_intertwining m₁ (p.2 _ p.1 rfl)
  have ist_101 : ∀ N, 0 < N → dist_le_of_rare_residue_error N (v' N) * dist_le_of_rare_residue_error N (v N) = 1 := fun N hN => by
    rw [← map_mul, congruent_iff_eq_add_smul.1 (wed_100 N hN), map_one]
  have ite_101 := fun N hN => mul_eq_one_comm.1 (ist_101 N hN)
  have polynomial_reduction_of_finite_count := fun N hN => congruent_iff_eq_add_smul.1 (valuation_extension_of_approximation N hN)
  simp only [map_mul] at polynomial_reduction_of_finite_count
  have integer_ring_criterion_of_saturation : FinitePrefixPermutation v' (optional_place_transition ⊤) (optional_place_transition ⊤) := fun N hN A _ => ⟨v' N * A * v N, trivial, congruent_iff_eq_add_smul.2 (by
    simp only [map_mul, mul_assoc, ite_101 N hN, mul_one])⟩
  refine ⟨t', Matrix.ext fun i j => Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (?_ : ((Int.natAbs _).succ : ℤ) ∣ _)
    (Nat.lt_succ_self _), ⟨trivial,
    fun A hA e => ?_⟩, sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (transfer_lie_bounds (wed_100 _ (Nat.succ_pos _))
      (valuation_extension_of_approximation _ (Nat.succ_pos _)) (congruent_iff_eq_add_smul.2 ?_)) (Nat.lt_succ_self _))⟩
  · generalize Int.natAbs _ = n
    obtain ⟨k, -, hk⟩ := m₁.mul _ n.succ_pos
    have tr : ∀ A : upper_half_plane_relation g ℤ, dist_le_of_rare_residue_error n.succ Aᵀ = (dist_le_of_rare_residue_error n.succ A)ᵀ := fun _ => rfl
    have eventually_eq_of_equal_invariants := congrArg (dist_le_of_rare_residue_error n.succ) hs
    have deriv_eq_sub_base_value := ite_101 _ n.succ_pos
    have tensor_valuation_bound := polynomial_reduction_of_finite_count _ n.succ_pos
    have coordinate_ratio_bound := congrArg transpose deriv_eq_sub_base_value
    have h_loc_22924 := congrArg transpose tensor_valuation_bound
    rw [← sub_zero (_ + _)]
    refine congruent_iff_eq_add_smul.2 ?_ i j
    simp only [congruent_iff_eq_add_smul, map_mul, map_add, map_zsmul, map_zero, tr, transpose_mul, transpose_one] at hk eventually_eq_of_equal_invariants coordinate_ratio_bound h_loc_22924 ⊢
    generalize dist_le_of_rare_residue_error _ (v _) = a, dist_le_of_rare_residue_error _ (v' _) = a', dist_le_of_rare_residue_error _ t = s, dist_le_of_rare_residue_error _ t' = s', dist_le_of_rare_residue_error _ (J _ ℤ) = w at *
    have : aᵀ * (s'ᵀ * w + w * s') * a = 0 := by
      rw [mul_add, add_mul, ← mul_assoc, ← h_loc_22924, ← mul_assoc, mul_assoc _ s', ← tensor_valuation_bound, ← mul_assoc, hk, mul_assoc sᵀ,
        mul_assoc sᵀ, hk, mul_smul_comm, smul_mul_assoc, ← smul_add, eventually_eq_of_equal_invariants, smul_zero]
    rw [← mul_one (_ + _), ← one_mul (_ + _), ← deriv_eq_sub_base_value]
    nth_rw 1 [deriv_eq_sub_base_value, ← coordinate_ratio_bound]
    rw [← mul_assoc, mul_assoc a'ᵀ, mul_assoc a'ᵀ, this, mul_zero, zero_mul]
  · obtain ⟨c, A', hc, e1⟩ := eval_weighted_homogeneous_scale A
    refine ((exists_matrix_of_integral_pairing τ₁').smul_mem_iff hc).1 (e1 ▸ (com_109 (power_series_order_ideal g)).2 (exists_matrix_of_integral_pairing τ₁') A' fun N hN => ?_)
    obtain ⟨e, he, H⟩ := mab_100 h3 com_109 ⊤ t
    have hp := Nat.mul_pos he hN
    obtain ⟨B, hB, e2⟩ := integer_ring_criterion_of_saturation _ hp A' trivial
    obtain ⟨A₀, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := H N B hB (by
      have spe_100 := congrArg (dist_le_of_rare_residue_error (e * N)) (integral_matrix_transform_injective (A := A' * t') (B := t' * A') (by
        rw [germ_value_mul, germ_value_mul, e1, smul_mul_assoc, mul_smul_comm, ‹A * _ = _›]))
      have derivation_coordinate_eq_sum := ist_101 _ hp
      have deriv_eq_sub_base_value := ite_101 _ hp
      have tensor_valuation_bound := polynomial_reduction_of_finite_count _ hp
      simp only [congruent_iff_eq_add_smul, map_mul] at e2 spe_100 ⊢
      generalize dist_le_of_rare_residue_error (e * N) (v _) = a, dist_le_of_rare_residue_error (e * N) (v' _) = a', dist_le_of_rare_residue_error (e * N) t = s, dist_le_of_rare_residue_error (e * N) t' = s',
        dist_le_of_rare_residue_error (e * N) B = b, dist_le_of_rare_residue_error (e * N) A' = b' at *
      have f1 : b = a' * b' * a := by rw [e2, mul_assoc, derivation_coordinate_eq_sum, mul_one]
      have f2 : s = a' * s' * a := by rw [mul_assoc, ← tensor_valuation_bound, ← mul_assoc, derivation_coordinate_eq_sum, one_mul]
      rw [f1, f2]
      linear_combination (norm := noncomm_ring) a' * (s' * deriv_eq_sub_base_value * b' - b' * deriv_eq_sub_base_value * s' - spe_100) * a)
    obtain ⟨ψ, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := matrix_relation_of_modular_compatibility lift_compatibility_of_intertwining m₁ (p.2 _ n1 (by rw [← germ_value_mul, power_growth_estimate_of_le_pow, germ_value_mul]))
    refine ⟨ψ, bracket_quadratic_form_le, congruent_iff_eq_add_smul.2 ?_⟩
    have f1 := congruent_of_mul_modulus e2
    have f2 := congruent_of_mul_modulus (definable_formula_exists_arrays _ hp)
    have map_ring_bifiltration_exp_mul_exp := congruent_of_mul_modulus (wed_100 _ hp)
    simp only [congruent_iff_eq_add_smul, map_mul, map_one] at f1 f2 map_ring_bifiltration_exp_mul_exp polynomial_bound_by_sixth_power
    rw [← one_mul (dist_le_of_rare_residue_error N A'), ← mul_eq_one_comm.1 map_ring_bifiltration_exp_mul_exp, mul_assoc, f1, polynomial_bound_by_sixth_power, ← mul_assoc, f2, mul_assoc,
      mul_eq_one_comm.1 map_ring_bifiltration_exp_mul_exp, mul_one]
  · rw [map_mul, map_mul, ← mul_one (dist_le_of_rare_residue_error _ t'), ← ite_101 _ (Nat.succ_pos _), ← mul_assoc (dist_le_of_rare_residue_error _ t'),
      ← polynomial_reduction_of_finite_count _ (Nat.succ_pos _), ← mul_assoc, ← mul_assoc, ist_101 _ (Nat.succ_pos _), one_mul]

theorem real_specialization_iff_int {t : upper_half_plane_relation g ℤ} : PlaceSpecialization (real_matrix_of_int t) ↔ PlaceSpecialization t := by
  rw [PlaceSpecialization, PlaceSpecialization, ← symplectic_form_to_real, ← map_symplectic_form_rat_1, to_real_of_int, show (real_matrix_of_int t)ᵀ = real_matrix_of_int tᵀ from rfl, ← real_matrix_of_int_mul_3, ← real_matrix_of_int_mul_3, ← Matrix.ext_iff,
    ← Matrix.ext_iff]
  exact forall₂_congr fun i j => by simp only [real_matrix_of_int, Matrix.add_apply, Matrix.map_apply, Matrix.zero_apply]; norm_cast

theorem trace_square_int_cast (A : upper_half_plane_relation g ℤ) : (real_matrix_of_int A * real_matrix_of_int A).trace = (A * A).trace := by
  rw [← real_matrix_of_int_mul_3, ← to_real_of_int, trace_to_real_1, trace_extension, Rat.cast_intCast]

def exists_branched_fibers_and_pullback (t : upper_half_plane_relation g ℚ) : Lie g := { Submodule.span ℚ {t} with
  lie_mem' := fun hx hy => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hy
    simp }

theorem pullback_derivation_compatibility {t : upper_half_plane_relation g ℤ} {X : ℝ} (h : ∀ i j, |(t i j : ℝ)| ≤ X) : MatrixSubmoduleGeometry.projective_point_field_condition (optional_place_transition (exists_branched_fibers_and_pullback (exists_derivation_over_algebraic_extension t))) X :=
  Submodule.span_mono (Set.singleton_subset_iff.2 ⟨Submodule.mem_span_singleton_self _, t, rfl, h⟩)

theorem trace_zero_entry_bound (h1 : coefficientNorm_1) {W : upper_half_plane_relation g ℝ} {τ : WittCoordinateLift g} (s : PlaceSpecialization W) (f : matrix_period_relation W τ) {D b : ℝ} (hD : 1 ≤ D) {i j : power_series_order_ideal g}
    (shifted_commutator_sandwich_eq_zero : ((D • single j i 1 - W) * complex_of_rooted_direction_system τ).trace = 0) (ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ∀ a c, |W a c| ≤ b) :
    |complex_of_rooted_direction_system τ i j| ≤ Fintype.card (power_series_order_ideal g) + Fintype.card (power_series_order_ideal g) * (Fintype.card (power_series_order_ideal g) * (b * b)) := by
  have mul_106 := valuation_comparison_of_local_agreement h1 s f
  rw [sub_mul, smul_mul_assoc, trace_sub, trace_smul, trace_single_mul, one_smul, smul_eq_mul, trace_mul_comm,
    sub_eq_zero] at shifted_commutator_sandwich_eq_zero
  rw [← shifted_commutator_sandwich_eq_zero, abs_mul, abs_of_pos (one_pos.trans_le hD)] at mul_106
  have scaled_product_le_scaled_sq : |(W * W).trace| ≤ Fintype.card (power_series_order_ideal g) * (Fintype.card (power_series_order_ideal g) * (b * b)) :=
    (Finset.abs_sum_le_sum_abs (fun a => (W * W) a a) Finset.univ).trans ((Finset.sum_le_card_nsmul _ _ _ fun a _ =>
      differentiable_function_integral_estimate.ProjectiveVarieties_1.finite_span_pow_mul_and_finrank_le ad_mul_vec_eq_inclusion_mul_ad_mul_projection ad_mul_vec_eq_inclusion_mul_ad_mul_projection a a).trans_eq (nsmul_eq_mul _ _))
  linarith [le_mul_of_one_le_left (abs_nonneg (complex_of_rooted_direction_system τ i j)) hD, neg_abs_le (W * W).trace, abs_nonneg (complex_of_rooted_direction_system τ i j)]

theorem log_power_le_bound {R d N : ℕ} (hR : PolynomialMatrix_4.ContainsSpecialLinear_1 R) (h : d ≤ PolynomialMatrix_4.E 9 R) (h' : (N : ℝ) ≤ PolynomialMatrix_4.E 16 R) :
    (d * Real.log (3 * N) + 2 : ℝ) ^ R ≤ PolynomialMatrix_4.E 17 R := by
  refine le_trans (b := (d * (3 * N) + 2 : ℝ) ^ R) ?_
    (PolynomialMatrix_4.le_succ_iterate_of_abs_le (k := 16) hR (by have := PolynomialMatrix_4.le_expansion 16 R; have := PolynomialMatrix_4.up (k := 16) h; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters))
  clear h h'
  have := Real.log_natCast_nonneg (3 * N)
  push_cast at this
  gcongr
  exact Real.log_le_self (by positivity)

variable (f : Frame)
include f

theorem prime_power_window_specialization {M R : ℕ} (G : PolynomialMatrix_4.Num_100 g M R) : ∀ t : upper_half_plane_relation g ℤ, ∀ τ ∈ exi_130 g, PlaceSpecialization t → ComplexVectorPairData ⊤ t τ → |(t * t).trace| ≤ R → ∃ (γ : GermExpressionBound g) (t' : upper_half_plane_relation g ℤ),
      Med_100 (1 / N.dist_le_of_rare_residue_error g) (arithmeticAction_1 γ.1 τ) ∧ PlaceSpecialization t' ∧ ComplexVectorPairData ⊤ t' (arithmeticAction_1 γ.1 τ) ∧ ∀ i j, |(t' i j : ℝ)| ≤ PolynomialMatrix_4.E 8 R := by
  obtain ⟨hR, hκ⟩ := PolynomialMatrix_4.prime_power_window_bounds G
  obtain ⟨c, -, -, aeval_tower_eq_eval_map, c0, hcR, B, red, -⟩ := PolynomialMatrix_4.exists_bounded_period_parameters G
  obtain ⟨c', h_le_6287, c1, determinant_product_equations_of_pos⟩ := polynomial_matrix_criterion_2 g c c0 R hR hκ hcR
  obtain ⟨C, h_le_977, det_102⟩ := exists_differential_height_constant (κ := power_series_order_ideal g) c1 (hR.E 2) (PolynomialMatrix_4.up (PolynomialMatrix_4.card_order_ideal_le hR hκ)) h_le_6287
  rw [PolynomialMatrix_4.exp_iterate_add] at h_le_977
  rw [← aeval_tower_eq_eval_map]
  · skip
    intro t τ h hs p hY
    obtain ⟨γ, r⟩ := red τ h
    have p' := complex_pair_conjugate f.hL2 (γ := γ) (h_arg_6425 := ⊤) (fun _ => Iff.rfl) h p
    have s' : PlaceSpecialization (real_matrix_of_int (γ.1 * t * γ⁻¹.1)) := by rw [real_matrix_of_int_mul_3, real_matrix_of_int_mul_3]; exact place_specialization_mul_1 γ (real_specialization_iff_int.2 hs)
    refine ⟨γ, _, r, real_specialization_iff_int.1 s', p', fun i j => (det_102 _ _ _ (-1) (R + 1) (determinant_product_equations_of_pos _ r).1 (by positivity) ?_ ?_ i j).trans
      (PolynomialMatrix_4.mul_le_succ_bound (k := 7) hR (PolynomialMatrix_4.le_exp_bound_of_le h_le_977) (by positivity) (by have := PolynomialMatrix_4.le_expansion 7 R; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters))⟩
    · have := p'.2 _ trivial rfl
      rw [to_real_of_int] at this
      rw [PlaceSpecialization] at s'
      rw [finite_type_of_open_fiber_point, neg_one_smul]
      linear_combination (norm := noncomm_ring) -s' * complex_of_rooted_direction_system (arithmeticAction_1 γ.1 τ) - J (Fin g) ℝ * this
    · rw [trace_square_int_cast, mul_assoc, ← mul_assoc γ⁻¹.1, ← mul_assoc γ⁻¹.1, inverse_product_iterate_bound, one_mul, ← mul_assoc, trace_mul_comm,
        ← mul_assoc, ← mul_assoc, inverse_product_iterate_bound, one_mul]
      exact_mod_cast (by have := abs_le.1 hY; omega)

theorem exists_generated_field_finrank_le {M R : ℕ} (G : PolynomialMatrix_4.Num_100 g M R) {t : upper_half_plane_relation g ℤ} {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g)
    (hs : PlaceSpecialization t) (p : ComplexVectorPairData ⊤ t τ) (hY : |(t * t).trace| ≤ R) :
    ∃ k, GeneratedFunctionAlgebra M k τ ∧ Module.finrank ℚ k ≤ PolynomialMatrix_4.E 9 R := by
  obtain ⟨hR, hκ⟩ := PolynomialMatrix_4.prime_power_window_bounds G
  obtain ⟨c, -, -, -, c0, hcR, B, red, -⟩ := PolynomialMatrix_4.exists_bounded_period_parameters G
  have hM := G.field_tower_polynomial_criterion.1
  have d1 := complex_matrix_reduction_consequences.finite_index_identity_1 f.coefficient_norm_4 f.absolute_value_compatibility_15 (complex_matrix_reduction_consequences.hD1 f.coefficient_norm_4)
  have determinant_bounds_of_local_subgroups := matrix_condition_of_trace f.trace_nondegenerate (analytic_condition_of_trace_nondegenerate f.coefficient_norm_4 f.trace_nondegenerate)
  have mv := prime_power_window_specialization f G
  obtain ⟨S, S1, paired_coordinate_locus_1⟩ := count_1 (PolynomialMatrix_4.E 8 R) (fun (d : power_series_order_ideal g × power_series_order_ideal g → ℤ) (q : WittCoordinateLift g) =>
    q ∈ exi_130 g ∧ ComplexVectorPairData ⊤ (of fun i j => d (i, j)) q) fun d p q a b => by
      obtain ⟨𝔷, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := (f.exponential_coordinates g).2.2.2.1 {exists_derivation_over_algebraic_extension (of fun i j => d (i, j))}
      exact eq_of_valuation_equality f.coefficient_norm_4 b.1 a.1 (ad_mul_vec_eq_zero_of_mem (fun A hA => b.2.2 A trivial ((map_zeta_ratio_inv_action A).1 hA _ rfl))
        ((determinant_product_equations_of_fintype _).2 fun B hB => hB ▸ a.2.2 _ trivial rfl))
  obtain ⟨C₄, h_le_4920, integral_base_of_positive_level⟩ := modular_condition_of_indicator_product f.hL2 d1 (complex_matrix_reduction_consequences.dimension_eq complex_matrix_reduction_consequences.integral_finset) g M c _ B hM R hR G.le.1 G.le.2
  have z := exponential_is_primitive_root hM
  have sum_imaginary_smul_eq : IsIntegral ℚ _ := (z.isIntegral (by positivity)).tower_top
  obtain ⟨k, ist_101, ite_101⟩ := integral_base_of_positive_level τ _ S (IntermediateField.adjoin.finiteDimensional sum_imaginary_smul_eq)
    (IntermediateField.mem_adjoin_simple_self _ _) fun σ _ => by
      obtain ⟨τ', u, m, -⟩ := G.exists_independent_descent σ τ h
      obtain ⟨t', a1, a2, a3⟩ := exists_place_specialization f.period_coordinates_2 f.differential_field_condition_13 (complex_matrix_reduction_consequences.hK0 complex_matrix_reduction_consequences.hR1) m p hs
      obtain ⟨γ, t'', r, -, evr_100, blm_100⟩ := mv t' τ' m.tgt a1 a2 (a3 ▸ hY)
      exact ⟨τ', u, γ, m, paired_coordinate_locus_1 (fun q => t'' q.1 q.2) _ (fun q => blm_100 _ _) ⟨r.1, evr_100⟩⟩
  rw [IntermediateField.adjoin.finrank sum_imaginary_smul_eq, ← Polynomial.cyclotomic_eq_minpoly_rat z (by positivity),
    Polynomial.natDegree_cyclotomic] at ite_101
  replace ite_101 := (ite_101.trans (Nat.mul_le_mul (Nat.totient_le _) (Nat.mul_le_mul_left _ S1))).trans (PolynomialMatrix_4.con_101 (k := 8) hR (by
    have := le_refl (PolynomialMatrix_4.E 8 R); have := PolynomialMatrix_4.exists_alg_hom_of_relations 8 G.le.1; have := PolynomialMatrix_4.up (k := 8) h_le_4920; have := PolynomialMatrix_4.up (k := 8) (PolynomialMatrix_4.card_order_ideal_pair_le hR hκ); repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters))
  exact ⟨k, ist_101, ite_101⟩

theorem exists_generated_field_of_trace_bound {M R : ℕ} (G : PolynomialMatrix_4.Num_100 g M R) (H : PolynomialMatrix_4.theta_frame_condition_2 g M R) {t : upper_half_plane_relation g ℤ} {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g)
    (hs : PlaceSpecialization t) (p : ComplexVectorPairData ⊤ t τ) (hY : |(t * t).trace| ≤ R) :
    ∃ k, GeneratedFunctionAlgebra M k τ ∧ Module.finrank ℚ k ≤ PolynomialMatrix_4.E 9 R ∧ arithmetic_point_condition M k τ (PolynomialMatrix_4.E 17 R) := by
  obtain ⟨hR, hκ⟩ := PolynomialMatrix_4.prime_power_window_bounds G
  obtain ⟨c, -, -, aeval_tower_eq_eval_map, c0, hcR, B, red, -⟩ := PolynomialMatrix_4.exists_bounded_period_parameters G
  have hM := G.field_tower_polynomial_criterion.1
  have d1 := complex_matrix_reduction_consequences.finite_index_identity_1 f.coefficient_norm_4 f.absolute_value_compatibility_15 (complex_matrix_reduction_consequences.hD1 f.coefficient_norm_4)
  have determinant_bounds_of_local_subgroups := matrix_condition_of_trace f.trace_nondegenerate (analytic_condition_of_trace_nondegenerate f.coefficient_norm_4 f.trace_nondegenerate)
  have mv := prime_power_window_specialization f G
  rw [← aeval_tower_eq_eval_map] at mv
  obtain ⟨k, ist_101, ite_101⟩ := exists_generated_field_finrank_le f G h hs p hY
  refine ⟨k, ist_101, ite_101, ?_⟩
  obtain ⟨γ, t', r, exi_122, evr_100, blm_100⟩ := mv t τ h hs p hY
  obtain ⟨κ, h_le_8825, h_arg_8261⟩ := determinant_bounds_of_local_subgroups g c c0 R hR hκ hcR
  obtain ⟨a, h_le_4047, cn⟩ := exists_bounded_matrix_exponent f.coefficient_norm_4 f.period_coordinates_2 f.exponential_coordinates d1 intermediate_field_matrix_condition_holds_2 determinant_bounds_of_local_subgroups c0 hR hκ hcR
  have m0 : exists_derivation_over_algebraic_extension t' ∈ exists_branched_fibers_and_pullback (exists_derivation_over_algebraic_extension t') := Submodule.mem_span_singleton_self _
  have sq : PlaceSpecialization (exists_derivation_over_algebraic_extension t') := by
    have := congrArg exists_derivation_over_algebraic_extension exi_122
    rwa [derivation_extension_subadditive, germ_value_mul, germ_value_mul, map_symplectic_form_rat_1, show exists_derivation_over_algebraic_extension 0 = 0 from Matrix.map_zero _ Int.cast_zero] at this
  have n0 : lie_subspace_compatible (exists_branched_fibers_and_pullback (exists_derivation_over_algebraic_extension t')) (arithmeticAction_1 γ.1 τ) := ⟨r.1, fun A hA => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hA
    rw [PlaceSpecialization, transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, show _ = _ from sq, smul_zero],
    fun A hA => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hA
    rw [evr_100.2 _ trivial (by simp), sub_self]; exact zero_mem _⟩
  obtain ⟨X, x1, deformed_anticommutator⟩ := (h_arg_8261 _ _ n0).2 _ (Nat.cast_nonneg _) (pullback_derivation_compatibility blm_100)
  obtain ⟨𝔶, D, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472, distinguished_value_2, h_loc_9460⟩ := cn _ _ X _ le_rfl r n0 x1
  obtain ⟨𝔷, N, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le, four_tuple_coordinates, h_loc_6351⟩ := cn _ _ D _ le_rfl r mixed_anticommutator_eq_scaled_delta distinguished_value_2
  have q := ((f.period_coordinates_2 g).2.2 𝔶).2.1
  have norm_bound_operator_action : ∀ A ∈ 𝔷, ∀ B ∈ 𝔷, A * B = B * A := fun A hA => determinant_product_equations_of_fintype A ((q A).1 (h_le_4472 _ (specialization_of_upper_half_plane map_zeta_ratio_inv_action.2.1 (mem_real_span_of_rational_duals hA)) fun B hB => by
    rw [← to_real_mul, ← to_real_mul, determinant_product_equations_of_fintype B ((q B).1 (h_le_4472 _ (specialization_of_upper_half_plane n0.2.1 (mem_real_span_of_rational_duals hB)) fun B' hB' => by
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hB
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hB'
      rw [← to_real_mul, ← to_real_mul, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm a])) A hA]))
  have ad := unit_equation_ratio_height_le _ ((f.coefficient_norm_4 g).1 _ r.1).2.1 fun A hA => evr_100.2 A trivial (y2 _ m0 A hA).symm
  have level_subgroup_of_matrix_and_polynomial := complex_matrix_reduction_consequences.integral_extension_eq f.hL2 f.group_module_condition_3 g
  have ite_102 := ((level_subgroup_of_matrix_and_polynomial γ τ).2 M c _ k B hM ist_101).1
  replace deformed_anticommutator := deformed_anticommutator.trans (PolynomialMatrix_4.le_succ_iterate_of_abs_le (k := 13) hR (by have := PolynomialMatrix_4.up (k := 13) (le_refl (PolynomialMatrix_4.E 8 R)); repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters))
  replace h_loc_9460 := h_loc_9460.trans (PolynomialMatrix_4.le_succ_iterate_of_abs_le (k := 14) hR (by repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters))
  replace h_loc_6351 := h_loc_6351.trans (PolynomialMatrix_4.le_succ_iterate_of_abs_le (k := 15) hR (by have := PolynomialMatrix_4.up (k := 15) h_le_4047; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters))
  obtain ⟨eta_pos, s, s0, hs⟩ | ⟨𝔫, -, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, -⟩ := H _ k N ite_102 ⟨𝔷, ⟨⟨r.1, map_zeta_ratio_inv_action.2.1, ad⟩, fun A hA B hB => by
    rw [norm_bound_operator_action A hA B hB, sub_self]; exact zero_mem _⟩, four_tuple_coordinates⟩
  · refine inverse_action_action f.hL2 γ h ▸ ((level_subgroup_of_matrix_and_polynomial γ⁻¹ _).2 M c _ k B hM ite_102).2 _ ⟨Nat.cast_nonneg _, s, s0, fun i =>
      ⟨(hs i).1, (hs i).2.1, fun σ => ((hs i).2.2 σ).trans (Real.exp_le_exp.2 (log_power_le_bound hR ite_101 h_loc_6351))⟩⟩
  · have := polynomial_bound_by_sixth_power.trans (((f.exponential_coordinates g).2.2.2.2 _ r.1).2 𝔷 ad)
    refine absurd (le_bot_iff.1 fun A hA => (Submodule.span_le (p := ⊥)).2 ?_ (power_growth_estimate_of_le_pow hA)) n1
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact sub_eq_zero.2 (norm_bound_operator_action x (this hx) y (this hy))

theorem reduced_period_matrix_estimate {c : ℝ} (c0 : 0 < c) {R : ℕ} (hR : PolynomialMatrix_4.ContainsSpecialLinear_1 R) (hκ : g ≤ R) (hcR : c⁻¹ ≤ R) {𝔩 : Lie g} {τ : WittCoordinateLift g}
    (a3 : SmallRangeSequence 𝔩 τ) (r' : Med_100 c τ) {D : ℕ} (e : subalgebra_compatibility (optional_place_transition 𝔩) D) (e' : (D : ℝ) ≤ PolynomialMatrix_4.E 17 R)
    (p' : ∀ A ∈ 𝔩, complex_of_rooted_direction_system τ * toR A = toR A * complex_of_rooted_direction_system τ) (i j) : |complex_of_rooted_direction_system τ i j| ≤ PolynomialMatrix_4.E 21 R := by
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := analytic_condition_of_trace_nondegenerate f.coefficient_norm_4 f.trace_nondegenerate g c R hR hκ c0 hcR 𝔩 _ D r' ((f.polynomial_matrix_data_4 g _).2.1 _ a3).1 e
  obtain ⟨triple_sub_one_mul_eq_zero, u4⟩ := mem_subfield_of_algebraic_sequence (single j i 1)
  have shifted_commutator_sandwich_eq_zero := trace_mul_eq_zero_of_mem (Z := toR _) (fun A hA => by rw [← to_real_mul, trace_to_real_1, u4 A hA, Rat.cast_zero]) a3.2.2
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ∀ a b, |toR (exists_derivation_over_algebraic_extension (cont_diff_at_complex_linear_apply u (single j i 1))) a b| ≤ PolynomialMatrix_4.E 12 R * D ^ 2 := fun a b => by
    rw [to_real_of_int, real_matrix_of_int, Matrix.map_apply]; rw [show cont_diff_at_complex_linear_apply u (single j i 1) a b = _ from matrix_action_single_1 u (a, b) (j, i)]; exact u1 _ _
  rw [to_real_sub, to_real_rat_smul, Rat.cast_natCast, show toR (exists_derivation_over_algebraic_extension (single j i 1)) = single j i 1 by
    ext; simp only [toR, exists_derivation_over_algebraic_extension, Matrix.map_apply, single, of_apply]; split_ifs <;> simp] at shifted_commutator_sandwich_eq_zero
  refine (trace_zero_entry_bound f.coefficient_norm_4 (specialization_of_upper_half_plane a3.2.1 (mem_real_span_of_rational_duals triple_sub_one_mul_eq_zero)) ⟨r'.1, p' _ triple_sub_one_mul_eq_zero⟩
    (Nat.one_le_cast.2 e.1) shifted_commutator_sandwich_eq_zero ad_mul_vec_eq_inclusion_mul_ad_mul_projection).trans (PolynomialMatrix_4.le_succ_iterate_of_abs_le (k := 20) hR ?_)
  replace e' := PolynomialMatrix_4.le_exp_bound_of_le (k := 20) e'
  have h_le_4920 := PolynomialMatrix_4.up (k := 20) (le_refl (PolynomialMatrix_4.E 12 R))
  have io := PolynomialMatrix_4.up (k := 20) (PolynomialMatrix_4.card_order_ideal_le hR hκ)
  clear * - e' h_le_4920 io
  generalize PolynomialMatrix_4.E 12 R = x, PolynomialMatrix_4.E 20 R = y, Fintype.card (power_series_order_ideal g) = z at *
  repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters

theorem exists_valuation_adapted_coordinates {c : ℝ} (c0 : 0 < c) {R : ℕ} (hR : PolynomialMatrix_4.ContainsSpecialLinear_1 R) (hκ : g ≤ R) (hcR : c⁻¹ ≤ R) {𝔥 : Lie g} {τ : WittCoordinateLift g}
    (h : SmallRangeSequence 𝔥 τ) (r : Med_100 c τ) (cont_diff_at_smul_fderiv_apply : MatrixSubmoduleGeometry.projective_point_field_condition (optional_place_transition 𝔥) R) : ∃ τ₁, SmallRangeSequence 𝔥 τ₁ ∧ ∀ γ : GermExpressionBound g,
      Med_100 c (arithmeticAction_1 γ.1 τ₁) → ∀ i j, |complex_of_rooted_direction_system (arithmeticAction_1 γ.1 τ₁) i j| ≤ PolynomialMatrix_4.E 21 R := by
  have lift_of_bounded_product := analytic_condition_of_trace_nondegenerate f.coefficient_norm_4 f.trace_nondegenerate g c R hR hκ c0 hcR
  obtain ⟨κ, h_le_6287, determinant_bounds_of_local_subgroups⟩ := matrix_condition_of_trace f.trace_nondegenerate (analytic_condition_of_trace_nondegenerate f.coefficient_norm_4 f.trace_nondegenerate) g c c0 R hR hκ hcR
  obtain ⟨b, h_le_977, Z⟩ := intermediate_field_matrix_condition_holds_2 (power_series_order_ideal g) _ (hR.E 1) (PolynomialMatrix_4.card_order_ideal_le hR hκ)
  rw [PolynomialMatrix_4.exp_iterate_add] at h_le_977
  have h_le_4920 := le_refl (PolynomialMatrix_4.E 12 R)
  have n := ((f.polynomial_matrix_data_4 g τ).2.1 𝔥 h).1
  obtain ⟨N, d, d'⟩ := (determinant_bounds_of_local_subgroups 𝔥 τ n).2 _ (Nat.cast_nonneg _) cont_diff_at_smul_fderiv_apply
  replace d' := d'.trans (PolynomialMatrix_4.le_succ_iterate_of_abs_le (k := 13) hR (by have := PolynomialMatrix_4.le_expansion 13 R; clear * - this h_le_6287; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters))
  obtain ⟨v, v1, v2⟩ := lift_of_bounded_product 𝔥 τ N r n d
  obtain ⟨τ₁, w, p⟩ := affine_height_le_of_pullback_vanishes f.coefficient_norm_4 f.period_coordinates_2 f.trace_nondegenerate f.matrix_polynomial_data_1 f.padic_lie_comparison_2 f.matrix_submodule_data_1 f.polynomial_continuity_10 g 𝔥 τ N _ n d.1 (v2 _).1 (v2 _).2
  have ht : ∀ i j, |((cont_diff_at_complex_linear_apply v (J (Fin g) ℤ) i j : ℤ) : ℝ)| ≤ PolynomialMatrix_4.E 15 R := fun i j => by
    rw [cont_diff_at_complex_linear_apply, of_apply, Int.cast_sum]
    simp only [Int.cast_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (PolynomialMatrix_4.E 12 R * N ^ 2 : ℝ) fun q _ =>
      (abs_mul _ _).trans_le ((mul_le_of_le_one_right (abs_nonneg _) ?_).trans (v1 (i, j) q))).trans ?_)
    · obtain ⟨i | i, j | j⟩ := q <;> simp [J, one_apply] <;> split_ifs <;> simp
    · rw [nsmul_eq_mul, Finset.card_univ]
      exact PolynomialMatrix_4.le_succ_iterate_of_abs_le (k := 14) hR (by clear * - d' h_le_4920 hR hκ; have := PolynomialMatrix_4.up (k := 14) h_le_4920; have := PolynomialMatrix_4.up (k := 14) (PolynomialMatrix_4.card_order_ideal_pair_le hR hκ); repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters)
  generalize cont_diff_at_complex_linear_apply v (J (Fin g) ℤ) = t at p ht
  obtain ⟨𝔷, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := (f.exponential_coordinates g).2.2.2.1 (optional_place_transition (exists_branched_fibers_and_pullback (exists_derivation_over_algebraic_extension t)))
  have m0 : exists_derivation_over_algebraic_extension t ∈ exists_branched_fibers_and_pullback (exists_derivation_over_algebraic_extension t) := Submodule.mem_span_singleton_self _
  have a1 : complex_of_rooted_direction_system τ₁ ∈ derivation_residue_set 𝔥 := sub_add_cancel (complex_of_rooted_direction_system τ₁) (complex_of_rooted_direction_system τ) ▸ add_mem w.2 h.2.2
  have a2 : SmallRangeSequence (𝔥 ⊓ 𝔷) τ₁ := ⟨w.1, fun A hA => h.2.1 A hA.1, (derivation_residue_inf f.exponential_coordinates _ _).ge ⟨a1, (determinant_product_equations_of_fintype _).2 fun B hB => by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hB
    exact p.2 _ (𝔥.smul_mem a p.1) (by simp)⟩⟩
  have s1 : MatrixSubmoduleGeometry.projective_point_field_condition (optional_place_transition 𝔷) ((PolynomialMatrix_4.E 15 R + 2) ^ b) := by
    convert ((Z _ (Nat.cast_nonneg (PolynomialMatrix_4.E 15 R))).2.2 (exists_branched_fibers_and_pullback (exists_derivation_over_algebraic_extension t)).toSubmodule ⊥ (pullback_derivation_compatibility ht)
      fun A (hA : A = 0) => hA ▸ zero_mem _).2.2 using 1
    exact Set.ext fun A => (map_zeta_ratio_inv_action A).trans (forall₂_congr fun B _ => sub_eq_zero.symm)
  have s2 : (PolynomialMatrix_4.E 15 R + 2 : ℝ) ^ b ≤ PolynomialMatrix_4.E 16 R :=
    PolynomialMatrix_4.le_succ_iterate_of_abs_le (k := 15) hR (by clear * - h_le_977; have := le_refl (PolynomialMatrix_4.E 15 R); have := PolynomialMatrix_4.up (k := 15) h_le_977; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters)
  have mul_vec_eq_zero_of_det_ne_zero := ((Z _ (Nat.cast_nonneg (PolynomialMatrix_4.E 16 R))).2.2 𝔥.toSubmodule 𝔷.toSubmodule
    ((Z _ R.cast_nonneg).1 _ _ (Nat.cast_le.2 (PolynomialMatrix_4.le_expansion 16 R)) cont_diff_at_smul_fderiv_apply)
    ((Z _ (pow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_two) _)).1 _ _ s2 s1)).2.1
  obtain ⟨D, e, e'⟩ := (determinant_bounds_of_local_subgroups _ τ₁ ((f.polynomial_matrix_data_4 g τ₁).2.1 _ a2).1).2 _
    (pow_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_two) _) mul_vec_eq_zero_of_det_ne_zero
  replace e' := e'.trans (PolynomialMatrix_4.le_succ_iterate_of_abs_le (k := 16) hR (by clear * - h_le_6287 h_le_977; have := le_refl (PolynomialMatrix_4.E 16 R); have := PolynomialMatrix_4.up (k := 16) h_le_6287; have := PolynomialMatrix_4.up (k := 16) h_le_977; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters))
  refine ⟨τ₁, ⟨w.1, h.2.1, a1⟩, fun γ r' i j => ?_⟩
  obtain ⟨evr_100, -, blm_100⟩ := f.group_module_condition_3 g _ ((f.hL2 g).2.1 γ).1
  obtain ⟨𝔩, exists_alg_equiv_of_fixed_values⟩ := evr_100 (𝔥 ⊓ 𝔷)
  have a3 := ((blm_100 _ _ exists_alg_equiv_of_fixed_values).2.2 τ₁ w.1).2.2.1 a2
  rw [← (f.hL2 g).1] at a3
  have z0 : exists_derivation_over_algebraic_extension (0 : upper_half_plane_relation g ℤ) = 0 := Matrix.map_zero _ Int.cast_zero
  have p' := (complex_pair_conjugate f.hL2 exists_alg_equiv_of_fixed_values (t := 0) w.1 ⟨z0 ▸ zero_mem _, fun A hA _ => p.2 A hA.1 ((map_zeta_ratio_inv_action A).1 hA.2 _ m0)⟩).2
  exact reduced_period_matrix_estimate f c0 hR hκ hcR a3 r' ((blm_100 _ _ exists_alg_equiv_of_fixed_values).2.1 γ rfl D e) e' (fun A hA => p' A hA (by
    rw [mul_zero, zero_mul, z0, mul_zero, zero_mul])) i j

end SiegelGeometry.finite_place_chordal_distance_properties.T
