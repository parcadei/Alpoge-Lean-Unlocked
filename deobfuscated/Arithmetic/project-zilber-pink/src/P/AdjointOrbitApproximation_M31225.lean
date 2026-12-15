import P.SquareCornerBounds_M28939
import P.MemOfCoordinateExtension_M72275
import P.ExistsValuationAdaptedCoordinates_M32967

set_option autoImplicit false
noncomputable section
namespace differentiable_function_integral_estimate.ProjectiveVarieties_1
open Matrix Complex MvPolynomial Filter Topology
open SiegelGeometry is_admissible_matrix SiegelGeometry.finite_place_chordal_distance_properties.T
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

abbrev W (g r : ℕ) := upper_half_plane_relation g ℝ × is_projective_tensor_power g r ℝ × IteratedIdealBounds r ℝ
def Bou_100 (w : W g r) (T : WittCoordinateLift (g + r)) : Prop := T ∈ theta_coordinate_value_pow_four_transform g r ∧ matrix_period_relation w.1 (local_component_lifting T) ∧ elliptic_quotient_parameter T = w.2.1 ∧ is_semisimple_ad_of_commuting T = exists_nonzero_twisted_power_sum w.2.2
abbrev Adj_101 (G : ℕ) := Unit ⊕ double_block_equiv G
def exists_invertible_matrix_of_embeddings {G : ℕ} (x : Adj_101 G → ℂ) : WittCoordinateLift G := of fun i j => x (.inr (i, j))
def BlockNormalFormConditions (w u : W g r) (d : ℂ) (T : WittCoordinateLift (g + r)) : Prop :=
  (derivation_to_triples 0 + -(local_component_lifting T * fromCols (0 : WittCoordinateLift g) (1 : WittCoordinateLift g))) * (exists_nonzero_twisted_power_sum w.1 + d • exists_nonzero_twisted_power_sum u.1) * (stacked_period_matrix 0 + fromRows (1 : WittCoordinateLift g) (0 : WittCoordinateLift g) * local_component_lifting T) = (0 : WittCoordinateLift g) ∧ Tᵀ = T ∧
    adjoint_conjugate_bracket_coordinates T = (derivation_to_triples 0 + -(local_component_lifting T * fromCols (0 : WittCoordinateLift g) (1 : WittCoordinateLift g))) * (exists_nonzero_twisted_power_sum w.2.1 + d • exists_nonzero_twisted_power_sum u.2.1) ∧
    T.submatrix (Fin.natAdd g) (Fin.natAdd g) + (2 : ℂ)⁻¹ • ((exists_nonzero_twisted_power_sum w.2.1.toRows₂ + d • exists_nonzero_twisted_power_sum u.2.1.toRows₂)ᵀ * adjoint_conjugate_bracket_coordinates T +
      (adjoint_conjugate_bracket_coordinates T)ᵀ * (exists_nonzero_twisted_power_sum w.2.1.toRows₂ + d • exists_nonzero_twisted_power_sum u.2.1.toRows₂)) = exists_nonzero_twisted_power_sum w.2.2 + d • exists_nonzero_twisted_power_sum u.2.2

theorem symplectic_normal_form_condition (w u : W g r) : CutOutInWeight_1 3 {x | BlockNormalFormConditions w u (x (.inl ())) (exists_invertible_matrix_of_embeddings x)} := by
  have a : matrix_function_bound 1 fun x => local_component_lifting (exists_invertible_matrix_of_embeddings (G := g + r) x) := matrix_function_bound.exists_complex_lattice_realization _
  have b : matrix_function_bound 1 fun x => adjoint_conjugate_bracket_coordinates (exists_invertible_matrix_of_embeddings (G := g + r) x) := matrix_function_bound.exists_complex_lattice_realization _
  have c : matrix_function_bound 1 fun x => exists_invertible_matrix_of_embeddings (G := g + r) x := matrix_function_bound.exists_complex_lattice_realization _
  have e : matrix_function_bound 1 fun x => (exists_invertible_matrix_of_embeddings (G := g + r) x).submatrix (Fin.natAdd g) (Fin.natAdd g) := matrix_function_bound.exists_complex_lattice_realization _
  have l := (matrix_function_bound.const (derivation_to_triples 0)).add (a.mul (matrix_function_bound.const (k := 0) (fromCols (0 : WittCoordinateLift g) (1 : WittCoordinateLift g)))).exi_106
  exact (((l.mul (matrix_function_bound.polynomial_expression_bound_map_of_monomials _ _ _)).mul ((matrix_function_bound.const _).add ((matrix_function_bound.const (k := 0) _).mul a))).mat_100 (matrix_function_bound.const _)).eve_100
    ((c.trdeg_of_independent_coordinate_polynomials.mono.mat_100 c.mono).eve_100 ((b.mono.mat_100 (l.mul (matrix_function_bound.polynomial_expression_bound_map_of_monomials _ _ _)).mono).eve_100 ((e.mono.add
      ((((matrix_function_bound.polynomial_expression_bound_map_of_monomials _ _ _).trdeg_of_independent_coordinate_polynomials.mul b).add (b.trdeg_of_independent_coordinate_polynomials.mul (matrix_function_bound.polynomial_expression_bound_map_of_monomials _ _ _))).smul _).mono).mat_100 (matrix_function_bound.polynomial_expression_bound_map_of_monomials _ _ _).mono)))

theorem equations_iff_inverse_and_ad_intertwining (h1 : coefficientNorm_1) (exi_119 : exists_action_period_matrix_bound) (w u : W g r) (s : ℝ) {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) :
    BlockNormalFormConditions w u s T ↔ Bou_100 (w + s • u) T := by
  have e : ∀ {m n : Type} (A B : Matrix m n ℝ), exists_nonzero_twisted_power_sum A + (s : ℂ) • exists_nonzero_twisted_power_sum B = exists_nonzero_twisted_power_sum (A + s • B) := fun A B => by
    ext; simp [exists_nonzero_twisted_power_sum]
  have def_101 : derivation_to_triples 0 + -(local_component_lifting T * fromCols (0 : WittCoordinateLift g) (1 : WittCoordinateLift g)) = derivation_to_triples (local_component_lifting T) := by rw [mul_fromCols]; ext i (j | j) <;> simp [derivation_to_triples]
  have ist_100 : stacked_period_matrix 0 + fromRows (1 : WittCoordinateLift g) (0 : WittCoordinateLift g) * local_component_lifting T = stacked_period_matrix (local_component_lifting T) := by rw [fromRows_mul]; ext (i | i) j <;> simp [stacked_period_matrix]
  have z : ∀ (τ : WittCoordinateLift g) (v : is_projective_tensor_power g r ℝ) S, adjoint_conjugate_bracket_coordinates (field_range_le_of_ratios_generate τ v S) = derivation_to_triples τ * exists_nonzero_twisted_power_sum v := fun τ v S => by ext; simp [adjoint_conjugate_bracket_coordinates, field_range_le_of_ratios_generate]
  have k : ∀ v, adjoint_conjugate_bracket_coordinates T = derivation_to_triples (local_component_lifting T) * exists_nonzero_twisted_power_sum v ↔ elliptic_quotient_parameter T = v := fun v => ⟨fun h => by
    obtain ⟨-, a, b, -⟩ := (exi_119 g r).2.1 (local_component_lifting T) hT.2 v 0 isSymm_zero
    rw [← b, elliptic_quotient_parameter, elliptic_quotient_parameter, a, z, h], fun h => by rw [← h, ← z _ _ (is_semisimple_ad_of_commuting T), ((exi_119 g r).1 T hT).1]⟩
  rw [BlockNormalFormConditions, def_101, ist_100, e, e, e, e, k]
  refine ⟨fun h => ⟨hT, (period_condition_iff_matrix_vanishes h1 hT.2).2 h.1, h.2.2.1, ?_⟩, fun h => ⟨(period_condition_iff_matrix_vanishes h1 hT.2).1 h.2.1, hT.1, h.2.2.1, ?_⟩⟩
  · rw [is_semisimple_ad_of_commuting, h.2.2.1]; exact h.2.2.2
  · have := h.2.2.2
    rwa [is_semisimple_ad_of_commuting, h.2.2.1] at this

theorem transpose_bilinear_operation (p q : is_projective_tensor_power g r ℝ) : (bilinear_operation_bound p q).IsSymm := by
  simp only [bilinear_operation_bound, IsSymm, transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.mul_assoc]
  abel
theorem differential_height_of_entry_bound (h1 : coefficientNorm_1) {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) {a c : ℝ} (q : ∀ i k, |finite_type_of_open_fiber_point τ i k| ≤ a) (c0 : 0 < c) (ha : a ≤ c)
    (hc : Fintype.card (power_series_order_ideal g) * a ≤ c) : DifferentialHeightData c⁻¹ (finite_type_of_open_fiber_point τ) fun _ => 1 := by
  refine ⟨isHermitian_iff_isSymm.1 ((h1 g).1 τ h).2.2.1.1, fun _ => one_pos,
    fun i k => inv_mul_le_one_of_le₀ ((q i k).trans ha) c0.le, fun m => ?_⟩
  have := (period_growth_bounds_inv h1 h (fun i k => symplectic_matrix_mul τ ▸ (abs_mul_symplectic_le q i k).1) c0 hc).2.dotProduct_mulVec_nonneg m
  rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, sub_nonneg] at this
  simp only [one_mul, sq]
  exact this
theorem quadratic_form_invariant_under_action (h2 : nondegenerate_matrix_conditions) (γ : GermExpressionBound g) {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) (hs : (finite_type_of_open_fiber_point (arithmeticAction_1 γ.1 τ)).IsSymm) :
    finite_type_of_open_fiber_point τ * real_matrix_of_int γ⁻¹.1 = (finite_type_of_open_fiber_point (arithmeticAction_1 γ.1 τ) * real_matrix_of_int γ.1)ᵀ := by
  have ite_101 : (real_matrix_of_int γ.1)ᵀ * J (Fin g) ℝ * real_matrix_of_int γ.1 = J (Fin g) ℝ := by
    have := congrArg real_matrix_of_int (SymplecticGroup.mem_iff'.1 γ.2)
    rw [real_matrix_of_int_mul_3, real_matrix_of_int_mul_3, ← to_real_of_int (J _ _), map_symplectic_form_rat_1, symplectic_form_to_real] at this
    exact this
  rw [transpose_mul, hs.eq, finite_type_of_open_fiber_point, finite_type_of_open_fiber_point, symplectic_action_mem_and_intertwine h2 γ h]
  linear_combination (norm := noncomm_ring) ite_101 * complex_of_rooted_direction_system τ * real_matrix_of_int γ⁻¹.1
theorem abs_symplectic_entry_le_one : ∀ i k, |J (Fin g) ℝ i k| ≤ 1 := fun i k => by
  simpa only [mul_one] using (abs_mul_symplectic_le (A := 1) (a := 1) (fun i k => by rw [one_apply]; split_ifs <;> simp) i k).1

variable (f : finite_place_chordal_distance_properties.Frame) (exists_square_decomposition_of_quartic : matrix_translation_half_bound) (exi_119 : exists_action_period_matrix_bound)
include f exi_119

theorem exists_lift_of_arithmetic_action {γ : GermExpressionBound (g + r)} {γ₀ : GermExpressionBound g} {b c} (hc : c.IsSymm) (e : exists_derivation_over_algebraic_extension γ.1 = rel_index_bound_and_finite_cover (exists_derivation_over_algebraic_extension γ₀.1) b c) {T : WittCoordinateLift (g + r)}
    (hT : T ∈ theta_coordinate_value_pow_four_transform g r) : arithmeticAction_1 γ.1 T ∈ theta_coordinate_value_pow_four_transform g r ∧ local_component_lifting (arithmeticAction_1 γ.1 T) = arithmeticAction_1 γ₀.1 (local_component_lifting T) ∧
      elliptic_quotient_parameter (arithmeticAction_1 γ.1 T) = real_matrix_of_int γ₀.1 * elliptic_quotient_parameter T + exists_positive_trace_ratio b ∧
      is_semisimple_ad_of_commuting (arithmeticAction_1 γ.1 T) = is_semisimple_ad_of_commuting T + exists_nonzero_twisted_power_sum (exists_positive_trace_ratio c + (2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio b) (real_matrix_of_int γ₀.1 * elliptic_quotient_parameter T)) := by
  obtain ⟨a1, a2, -⟩ := (exi_119 g r).1 T hT
  have s := ((f.hL2 g).2.1 γ₀).1
  have := ((exi_119 g r).2.1 _ hT.2 (elliptic_quotient_parameter T) _ a2).2.2.2.2 _ s b c hc
  rw [show T.submatrix _ _ = local_component_lifting T from rfl, a1, ← e, ← (f.hL2 _).1, ← (f.hL2 _).1, to_real_of_int] at this
  rw [this]
  refine ((exi_119 g r).2.1 _ ((f.hL2 g).1 _ _ ▸ (((f.hL2 g).2.2.2 _ s).2 _ hT.2).1) _ _ (a2.add (IsSymm.map
    ((hc.map _).add (IsSymm.smul ?_ _)) _))).imp_right (And.imp_right (And.imp_right And.left))
  exact transpose_bilinear_operation _ _

include exists_square_decomposition_of_quartic
omit f exi_119 in
theorem symmetric_of_level_decomposition {γ : GermExpressionBound (g + r)} (h : laurent_series_compatible γ) {γ₀ b c} (e : exists_derivation_over_algebraic_extension γ.1 = rel_index_bound_and_finite_cover γ₀ b c) : c.IsSymm := by
  obtain ⟨γ', -, b', c', s, e'⟩ := (((exists_square_decomposition_of_quartic g r).1 ℚ).1 _).1 ((exists_square_decomposition_of_quartic g r).2.2.1 γ h).1
  have k := (reindex _ _).injective (e.symm.trans e')
  rw [fromBlocks_inj, fromBlocks_inj] at k
  obtain rfl := (fromCols_inj k.2.1).2
  rwa [sub_left_injective k.2.2.2.2.1]

theorem move {γ : GermExpressionBound (g + r)} (h : laurent_series_compatible γ) (w u : W g r) : ∃ w' u' : W g r, ∀ s : ℝ, ∀ T ∈ theta_coordinate_value_pow_four_transform g r,
    Bou_100 (w' + s • u') (arithmeticAction_1 γ.1 T) ↔ Bou_100 (w + s • u) T := by
  obtain ⟨-, γ₀, b, c, -, e⟩ := (exists_square_decomposition_of_quartic g r).2.2.1 γ h
  have hc := symmetric_of_level_decomposition exists_square_decomposition_of_quartic h e
  generalize b.map (Int.cast : ℤ → ℚ) = b, (2 : ℚ)⁻¹ • c.map (Int.cast : ℤ → ℚ) = c at e hc
  refine ⟨(real_matrix_of_int γ₀.1 * w.1 * real_matrix_of_int γ₀⁻¹.1, real_matrix_of_int γ₀.1 * w.2.1 + exists_positive_trace_ratio b, w.2.2 + (exists_positive_trace_ratio c + (2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio b)
    (real_matrix_of_int γ₀.1 * w.2.1))), (real_matrix_of_int γ₀.1 * u.1 * real_matrix_of_int γ₀⁻¹.1, real_matrix_of_int γ₀.1 * u.2.1, u.2.2 + (2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio b)
    (real_matrix_of_int γ₀.1 * u.2.1)), fun s T hT => ?_⟩
  obtain ⟨a1, a2, a3, le_one_sub_inv_mul⟩ := exists_lift_of_arithmetic_action f exi_119 hc e hT
  have ist_101 := real_matrix_inv_mul γ₀
  have iterate_two_pow_le_ack : complex_of_rooted_direction_system (local_component_lifting (arithmeticAction_1 γ.1 T)) = _ := a2 ▸ symplectic_action_mem_and_intertwine f.hL2 γ₀ hT.2
  generalize real_matrix_of_int γ₀.1 = A, real_matrix_of_int γ₀⁻¹.1 = A' at *
  have e1 : elliptic_quotient_parameter (arithmeticAction_1 γ.1 T) = A * w.2.1 + exists_positive_trace_ratio b + s • (A * u.2.1) ↔ elliptic_quotient_parameter T = w.2.1 + s • u.2.1 := by
    rw [a3, add_right_comm, add_left_inj, ← Matrix.mul_smul, ← Matrix.mul_add]
    exact ⟨fun h => by simpa [← Matrix.mul_assoc, ist_101] using congrArg (A' * ·) h, congrArg _⟩
  refine and_congr (iff_of_true a1 hT) (and_congr (and_congr (iff_of_true a1.2 hT.2) ?_)
    ((and_congr_left' e1).trans (and_congr_right fun h => ?_)))
  · show _ * (_ + s • _) = (_ + s • _) * _ ↔ complex_of_rooted_direction_system (local_component_lifting T) * (_ + s • _) = (_ + s • _) * complex_of_rooted_direction_system (local_component_lifting T)
    rw [iterate_two_pow_le_ack, ← smul_mul_assoc, ← mul_smul_comm, ← add_mul, ← mul_add]
    generalize w.1 + s • u.1 = t
    change A * complex_of_rooted_direction_system (local_component_lifting T) * A' * _ = _ * (A * complex_of_rooted_direction_system (local_component_lifting T) * A') ↔ _
    have k : ∀ x y, A * x * A' * (A * y * A') = A * (x * y) * A' := fun x y => by
      linear_combination (norm := noncomm_ring) A * x * ist_101 * y * A'
    rw [k, k, (IsUnit.of_mul_eq_one _ ist_101).mul_left_inj, (IsUnit.of_mul_eq_one_right _ ist_101).mul_right_inj]
  · rw [le_one_sub_inv_mul, h, ← add_left_inj (exists_nonzero_twisted_power_sum (exists_positive_trace_ratio c + (2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio b) (A * (w.2.1 + s • u.2.1)))) (b := is_semisimple_ad_of_commuting T)]
    refine Eq.congr_right ?_
    ext
    simp [exists_nonzero_twisted_power_sum, bilinear_operation_bound, Matrix.mul_add, Matrix.add_mul]
    ring

theorem exists_ring_model_of_galois_rat_func {M R : ℕ} (G : PolynomialMatrix_4.Num_100 g M R) (hr : r ≤ R) : ∃ Γ : Finset (GermExpressionBound (g + r)), Γ.card ≤ PolynomialMatrix_4.E 12 R ∧
    ∀ T ∈ theta_coordinate_value_pow_four_transform g r, (finite_type_of_open_fiber_point (local_component_lifting T)).trace ≤ R → (∀ i j, |elliptic_quotient_parameter T i j| ≤ R) → (∀ i j, |(is_semisimple_ad_of_commuting T i j).re| ≤ R) →
      ∃ γ ∈ Γ, laurent_series_compatible γ ∧ witt_coordinate_lift_condition (arithmeticAction_1 γ.1 T) := by
  obtain ⟨hR, hκ⟩ := PolynomialMatrix_4.prime_power_window_bounds G
  obtain ⟨c, -, -, aeval_tower_eq_eval_map, c0, hcR, -⟩ := PolynomialMatrix_4.exists_bounded_period_parameters G
  obtain ⟨c', h_le_6287, c1, determinant_product_equations_of_pos⟩ := polynomial_matrix_criterion_2 g c c0 R hR hκ hcR
  have p2 : (0 : ℝ) < PolynomialMatrix_4.E 2 R := Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) (hR.E 2))
  obtain ⟨C, h_le_977, det_102⟩ := exists_matrix_entry_bound_of_trace_le (κ := power_series_order_ideal g) f.root_relations (inv_pos.2 p2) (hR.E 2) (PolynomialMatrix_4.up (PolynomialMatrix_4.valuation_comparison_of_relations hR (by
    simp only [Fintype.card_sum, Fintype.card_fin]; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters))) (inv_inv _).le
  rw [PolynomialMatrix_4.exp_iterate_add] at h_le_977
  obtain ⟨Γ, S1, paired_coordinate_locus_1⟩ := count_1 (PolynomialMatrix_4.E 10 R) (fun (d : power_series_order_ideal g × power_series_order_ideal g ⊕ power_series_order_ideal g × Fin r ⊕ Fin r × Fin r → ℤ) (γ : GermExpressionBound (g + r)) =>
    exists_derivation_over_algebraic_extension γ.1 = rel_index_bound_and_finite_cover (exists_derivation_over_algebraic_extension (of fun i j => d (.inl (i, j)))) ((of fun i j => d (.inr (.inl (i, j)))).map Int.cast)
      ((2 : ℚ)⁻¹ • (of fun i j => d (.inr (.inr (i, j)))).map Int.cast))
    fun d p q a b => Subtype.ext (integral_matrix_transform_injective (a.trans b.symm))
  have io := PolynomialMatrix_4.card_order_ideal_le hR hκ
  have local_pair_relation := PolynomialMatrix_4.le_expansion 0 R
  refine ⟨Γ, S1.trans (PolynomialMatrix_4.con_101 (k := 11) hR (by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have := PolynomialMatrix_4.exists_alg_hom_of_relations 11 hκ; have := PolynomialMatrix_4.exists_alg_hom_of_relations 11 hr; have := PolynomialMatrix_4.up (k := 11) (le_refl (PolynomialMatrix_4.E 10 R)); repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters)), fun T hT t1 t2 matrix_submodule_bound_combined => ?_⟩
  obtain ⟨γ, hγ, j⟩ : ∃ γ, laurent_series_compatible γ ∧ witt_coordinate_lift_condition (arithmeticAction_1 γ.1 T) := by
    obtain ⟨γ₀, j⟩ := G.red.1 _ hT.2
    obtain ⟨γ, hγ, c, e, hc⟩ := (exists_square_decomposition_of_quartic g r).2.2.2 γ₀ (-(real_matrix_of_int γ₀.1 * elliptic_quotient_parameter T).map Int.floor) ((is_semisimple_ad_of_commuting T).map re + (2 : ℝ)⁻¹ • bilinear_operation_bound
      (exists_positive_trace_ratio ((-(real_matrix_of_int γ₀.1 * elliptic_quotient_parameter T).map Int.floor).map Int.cast)) (real_matrix_of_int γ₀.1 * elliptic_quotient_parameter T)) ((((exi_119 g r).1 T hT).2.1.map _).add
      ((transpose_bilinear_operation _ _).smul _))
    obtain ⟨a1, a2, a3, le_one_sub_inv_mul⟩ := exists_lift_of_arithmetic_action f exi_119 (symmetric_of_level_decomposition exists_square_decomposition_of_quartic hγ e) e hT
    refine ⟨γ, hγ, a1, a2 ▸ j, fun i k => ?_, fun i k => le_trans (le_of_eq ?_) ((hc i k).trans (by norm_num))⟩
    · rw [a3]
      generalize real_matrix_of_int γ₀.1 * elliptic_quotient_parameter T = X
      show |X i k + (((-⌊X i k⌋ : ℤ) : ℚ) : ℝ)| ≤ 1
      push_cast
      exact abs_le.2 ⟨by linarith [Int.floor_le (X i k)], by linarith [Int.lt_floor_add_one (X i k)]⟩
    · rw [le_one_sub_inv_mul]
      exact congrArg abs ((add_assoc (is_semisimple_ad_of_commuting T i k).re (c i k) _).symm.trans (add_right_comm _ _ _))
  obtain ⟨-, γ₀, b, x, -, e⟩ := (exists_square_decomposition_of_quartic g r).2.2.1 γ hγ
  obtain ⟨-, a2, a3, le_one_sub_inv_mul⟩ := exists_lift_of_arithmetic_action f exi_119 (symmetric_of_level_decomposition exists_square_decomposition_of_quartic hγ e) e hT
  obtain ⟨-, -, q, -⟩ := (f.coefficient_norm_4 g).1 (local_component_lifting T) hT.2
  have bracket_quadratic_form_le := fun i k => (residue_bound_le_log_mean_abs q.posSemidef i k).trans t1
  have pow_100 : Med_100 c (arithmeticAction_1 γ₀.1 (local_component_lifting T)) := aeval_tower_eq_eval_map ▸ G.red.2.1 _ (a2 ▸ j.2.1)
  have evr_100 : ∀ i k, |real_matrix_of_int γ₀.1 i k| ≤ PolynomialMatrix_4.E 8 R := fun i k => (det_102 (finite_type_of_open_fiber_point (local_component_lifting T)) _ (fun _ => 1) _ γ₀.1 γ₀⁻¹.1
    (2 * Fintype.card (power_series_order_ideal g) + 1) (differential_height_of_entry_bound f.coefficient_norm_4 hT.2 bracket_quadratic_form_le p2 (PolynomialMatrix_4.le_iterated_bound 2 le_rfl) (PolynomialMatrix_4.le_succ_iterate_of_abs_le (k := 1) hR (by
      have := PolynomialMatrix_4.up (k := 1) local_pair_relation; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters)))
    ((f.root_relations _ Unit _ _ _ c1 (determinant_product_equations_of_pos _ pow_100).1).1 _ (inv_pos.2 p2) (inv_le_of_inv_le₀ c1 h_le_6287)) (by positivity)
    (quadratic_form_invariant_under_action f.hL2 γ₀ hT.2 (determinant_product_equations_of_pos _ pow_100).1.1) (by rw [real_matrix_inv_mul, trace_one]; linarith) i k).trans
    (PolynomialMatrix_4.mul_le_succ_bound (k := 7) hR (PolynomialMatrix_4.le_exp_bound_of_le h_le_977) (by positivity) (by have := PolynomialMatrix_4.up (k := 7) io; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters))
  have blm_100 := finite_span_pow_mul_and_finrank_le evr_100 t2
  have h_loc_7782 := le_refl (PolynomialMatrix_4.E 8 R)
  have def_100 : ∀ i k, |exists_positive_trace_ratio (b.map Int.cast) i k| ≤ PolynomialMatrix_4.E 9 R := fun i k => by
    rw [← sub_eq_of_eq_add' a3]
    exact ((abs_sub _ _).trans (add_le_add (j.2.2.1 i k) (blm_100 i k))).trans (PolynomialMatrix_4.le_succ_iterate_of_abs_le (k := 8) hR (by have := PolynomialMatrix_4.up (k := 8) io; have := PolynomialMatrix_4.up (k := 8) local_pair_relation; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters))
  have upper_half_plane_value_1 := abs_symplectic_entry_le_one (g := g)
  refine ⟨γ, paired_coordinate_locus_1 (Sum.elim (fun p => γ₀.1 p.1 p.2) (Sum.elim (fun p => b p.1 p.2) fun p => x p.1 p.2)) γ ?_ e, hγ, j⟩
  rintro (p | p | ⟨i, k⟩)
  · exact PolynomialMatrix_4.le_exp_bound_of_le (evr_100 p.1 p.2)
  · exact PolynomialMatrix_4.le_exp_bound_of_le ((congrArg abs (Rat.cast_intCast (b p.1 p.2))).ge.trans (def_100 p.1 p.2))
  have par_102 := (abs_sub _ _).trans (add_le_add (finite_span_pow_mul_and_finrank_le (finite_span_pow_mul_and_finrank_le (A := (real_matrix_of_int γ₀.1 * elliptic_quotient_parameter T)ᵀ) (fun i k => blm_100 k i) upper_half_plane_value_1) def_100 i k)
    (finite_span_pow_mul_and_finrank_le (finite_span_pow_mul_and_finrank_le (A := (exists_positive_trace_ratio (b.map Int.cast))ᵀ) (fun i k => def_100 k i) upper_half_plane_value_1) blm_100 i k))
  have auxiliary_height_bound : (x i k : ℝ) = 2 * (is_semisimple_ad_of_commuting (arithmeticAction_1 γ.1 T) i k).re - 2 * (is_semisimple_ad_of_commuting T i k).re - bilinear_operation_bound (exists_positive_trace_ratio (b.map Int.cast)) (real_matrix_of_int γ₀.1 * elliptic_quotient_parameter T) i k := by
    rw [le_one_sub_inv_mul]
    generalize bilinear_operation_bound (exists_positive_trace_ratio (b.map Int.cast)) (real_matrix_of_int γ₀.1 * elliptic_quotient_parameter T) = y
    show _ = 2 * ((is_semisimple_ad_of_commuting T i k).re + ((((2 : ℚ)⁻¹ * (x i k : ℚ) : ℚ) : ℝ) + 2⁻¹ * y i k)) - _ - _
    push_cast
    ring
  refine (congrArg abs auxiliary_height_bound).trans_le (((abs_sub _ _).trans (add_le_add (b := 2 + 2 * (R : ℝ)) ?_ par_102)).trans
    (PolynomialMatrix_4.le_succ_iterate_of_abs_le (k := 9) hR (by have := le_refl (PolynomialMatrix_4.E 9 R); have := PolynomialMatrix_4.up (k := 9) io; have := PolynomialMatrix_4.up (k := 9) local_pair_relation; have := PolynomialMatrix_4.up (k := 9) h_loc_7782; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters)))
  have := abs_le.1 (j.2.2.2 i k)
  have := abs_le.1 (matrix_submodule_bound_combined i k)
  exact abs_le.2 ⟨by linarith, by linarith⟩

end differentiable_function_integral_estimate.ProjectiveVarieties_1
