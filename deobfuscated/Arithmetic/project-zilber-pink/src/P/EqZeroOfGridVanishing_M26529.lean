import P.ArithmeticAction_M36531
import P.MatrixBoundsOfEntrywiseApprox_M20670

set_option autoImplicit false
noncomputable section
namespace differentiable_function_integral_estimate.ProjectiveVarieties_1
open Matrix Complex MvPolynomial Filter Topology
open SiegelGeometry is_admissible_matrix SiegelGeometry.finite_place_chordal_distance_properties.T
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ}
attribute [local irreducible] PolynomialMatrix_4.E PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images

def lam {a b c : ℕ} (A : Fin a → upper_half_plane_relation g ℤ) (B : Fin b → is_projective_tensor_power g r ℤ) (C : Fin c → IteratedIdealBounds r ℤ) (y : is_projective_tensor_power g r ℝ) :
    (Fin a ⊕ Fin b ⊕ Fin c → ℝ) →ₗ[ℝ] W g r where
  toFun x := (∑ i, x (.inl i) • (A i).map Int.cast, ∑ i, x (.inr (.inl i)) • (B i).map Int.cast,
    ∑ i, x (.inr (.inr i)) • (C i).map Int.cast + (2 : ℝ)⁻¹ • bilinear_operation_bound y (∑ i, x (.inr (.inl i)) • (B i).map Int.cast))
  map_add' x x' := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, Prod.mk_add_mk, bilinear_operation_bound, transpose_add, Matrix.add_mul,
      Matrix.mul_add]
    congr 2
    module
  map_smul' s x := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, Prod.smul_mk, bilinear_operation_bound, transpose_smul,
      Matrix.smul_mul, Matrix.mul_smul, RingHom.id_apply]
    congr 2
    module

section
variable {k₀ k₁ k₂ : ℕ} {a : Fin k₀ → upper_half_plane_relation g ℤ} {β : Fin k₁ → is_projective_tensor_power g r ℤ} {μ : Fin k₂ → IteratedIdealBounds r ℤ} {y : is_projective_tensor_power g r ℝ} {c : IteratedIdealBounds r ℝ}

theorem scaled_lambda_valuation_bounds {N q : ℕ} (mixed_anticommutator_eq_scaled_delta : inv_smul_labelled_row_array ((q : ℝ) • y)) (c1 : inv_smul_labelled_row_array ((q : ℝ) • c)) {x} {n : Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ → ℤ}
    (hn : (N : ℝ) • x = fun i => (n i : ℝ)) : inv_smul_labelled_row_array ((N : ℝ) • (lam a β μ y x).1) ∧
      inv_smul_labelled_row_array (((2 * N * q : ℕ) : ℝ) • (y + (lam a β μ y x).2.1)) ∧ inv_smul_labelled_row_array (((2 * N * q : ℕ) : ℝ) • (c + (lam a β μ y x).2.2)) := by
  have z := map_smul (lam a β μ y) (N : ℝ) x
  rw [hn] at z
  generalize lam a β μ y x = w at z
  have z0 := inv_smul_labelled_row_array.pol_100 (fun i => n (.inl i)) a
  have map_zeta_ratio_inv_action := inv_smul_labelled_row_array.pol_100 (fun i => n (.inr (.inl i))) β
  have determinant_product_equations_of_fintype := inv_smul_labelled_row_array.pol_100 (fun i => n (.inr (.inr i))) μ
  have e0 : ∑ i, (n (.inl i) : ℝ) • (a i).map Int.cast = (N : ℝ) • w.1 := congrArg (·.1) z
  have e1 : ∑ i, (n (.inr (.inl i)) : ℝ) • (β i).map Int.cast = (N : ℝ) • w.2.1 := congrArg (·.2.1) z
  have e2 : ∑ i, (n (.inr (.inr i)) : ℝ) • (μ i).map Int.cast + (2 : ℝ)⁻¹ • bilinear_operation_bound y
    (∑ i, (n (.inr (.inl i)) : ℝ) • (β i).map Int.cast) = (N : ℝ) • w.2.2 := congrArg (·.2.2) z
  rw [e1] at map_zeta_ratio_inv_action e2
  rw [eq_sub_of_add_eq e2] at determinant_product_equations_of_fintype
  clear z e1 e2 hn
  refine ⟨e0 ▸ z0, ?_, ?_⟩
  · convert (mixed_anticommutator_eq_scaled_delta.smul (2 * N)).add (map_zeta_ratio_inv_action.smul (2 * q)) using 1
    push_cast
    module
  · convert ((c1.smul (2 * N)).add (determinant_product_equations_of_fintype.smul (2 * q))).add (mixed_anticommutator_eq_scaled_delta.bilinear_operation_bound map_zeta_ratio_inv_action) using 1
    simp only [bilinear_operation_bound, transpose_smul, Matrix.smul_mul, Matrix.mul_smul]
    push_cast
    module

theorem order_ideal_card_bound (h1 : coefficientNorm_1) {N Y : ℕ} {X : ℝ} (is_compatible_lie_extension : (N : ℝ) ≠ 0) {u : upper_half_plane_relation g ℝ} (z : inv_smul_labelled_row_array ((N : ℝ) • u)) (x1 : PeriodGrowthBounds 1 u)
    (deformed_anticommutator : ∀ i j, |u i j| ≤ X) (mul_vec_eq_zero_of_det_ne_zero : (Fintype.card (power_series_order_ideal g) * (Fintype.card (power_series_order_ideal g) * (N * X * (N * X))) : ℝ) ≤ Y) {τ : WittCoordinateLift g}
    (h : matrix_period_relation u τ) : ∃ t : upper_half_plane_relation g ℤ, PlaceSpecialization t ∧ finite_place_chordal_distance_properties.ComplexVectorPairData ⊤ t τ ∧ |(t * t).trace| ≤ Y := by
  obtain ⟨t, ht⟩ := z
  change real_matrix_of_int t = _ at ht
  refine ⟨t, real_specialization_iff_int.1 ?_, ⟨trivial, fun B _ e => exists_field_with_factorial_unit h1 x1 h (smul_right_injective _ is_compatible_lie_extension ?_)⟩, ?_⟩
  · rw [ht, PlaceSpecialization, transpose_smul, smul_mul_assoc, mul_smul_comm, ← smul_add, show _ + _ = _ from x1.map_aeval_eq_zero_of_ker_le, smul_zero]
  · beta_reduce
    rw [← mul_smul_comm, ← smul_mul_assoc, ← ht, ← to_real_of_int, ← to_real_mul, e, to_real_mul]
  · have b : ∀ i j, |real_matrix_of_int t i j| ≤ N * X := fun i j => by
      rw [ht, Matrix.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left (deformed_anticommutator i j) N.cast_nonneg
    have : |(real_matrix_of_int t * real_matrix_of_int t).trace| ≤ Y := ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _
      fun i _ => finite_span_pow_mul_and_finrank_le b b i i).trans_eq (nsmul_eq_mul _ _))).trans mul_vec_eq_zero_of_det_ne_zero
    rw [trace_square_int_cast] at this
    exact_mod_cast this

theorem polynomial_on_matrix_translation_family (evr_100 : vector_submodule_of_matrix) (P : MvPolynomial (is_admissible_complex_matrix g r M) ℂ) (τ : WittCoordinateLift g) (v : is_projective_tensor_power g r ℝ) (S : WittCoordinateLift r) (x : Fin k₂ → ℂ)
    (h : ∀ x : Fin k₂ → ℂ, field_range_le_of_ratios_generate τ v (∑ i, x i • (μ i).map Int.cast + S) ∈ theta_coordinate_value_pow_four_transform g r)
    (h0 : ∀ x : Fin k₂ → ℝ, eval (is_admissible_matrix.co M (field_range_le_of_ratios_generate τ v (∑ i, (x i : ℂ) • (μ i).map Int.cast + S))) P = 0) :
    eval (is_admissible_matrix.co M (field_range_le_of_ratios_generate τ v (∑ i, x i • (μ i).map Int.cast + S))) P = 0 := by
  have ana_103 : AnalyticOnNhd ℂ (fun z : ℂ => eval (is_admissible_matrix.co M (field_range_le_of_ratios_generate τ v (∑ i, ((x i).re + (x i).im * z) • (μ i).map Int.cast + S))) P)
      Set.univ := fun z _ => analytic_at_matrix_transform evr_100 P (fun i j => by
    clear h h0
    obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;> obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective j <;>
      simp only [field_range_le_of_ratios_generate, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply,
        Matrix.smul_apply] <;> fun_prop) (h _)
  have := ana_103.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (Set.mem_univ ((0 : ℝ) : ℂ)) ((continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin (s := {0}ᶜ)
      fun x (h : x ≠ 0) => ofReal_injective.ne h).frequently (Frequently.of_forall fun z => by
        simpa only [ofReal_add, ofReal_mul] using h0 fun i => (x i).re + (x i).im * z)) (Set.mem_univ I)
  simp only [re_add_im] at this
  exact this

theorem frame_matrix_valuation_bound (f : finite_place_chordal_distance_properties.Frame) (evr_100 : vector_submodule_of_matrix) (exi_119 : exists_action_period_matrix_bound) {𝔩 : Lie (g + r)} {𝔥 : Lie g} {B : Submodule ℚ (is_projective_tensor_power g r ℚ)} {L : is_admissible_matrix.Sub r}
    {N q Y R : ℕ} {X : ℝ} (is_compatible_lie_extension : (N : ℝ) ≠ 0) (mixed_anticommutator_eq_scaled_delta : inv_smul_labelled_row_array ((q : ℝ) • y)) (c1 : inv_smul_labelled_row_array ((q : ℝ) • c))
    (d1 : ∀ T, is_admissible_matrix.SmallRangeSequence 𝔩 T → ∃ τ v s, s.IsSymm ∧ (SiegelGeometry.SmallRangeSequence 𝔥 τ ∧ v ∈ extend_matrix_subspace ℝ B ∧ s ∈ extend_matrix_subspace ℂ L) ∧
      T = field_range_le_of_ratios_generate τ (v + y) (s + exists_nonzero_twisted_power_sum (c + (2 : ℝ)⁻¹ • bilinear_operation_bound y v)))
    (d2 : ∀ τ v s, s.IsSymm → SiegelGeometry.SmallRangeSequence 𝔥 τ ∧ v ∈ extend_matrix_subspace ℝ B ∧ s ∈ extend_matrix_subspace ℂ L →
      is_admissible_matrix.SmallRangeSequence 𝔩 (field_range_le_of_ratios_generate τ (v + y) (s + exists_nonzero_twisted_power_sum (c + (2 : ℝ)⁻¹ • bilinear_operation_bound y v))))
    (a2 : ∀ Y, Y ∈ derivation_residue_set 𝔥 ↔ ∃ x : Fin k₀ → ℝ, ∑ l, x l • (a l).map Int.cast = Y)
    (e2 : ∀ Y, Y ∈ extend_matrix_subspace ℝ B ↔ ∃ x : Fin k₁ → ℝ, ∑ l, x l • (β l).map Int.cast = Y)
    (dot_product_singleton_words : ∀ Y, Y ∈ extend_matrix_subspace ℂ L ↔ ∃ x : Fin k₂ → ℂ, ∑ l, x l • (μ l).map Int.cast = Y)
    (derivation_residue_set : ∀ x : Fin k₂ → ℝ, exists_nonzero_twisted_power_sum (∑ i, x i • (μ i).map Int.cast) = ∑ i, (x i : ℂ) • (μ i).map Int.cast)
    (h_loc_2054 : ∀ S ∈ extend_matrix_subspace ℂ L, S.IsSymm)
    (rel : ∀ x τ, SiegelGeometry.SmallRangeSequence 𝔥 τ → matrix_period_relation (lam a β μ y x).1 τ → ∃ T, T = field_range_le_of_ratios_generate τ ((lam a β μ y x).2.1 + y)
      (exists_nonzero_twisted_power_sum (c + (lam a β μ y x).2.2)) ∧ is_admissible_matrix.SmallRangeSequence 𝔩 T ∧ Bou_100 ((0, y, c) + lam a β μ y x) T) {τ₁} (t1 : SiegelGeometry.SmallRangeSequence 𝔥 τ₁)
    {x₀ : Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ → ℤ} {w₀ : W g r}
    (hw : ∀ x, w₀ + lam a β μ y x = (0, y, c) + lam a β μ y (fun i => x₀ i + x i))
    (box : ∀ x, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → PeriodGrowthBounds 1 (w₀ + lam a β μ y x).1 ∧ (∀ i j, |(w₀ + lam a β μ y x).1 i j| ≤ X) ∧
      (∀ i j, |(w₀ + lam a β μ y x).2.1 i j| ≤ X) ∧ ∀ i j, |(w₀ + lam a β μ y x).2.2 i j| ≤ X)
    (exists_common_pullback_ring : ∀ e ≤ R, ∀ P : MvPolynomial (is_admissible_complex_matrix g r M) ℂ, P.IsHomogeneous e → (∀ k : Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ → Fin (N + 1),
      (w₀ + lam a β μ y fun i => (k i : ℕ) / N) ∈ IsSymplecticLatticeComparison M P) → ∀ x ε, PeriodGrowthBounds ε (w₀ + lam a β μ y x).1 → w₀ + lam a β μ y x ∈ IsSymplecticLatticeComparison M P)
    (mul_vec_eq_zero_of_det_ne_zero : (Fintype.card (power_series_order_ideal g) * (Fintype.card (power_series_order_ideal g) * (N * X * (N * X))) : ℝ) ≤ Y) :
    ∃ p : Fin (Fintype.card (Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ → Fin (N + 1))) → WittCoordinateLift (g + r),
      (∀ j, is_admissible_matrix.SmallRangeSequence 𝔩 (p j) ∧ witt_coordinate_bound (2 * N * q) Y (p j)) ∧ ∀ e ≤ R, ∀ P : MvPolynomial (is_admissible_complex_matrix g r M) ℂ, P.IsHomogeneous e →
        (∀ j, eval (is_admissible_matrix.co M (p j)) P = 0) → ∀ T, is_admissible_matrix.SmallRangeSequence 𝔩 T → eval (is_admissible_matrix.co M T) P = 0 := by
  have homogeneous_system_of_integral_extension : ∀ k : Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ → Fin (N + 1), ∃ T, (is_admissible_matrix.SmallRangeSequence 𝔩 T ∧ witt_coordinate_bound (2 * N * q) Y T) ∧
      Bou_100 (w₀ + lam a β μ y fun i => (k i : ℕ) / N) T := fun k => by
    obtain ⟨x1, deformed_anticommutator, -⟩ := box (fun i => (k i : ℕ) / N) fun i => ⟨by positivity, div_le_one_of_le₀
      (Nat.cast_le.2 (Nat.le_of_lt_succ (k i).2)) (Nat.cast_nonneg _)⟩
    rw [hw] at x1 deformed_anticommutator ⊢
    rw [Prod.fst_add, zero_add] at x1 deformed_anticommutator
    obtain ⟨z0, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := scaled_lambda_valuation_bounds (a := a) (β := β) (μ := μ) (N := N) (x := fun i => (x₀ i : ℝ) + (k i : ℕ) / N)
      (n := fun i => N * x₀ i + (k i : ℕ)) mixed_anticommutator_eq_scaled_delta c1 (funext fun i => by
        rw [Pi.smul_apply, smul_eq_mul, mul_add, mul_div_cancel₀ _ is_compatible_lie_extension]; push_cast; rfl)
    obtain ⟨τ, tez_100, twm_100⟩ := exists_continuous_matrix_representative f.coefficient_norm_4 f.trace_nondegenerate f.matrix_polynomial_data_1 f.padic_lie_comparison_2 f.matrix_submodule_data_1 f.polynomial_continuity_10 ((f.polynomial_matrix_data_4 g τ₁).2.1 _ t1).1 x1 ((a2 _).2 ⟨_, rfl⟩)
    obtain ⟨T, -, r1, r2⟩ := rel _ τ ⟨tez_100.1, t1.2.1, sub_add_cancel (complex_of_rooted_direction_system τ) (complex_of_rooted_direction_system τ₁) ▸ add_mem tez_100.2 t1.2.2⟩ twm_100
    have add_le_mul_add_div := r2.2.1
    rw [Prod.fst_add, zero_add] at add_le_mul_add_div
    exact ⟨T, ⟨r1, r2.1, order_ideal_card_bound f.coefficient_norm_4 is_compatible_lie_extension z0 x1 deformed_anticommutator mul_vec_eq_zero_of_det_ne_zero add_le_mul_add_div, by rw [r2.2.2.1]; exact map_zeta_ratio_inv_action, _, r2.2.2.2, determinant_product_equations_of_fintype⟩, r2⟩
  choose p p1 p2 using homogeneous_system_of_integral_extension
  refine ⟨fun j => p ((Fintype.equivFin _).symm j), fun j => p1 _, fun e he P hP h0 T hT => ?_⟩
  obtain ⟨τ, v, s, -, ⟨h1, h2, h3⟩, rfl⟩ := d1 T hT
  obtain ⟨x1, e1⟩ := (a2 _).1 h1.2.2
  obtain ⟨deformed_anticommutator, rfl⟩ := (e2 _).1 h2
  obtain ⟨cubic_parameter_bound, rfl⟩ := (dot_product_singleton_words _).1 h3
  have card_ne_of_card_eq_succ := period_growth_bounds_inv f.coefficient_norm_4 h1.1 (fun i j => symplectic_matrix_mul τ ▸ (abs_mul_symplectic_le (residue_bound_le_log_mean_abs ((f.coefficient_norm_4 g).1 τ h1.1).2.2.1.posSemidef) i j).1)
    (lt_max_of_lt_left one_pos) (le_max_right _ _)
  refine polynomial_on_matrix_translation_family evr_100 P _ _ _ _ (fun x => (d2 τ _ _ (h_loc_2054 _ ((dot_product_singleton_words _).2 ⟨_, rfl⟩)) ⟨h1, h2, (dot_product_singleton_words _).2 ⟨_, rfl⟩⟩).1) fun delta_le_initial_mul_pow_two => ?_
  obtain ⟨x, hx⟩ : ∃ x, x = Sum.elim x1 (Sum.elim deformed_anticommutator delta_le_initial_mul_pow_two) := ⟨_, rfl⟩
  have spe_100 : (lam a β μ y x).1 = complex_of_rooted_direction_system τ := hx ▸ e1
  obtain ⟨T, finite_prime_condition_of_max_valuation_diff, -, r2⟩ := rel x τ h1 (by rw [spe_100]; exact ⟨h1.1, rfl⟩)
  obtain ⟨ε, curve_point_vanishing_of_fiber_hypotheses⟩ : ∃ ε, PeriodGrowthBounds ε ((0, y, c) + lam a β μ y x).1 := ⟨_, by rw [Prod.fst_add, zero_add, spe_100]; exact card_ne_of_card_eq_succ⟩
  have integral_polynomial_hypothesis_of_aux_conditions : (w₀ + lam a β μ y fun i => x i - x₀ i) = (0, y, c) + lam a β μ y x := by simp only [hw, add_sub_cancel]
  have polynomial_comparison := exists_common_pullback_ring _ he P hP (fun k => ⟨p k, p2 k, by simpa using h0 (Fintype.equivFin _ k)⟩) (fun i => x i - x₀ i) ε
  rw [integral_polynomial_hypothesis_of_aux_conditions] at polynomial_comparison
  obtain ⟨T', add_le_mul_add_div, mul_pow_add_sq_le⟩ := polynomial_comparison curve_point_vanishing_of_fiber_hypotheses
  have eval_zero_combination_eq_sq := (Bou_100.eq f.coefficient_norm_4 exi_119 curve_point_vanishing_of_fiber_hypotheses r2 add_le_mul_add_div).trans finite_prime_condition_of_max_valuation_diff
  subst eval_zero_combination_eq_sq hx
  refine Eq.trans (congrArg (fun S => eval (is_admissible_matrix.co M (field_range_le_of_ratios_generate τ _ S)) P) ?_) mul_pow_add_sq_le
  rw [← derivation_residue_set, exists_nonzero_twisted_power_sum, exists_nonzero_twisted_power_sum, ← Matrix.map_add _ ofReal_add, add_left_comm]
  rfl
end

theorem lam_fst {a b c : ℕ} (A : Fin a → upper_half_plane_relation g ℤ) (B : Fin b → is_projective_tensor_power g r ℤ) (C : Fin c → IteratedIdealBounds r ℤ) (y : is_projective_tensor_power g r ℝ) (x) :
    (lam A B C y x).1 = ∑ i, x (.inl i) • (A i).map Int.cast := rfl

theorem period_growth_bounds_mono {t : upper_half_plane_relation g ℝ} {ε δ : ℝ} (h : PeriodGrowthBounds ε t) (h0 : 0 < δ) (e : δ ≤ ε) : PeriodGrowthBounds δ t := by
  simpa using PeriodGrowthBounds.add (δ := ε - δ) (a := 0) (u := 0) (by simpa using h) h0 (by simp [PlaceSpecialization]) (by simp) (by simpa using e)

variable (f : finite_place_chordal_distance_properties.Frame) (evr_100 : vector_submodule_of_matrix) (h_arg_3059 : PolynomialMatrix_4.analytic_number_field_principle) (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (cn : period_matrix_condition)
include f evr_100 h_arg_3059 G l cn

theorem homogeneous_polynomial_level_bound {R : ℕ} (lv : Ari_100 6 g M) (exists_common_period_mod_ideal : rep_top_eq_smul g r M R) (A : PolynomialMatrix_4.Num_100 g M R) {𝒯}
    (b : ThetaMonodromyCriterion g r M 𝒯) {P : MvPolynomial (is_admissible_complex_matrix g r M) ℂ} {e : ℕ} (hP : P.IsHomogeneous e) (he : e ≤ R)
    {ι : Type} [Fintype ι] (w : W g r) (Λ : (ι → ℝ) →ₗ[ℝ] W g r)
    (c : ∀ x, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → PeriodGrowthBounds 1 (w + Λ x).1 ∧ (∀ i j, |(w + Λ x).1 i j| ≤ R) ∧
      (∀ i j, |(w + Λ x).2.1 i j| ≤ R) ∧ ∀ i j, |(w + Λ x).2.2 i j| ≤ R) {Q : ℕ} (hQ : PolynomialMatrix_4.E 14 R ≤ Q)
    (h : ∀ k : ι → Fin (Q * Q + 1), (w + Λ fun i => (k i : ℕ) / (Q * Q : ℕ)) ∈ IsSymplecticLatticeComparison M P) {y ε} (hy : PeriodGrowthBounds ε (w + Λ y).1) :
    w + Λ y ∈ IsSymplecticLatticeComparison M P := by
  classical
  have k := mem_of_coordinate_extension (Z := {x | w + Λ x ∈ IsSymplecticLatticeComparison M P}) (Γ := Set.range fun k : Fin (Q * Q + 1) => ((k : ℕ) / (Q * Q : ℕ) : ℝ))
    (I := Set.Icc 0 1) (a := 0) (Set.range_subset_iff.2 fun k => ⟨by positivity, div_le_one_of_le₀
      (Nat.cast_le.2 (Nat.le_of_lt_succ k.2)) (Nat.cast_nonneg _)⟩) ⟨le_rfl, zero_le_one⟩ (fun x i x1 deformed_anticommutator H => by
      have e : ∀ s, w + Λ (Function.update x i s) = w + Λ x + s • Λ (Pi.single i 1) := fun s => by
        rw [add_assoc, ← map_smul, ← map_add]
        congr 2
        funext j
        rcases eq_or_ne j i with rfl | e <;> simp [*]
      simp only [Set.mem_ofPred_eq, e] at H ⊢
      exact homogeneous_polynomial_window_estimate f evr_100 h_arg_3059 G l cn lv exists_common_period_mod_ideal A b hP he (fun s hs => e s ▸ c _ fun j => by
        rcases eq_or_ne j i with rfl | e <;> simp only [Function.update_self, Function.update_of_ne, ne_eq,
          not_false_eq_true, *]) hQ fun k hk => H _ ⟨⟨k, Nat.lt_succ_of_le hk⟩, rfl⟩) fun x hx => by
      choose k hk using hx
      exact funext hk ▸ h k
  let m : ι → ℝ := fun _ => 1 / 2
  have p := lt_min one_pos hy.1
  have ev : ∀ᶠ s : ℝ in 𝓝 0, ∀ i, m i + s * (y - m) i ∈ Set.Icc (0 : ℝ) 1 := eventually_all.2 fun i =>
    ((by fun_prop : Continuous fun s : ℝ => m i + s * (y - m) i).tendsto' 0 (1 / 2) (by simp [m]))
      (Icc_mem_nhds (a := (0 : ℝ)) (b := 1) (by norm_num) (by norm_num))
  simpa using segment_mem_of_local f l.continuous_group_condition evr_100 h_arg_3059 (P := P) (w := w + Λ m) (u := Λ (y - m)) (ε := min 1 ε) (fun s hs => by
    convert (period_growth_bounds_mono (c m fun _ => by norm_num [m]).1 p (min_le_left _ _)).conv (period_growth_bounds_mono hy p (min_le_right _ _))
      (sub_nonneg.2 hs.2) hs.1 (by simp) using 1
    · ring
    · simp only [map_sub, Prod.fst_add, Prod.smul_fst, Prod.fst_sub]
      module) ⟨le_rfl, zero_le_one⟩ (ev.mono fun s hs => by
      rw [add_assoc, ← map_smul, ← map_add]; exact k _ hs) 1 ⟨zero_le_one, le_rfl⟩

set_option maxHeartbeats 1600000 in
theorem eq_zero_of_grid_vanishing {R : ℕ} (lv : Ari_100 6 g M) (exists_common_period_mod_ideal : rep_top_eq_smul g r M R) (A : PolynomialMatrix_4.Num_100 g M R) {𝒯} (combine_algebra_blocks : ThetaMonodromyCriterion g r M 𝒯)
    {𝔩 h_arg_6425 : Lie (g + r)} {q : ℕ} {v₀ : is_projective_tensor_power g r ℤ} {s₀ : IteratedIdealBounds r ℤ} (q0 : 0 < q) (bracket_quadratic_form_le : q ≤ R) (hs : s₀.IsSymm)
    (hv₀ : ∀ i j, |v₀ i j| ≤ R) (hs₀ : ∀ i j, |s₀ i j| ≤ R)
    (exists_alg_equiv_of_fixed_values : RationalAndLocalMatrixData (rel_index_bound_and_finite_cover 1 ((q : ℚ)⁻¹ • v₀.map Int.cast) ((q : ℚ)⁻¹ • s₀.map Int.cast)) h_arg_6425 𝔩) (w : quotient_curve_label g r ∈ h_arg_6425)
    (n0 : finite_index_span_condition (ad_sq_sub_two_i_smul_ad_eq_zero h_arg_6425).toSubmodule R) (n1 : finite_index_span_condition (analytic_composition_bound h_arg_6425) R) (power_growth_estimate_of_le_pow : finite_index_span_condition (ana_101 h_arg_6425) R) {T₁} (h : is_admissible_matrix.SmallRangeSequence 𝔩 T₁)
    (hx : ∀ i j, |complex_of_rooted_direction_system (local_component_lifting T₁) i j| ≤ R) : ∃ n q', n ≤ PolynomialMatrix_4.E 17 R ∧ 0 < q' ∧ q' ≤ PolynomialMatrix_4.E 17 R ∧ ∃ p : Fin n → WittCoordinateLift (g + r),
      (∀ j, is_admissible_matrix.SmallRangeSequence 𝔩 (p j) ∧ witt_coordinate_bound q' (PolynomialMatrix_4.E 17 R) (p j)) ∧ ∀ e ≤ R, ∀ P : MvPolynomial (is_admissible_complex_matrix g r M) ℂ, P.IsHomogeneous e →
        (∀ j, eval (is_admissible_matrix.co M (p j)) P = 0) → ∀ T, is_admissible_matrix.SmallRangeSequence 𝔩 T → eval (is_admissible_matrix.co M T) P = 0 := by
  classical
  obtain ⟨hR, hκ⟩ := PolynomialMatrix_4.prime_power_window_bounds A
  have hr := (Nat.le_add_left r g).trans exists_common_period_mod_ideal.2
  have exi_119 := l.continuous_group_condition
  have sc : ((q : ℚ)⁻¹ • s₀.map (Int.cast : ℤ → ℚ)).IsSymm := (hs.map _).smul _
  obtain ⟨auxiliary_polynomial_substitution_1, d1, d2⟩ := estimate_of_small_range_sequence f l sc exists_alg_equiv_of_fixed_values w h
  have definable_formula_exists_arrays : (1 : ℝ) ≤ q := Nat.one_le_cast.2 q0
  have adjoint_conjugate_bracket_coordinates : ∀ {m n : Type} (v : Matrix m n ℤ), (∀ i j, |v i j| ≤ R) → inv_smul_labelled_row_array ((q : ℝ) • exists_positive_trace_ratio ((q : ℚ)⁻¹ • v.map Int.cast)) ∧
      ∀ i j, |exists_positive_trace_ratio ((q : ℚ)⁻¹ • v.map Int.cast) i j| ≤ R := fun v wed_100 => ⟨⟨v, by ext; simp [exists_positive_trace_ratio, q0.ne']⟩, fun i j => by
    simpa [exists_positive_trace_ratio] using (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ definable_formula_exists_arrays)).trans
      (show |(v i j : ℝ)| ≤ R by exact_mod_cast wed_100 i j)⟩
  obtain ⟨mixed_anticommutator_eq_scaled_delta, y2⟩ := adjoint_conjugate_bracket_coordinates v₀ hv₀
  obtain ⟨c1, c2⟩ := adjoint_conjugate_bracket_coordinates s₀ hs₀
  replace sc : (exists_positive_trace_ratio _).IsSymm := sc.map _
  generalize exists_positive_trace_ratio ((q : ℚ)⁻¹ • v₀.map Int.cast) = y, exists_positive_trace_ratio ((q : ℚ)⁻¹ • s₀.map Int.cast) = c at *
  obtain ⟨k₀, com_109, a, a1, a2⟩ := exists_finite_bihomogeneous_relations n0
  obtain ⟨k₁, shifted_commutator_sandwich_eq_zero, β, e1, e2⟩ := exists_finite_bihomogeneous_relations n1
  obtain ⟨k₂, mul_106, μ, m1, dot_product_singleton_words⟩ := exists_finite_bihomogeneous_relations power_growth_estimate_of_le_pow
  replace a2 : ∀ Y, Y ∈ derivation_residue_set (ad_sq_sub_two_i_smul_ad_eq_zero h_arg_6425) ↔ _ := a2 ℝ
  have derivation_residue_set : ∀ x : Fin k₂ → ℝ, exists_nonzero_twisted_power_sum (∑ i, x i • (μ i).map Int.cast) = ∑ i, (x i : ℂ) • (μ i).map Int.cast := fun x => by
    ext; simp [exists_nonzero_twisted_power_sum, Matrix.sum_apply]
  have h_loc_2054 : ∀ S ∈ extend_matrix_subspace ℂ (ana_101 h_arg_6425), S.IsSymm := fun S hS => Submodule.span_induction (by
    rintro _ ⟨S, hS, rfl⟩; exact (auxiliary_polynomial_substitution_1 S hS).map _) isSymm_zero (fun _ _ _ _ => IsSymm.add) (fun c _ _ h => h.smul c) hS
  have rel : ∀ x τ, SiegelGeometry.SmallRangeSequence (ad_sq_sub_two_i_smul_ad_eq_zero h_arg_6425) τ → matrix_period_relation (lam a β μ y x).1 τ → ∃ T, T = field_range_le_of_ratios_generate τ ((lam a β μ y x).2.1 + y)
      (exists_nonzero_twisted_power_sum (c + (lam a β μ y x).2.2)) ∧ is_admissible_matrix.SmallRangeSequence 𝔩 T ∧ Bou_100 ((0, y, c) + lam a β μ y x) T := fun x τ h1 h2 => by
    have m := (dot_product_singleton_words ℂ _).2 ⟨_, (derivation_residue_set fun i => x (.inr (.inr i))).symm⟩
    have := d2 τ _ _ (h_loc_2054 _ m) ⟨h1, (e2 ℝ _).2 ⟨fun i => x (.inr (.inl i)), rfl⟩, m⟩
    rw [exists_nonzero_twisted_power_sum, exists_nonzero_twisted_power_sum, ← Matrix.map_add _ ofReal_add, add_left_comm] at this
    obtain ⟨-, blm_100, def_100, par_102, -⟩ := (exi_119 g r).2.1 τ h1.1 ((lam a β μ y x).2.1 + y) (exists_nonzero_twisted_power_sum (c + (lam a β μ y x).2.2))
      (IsSymm.map (sc.add (IsSymm.add (Matrix.map_injective ofReal_injective (h_loc_2054 _ m)) (IsSymm.smul
        ((l.scalar_field_condition g r).1 ℝ 0 0 0 0 0 y _ 0 0).2.2.2.1 _))) _)
    exact ⟨_, rfl, this, this.1, by rwa [blm_100, Prod.fst_add, zero_add], def_100.trans (add_comm _ _), par_102⟩
  obtain ⟨τ₁, t1, hx⟩ : ∃ τ, SiegelGeometry.SmallRangeSequence (ad_sq_sub_two_i_smul_ad_eq_zero h_arg_6425) τ ∧ ∀ i j, |complex_of_rooted_direction_system τ i j| ≤ R := by
    obtain ⟨τ, v, s, -, h', e⟩ := d1 _ h
    have e' : ∀ (v : is_projective_tensor_power g r ℝ) s, local_component_lifting (field_range_le_of_ratios_generate τ v s) = τ := fun v s => by ext; simp [local_component_lifting, field_range_le_of_ratios_generate]
    exact ⟨τ, h'.1, by rwa [e, e'] at hx⟩
  obtain ⟨ξ, hξ⟩ := (a2 _).1 t1.2.2
  simp only [Fintype.card_sum, Fintype.card_fin] at com_109 shifted_commutator_sandwich_eq_zero mul_106
  have local_pair_relation := le_refl R
  replace com_109 := com_109.trans (PolynomialMatrix_4.valuation_comparison_of_relations hR (by repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters))
  replace shifted_commutator_sandwich_eq_zero := shifted_commutator_sandwich_eq_zero.trans (PolynomialMatrix_4.valuation_comparison_of_relations hR (by repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters))
  replace mul_106 := mul_106.trans (PolynomialMatrix_4.valuation_comparison_of_relations hR (by repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters))
  have io := PolynomialMatrix_4.card_order_ideal_le hR hκ
  have maximal_valuation_difference := PolynomialMatrix_4.le_expansion 1 R
  obtain ⟨K, K', K0, K1, K2⟩ : ∃ K K' : ℝ, 0 < K' ∧ K' = Fintype.card (power_series_order_ideal g) * R + 1 ∧
      K = (1 + Fintype.card (power_series_order_ideal g) * (Fintype.card (Fin k₀) * R)) * K' := ⟨_, _, by positivity, rfl, rfl⟩
  let x₀ : Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ → ℤ := Sum.elim (fun i => ⌊K * ξ i⌋) 0
  have upper_half_plane_value_1 : ∀ i k, |J (Fin g) ℝ i k| ≤ 1 := by
    rintro (i | i) (k | k) <;> simp [J, one_apply] <;> split_ifs <;> simp
  obtain ⟨w₀, hw⟩ : ∃ w₀ : W g r, ∀ x, w₀ + lam a β μ y x = (0, y, c) + lam a β μ y (fun i => x₀ i + x i) :=
    ⟨(0, y, c) + lam a β μ y fun i => x₀ i, fun x => by rw [add_assoc, ← map_add]; rfl⟩
  have box : ∀ x, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → PeriodGrowthBounds 1 (w₀ + lam a β μ y x).1 ∧
      (∀ i j, |(w₀ + lam a β μ y x).1 i j| ≤ PolynomialMatrix_4.E 2 R) ∧ (∀ i j, |(w₀ + lam a β μ y x).2.1 i j| ≤ PolynomialMatrix_4.E 2 R) ∧
      ∀ i j, |(w₀ + lam a β μ y x).2.2 i j| ≤ PolynomialMatrix_4.E 2 R := fun x hx' => by
    have x1 : ∀ i, |((x₀ (.inr i) : ℤ) : ℝ) + x (.inr i)| ≤ 1 := fun i => by
      simpa [x₀, abs_of_nonneg (hx' _).1] using (hx' _).2
    have u1 := abs_sum_smul_matrix_apply_le (c := fun i => x (.inl i) - Int.fract (K * ξ i)) (B := fun i => (a i).map Int.cast) (fun i =>
      abs_le.2 ⟨by linarith [(hx' (.inl i)).1, Int.fract_lt_one (K * ξ i)],
        by linarith [(hx' (.inl i)).2, Int.fract_nonneg (K * ξ i)]⟩) a1
    have mem_subfield_of_algebraic_sequence := abs_sum_smul_matrix_apply_le (B := fun i => (β i).map Int.cast) (fun i => x1 (.inl i)) e1
    have triple_sub_one_mul_eq_zero := abs_sum_smul_matrix_apply_le (B := fun i => (μ i).map Int.cast) (fun i => x1 (.inr i)) m1
    have e : (w₀ + lam a β μ y x).1 = K • complex_of_rooted_direction_system τ₁ + ∑ i, (x (.inl i) - Int.fract (K * ξ i)) • (a i).map Int.cast := by
      rw [hw, ← hξ, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine (zero_add _).trans ((lam_fst a β μ y _).trans (Finset.sum_congr rfl fun i _ => ?_))
      rw [smul_smul, ← add_smul, Int.fract]
      exact congrArg (· • _) (by simp only [x₀, Sum.elim_inl]; ring)
    have preserves_product_and_polynomial : 0 < K := by rw [K2]; positivity
    have submodule_size_bound := period_growth_bounds_inv f.coefficient_norm_4 t1.1 hx K0 (K1 ▸ le_add_of_nonneg_right zero_le_one)
    simp only [Fintype.card_fin] at u1 mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero K2
    refine ⟨e ▸ PeriodGrowthBounds.add (by simpa [K2, K0.ne'] using submodule_size_bound.conv submodule_size_bound preserves_product_and_polynomial.le le_rfl (by simpa using preserves_product_and_polynomial)) one_pos
      (specialization_of_upper_half_plane t1.2.1 ((a2 _).2 ⟨_, rfl⟩)) u1 le_rfl, fun i j => ?_, fun i j => ?_, fun i j => ?_⟩
    · rw [e]
      exact ((abs_add_le _ _).trans (add_le_add ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (hx i j)
        (abs_nonneg _))) (u1 i j))).trans (PolynomialMatrix_4.le_succ_iterate_of_abs_le (k := 1) hR (by rw [K2, K1]; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters))
    · rw [hw]
      exact ((abs_add_le _ _).trans (add_le_add (y2 i j) (mem_subfield_of_algebraic_sequence i j))).trans (PolynomialMatrix_4.le_succ_iterate_of_abs_le (k := 1) hR (by repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters))
    · rw [hw]
      exact ((abs_add_le _ _).trans (add_le_add (c2 i j) ((abs_add_le _ _).trans (add_le_add (triple_sub_one_mul_eq_zero i j)
        ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
          (finite_span_pow_mul_and_finrank_le (finite_span_pow_mul_and_finrank_le (A := transpose _) (fun i k => mem_subfield_of_algebraic_sequence k i) upper_half_plane_value_1) y2 i j)
          (finite_span_pow_mul_and_finrank_le (finite_span_pow_mul_and_finrank_le (A := yᵀ) (fun i k => y2 k i) upper_half_plane_value_1) mem_subfield_of_algebraic_sequence i j))) (abs_nonneg _))))))).trans
        (PolynomialMatrix_4.le_succ_iterate_of_abs_le (k := 1) hR (by repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters))
  clear_value x₀
  clear K2 K1 K0 hξ hx adjoint_conjugate_bracket_coordinates
  obtain ⟨Q, has_maximal_galois_displacement, weighted_value_condition⟩ : ∃ Q, PolynomialMatrix_4.E 14 (PolynomialMatrix_4.E 2 R) ≤ Q ∧ Q ≤ PolynomialMatrix_4.E 16 R := ⟨_, le_rfl, (PolynomialMatrix_4.exp_iterate_add 14 2 R).le⟩
  have entry_condition : 0 < Q * Q := _root_.mul_self_pos.2 (lt_of_lt_of_le (by norm_num) (((hR.E 2).E 14).mono has_maximal_galois_displacement)).ne'
  have has_prescribed_valuation_weights_1 := PolynomialMatrix_4.le_expansion 2 R
  have exists_common_pullback_ring := fun e (he : e ≤ R) P (hP : IsHomogeneous P e) h y ε => homogeneous_polynomial_level_bound f evr_100 h_arg_3059 G l cn lv
    ⟨exists_common_period_mod_ideal.1.trans has_prescribed_valuation_weights_1, exists_common_period_mod_ideal.2.trans has_prescribed_valuation_weights_1⟩ (A.mono has_prescribed_valuation_weights_1) combine_algebra_blocks hP (he.trans has_prescribed_valuation_weights_1) w₀ _ box has_maximal_galois_displacement h (y := y) (ε := ε)
  have s1 : Fintype.card (Fin k₀ ⊕ Fin k₁ ⊕ Fin k₂ → Fin (Q * Q + 1)) ≤ PolynomialMatrix_4.E 17 R := PolynomialMatrix_4.con_101 (k := 16) hR (by
    simp only [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin]; have := PolynomialMatrix_4.up (k := 16) com_109; have := PolynomialMatrix_4.up (k := 16) shifted_commutator_sandwich_eq_zero; have := PolynomialMatrix_4.up (k := 16) mul_106; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters)
  have s2 : 2 * (Q * Q) * q ≤ PolynomialMatrix_4.E 17 R := PolynomialMatrix_4.con_101 (k := 16) hR (by have := PolynomialMatrix_4.exists_alg_hom_of_relations 16 bracket_quadratic_form_le; repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters)
  have mul_vec_eq_zero_of_det_ne_zero : (Fintype.card (power_series_order_ideal g) * (Fintype.card (power_series_order_ideal g) * ((Q * Q : ℕ) * PolynomialMatrix_4.E 2 R * ((Q * Q : ℕ) * PolynomialMatrix_4.E 2 R))) : ℝ) ≤
    PolynomialMatrix_4.E 17 R := PolynomialMatrix_4.le_succ_iterate_of_abs_le (k := 16) hR (by have := PolynomialMatrix_4.up (k := 16) io; have := PolynomialMatrix_4.up (k := 16) (le_refl (PolynomialMatrix_4.E 2 R)); repeat' first | exact PolynomialMatrix_4.Le.measure_singleton_eq_zero (by with_reducible assumption) | exact PolynomialMatrix_4.abs_le_iterate.is_term_eval_section (by with_reducible assumption) (by positivity) | (with_reducible first | apply PolynomialMatrix_4.Le.add | apply PolynomialMatrix_4.Le.mul | apply PolynomialMatrix_4.Le.pow | apply PolynomialMatrix_4.Le.norm_group_error_le | apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono | apply PolynomialMatrix_4.abs_le_iterate.add | apply PolynomialMatrix_4.abs_le_iterate.mul | apply PolynomialMatrix_4.abs_le_iterate.pow | apply PolynomialMatrix_4.abs_le_iterate.hol_100 | apply PolynomialMatrix_4.abs_le_iterate.fg_adjoin_and_is_transcendence_basis | apply PolynomialMatrix_4.abs_le_iterate.valuation_lifting_of_independent_triple | apply PolynomialMatrix_4.abs_le_iterate.log_abs_eq_neg_weight_mul_ord | apply PolynomialMatrix_4.abs_le_iterate.inverse_product_iterate_bound | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_pow | apply PolynomialMatrix_4.abs_le_iterate.abs_le_iterate_inv_div) | exact PolynomialMatrix_4.Le.exists_exponential_counting_parameters | exact PolynomialMatrix_4.abs_le_iterate.exists_exponential_counting_parameters)
  exact ⟨_, _, s1, Nat.mul_pos (Nat.mul_pos two_pos entry_condition) q0, s2, frame_matrix_valuation_bound f evr_100 exi_119 (Nat.cast_ne_zero.2 entry_condition.ne') mixed_anticommutator_eq_scaled_delta c1 d1 d2 a2 (e2 ℝ)
    (dot_product_singleton_words ℂ) derivation_residue_set h_loc_2054 rel t1 hw box exists_common_pullback_ring mul_vec_eq_zero_of_det_ne_zero⟩

end differentiable_function_integral_estimate.ProjectiveVarieties_1
