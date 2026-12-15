module

public import P.RationalMatrixAlgebraConditions_M09698
public import P.UniformizationOfBijectiveAction_M14048
public import P.ScaleBoundSmul_M63372
public import P.InvariantSiegelFamilyExt_M89178

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory

private theorem invariant_siegel_family_ext {w : com_125.FlatUltrafilterModel} {Γ : Type} [Fintype Γ] {y y' : Inv_100 w Γ} (h : y.Y = y'.Y) : y = y' := by
  obtain ⟨Y, e, m, f⟩ := y
  obtain ⟨Y', e', m', f'⟩ := y'
  dsimp only at h
  subst h
  rfl

private theorem square_corner_bounds_smul_nnreal {w : com_125.FlatUltrafilterModel} {Γ : Type} [Fintype Γ] {y y' : Inv_100 w Γ} {e : ℝ}
    (h : FiniteIndexData.SquareCornerBounds y y' e) (c : ℝ≥0) : FiniteIndexData.SquareCornerBounds (Inv_100.smul c y) (Inv_100.smul c y') (c * e) := by
  intro X hX
  show dist (c • y.Y X) (c • y'.Y X) ≤ c * e
  rw [MetricCone.dist_smul_smul]
  exact mul_le_mul_of_nonneg_left (h X hX) c.2

private theorem square_corner_map_bound {w : com_125.FlatUltrafilterModel} {Γ Θ : Type} [Fintype Γ] [Fintype Θ] {y y' : Inv_100 w Γ} {e : ℝ}
    (h : FiniteIndexData.SquareCornerBounds y y' e) (c : ℝ≥0) (φ : Γ → Θ) : FiniteIndexData.SquareCornerBounds (FiniteIndexData.square_corner_bounds_map c φ y) (FiniteIndexData.square_corner_bounds_map c φ y') e := by
  intro X hX
  show dist (y.Y X ⊞₂ c • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => φ (X o))
    (y'.Y X ⊞₂ c • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => φ (X o)) ≤ e
  refine (MetricCone.dist_translate_scaled_sum _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  exact h X hX

private theorem affine_line_family_deriv {w : com_125.FlatUltrafilterModel} {Γ : Type} [Fintype Γ] {k : ℕ} {ν : Fin k → ℤ}
    (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ) {ρ : ℝ≥0} (hρ : ρ ≠ 0)
    (y : Fin k → Inv_100 w Γ) :
    FiniteIndexData.has_100 hν pt t R (fun v => Inv_100.smul ρ (y v)) = Inv_100.smul ρ (FiniteIndexData.has_100 hν pt (t * ρ) R y) := by
  apply invariant_siegel_family_ext
  funext X
  have hd : FiniteIndexData.wei_102 hν t R (fun v => Inv_100.smul ρ (y v)) X = FiniteIndexData.wei_102 hν (t * ρ) R y X := by
    simp only [FiniteIndexData.wei_102, Inv_100.smul, smul_smul]
  show ((k : ℝ≥0) * t)⁻¹ • ((FiniteIndexData.wei_102 hν t R (fun v => Inv_100.smul ρ (y v)) X).exi_107.exi_113
      ((pt.1 : ℚ), (pt.2 : ℚ))).exists_maximal_ideal_of_valuation
    = ρ • (((k : ℝ≥0) * (t * ρ))⁻¹ • ((FiniteIndexData.wei_102 hν (t * ρ) R y X).exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ))).exists_maximal_ideal_of_valuation)
  rw [hd, smul_smul]
  congr 1
  rw [show (k : ℝ≥0) * (t * ρ) = ρ * ((k : ℝ≥0) * t) by ring, mul_inv ρ, ← mul_assoc, mul_inv_cancel₀ hρ, one_mul]

theorem exists_matrix_scale_constants : ∃ C c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), RationalMatrixAlgebraConditions c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (ϖ : ℝ≥0) (R : ℕ), 1 ≤ ϖ → (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ {Γ Δ : Type} [Fintype Γ] [Fintype Δ] (act : Γ → Δ → Γ) (z : marked_geometric_fiber → Inv_100 w Γ) (ρ : ℝ≥0) (δ : ℝ),
      (∀ v, Le act (z v) (Inv_100.differential_height_data_of_coordinates_2 ρ) δ) → 0 ≤ δ → sc.T ≤ ϖ →
      ∀ o : ℝ, 0 ≤ o → o * sc.T ≤ 1 →
      (∀ v, FiniteIndexData.wit_102 (Inv_100.smul (bounded_weighted_family_estimate v) (z v)) (R / ϖ) o) →
      (∃ R₀ : ℕ, ∀ v, FiniteIndexData.wit_102 (Inv_100.smul (bounded_weighted_family_estimate v) (Inv_100.differential_height_data_of_coordinates_2 (w := w) (Γ := Δ) ρ)) (R₀ / ϖ) o) →
      Le act (FiniteIndexData.global_bound_of_projective_image (5 * ρ) (siegel_family_average ϖ R z)) (Inv_100.differential_height_data_of_coordinates_2 (5 * ρ)) (C * δ + prime_power_residue_family_condition.neg_mul_error_bound sc 5) := by
  refine ⟨12, 1, ?_⟩
  intro w sc g h_le_4956 Θ hΘ theta_pow_le_scale_1 ϖ R h_loc_19816 h_loc_5993 h_loc_19021 Γ Δ _ _ act z ρ δ hz hδ h_le_632 o ho h_le_8337 h_mem_1236 hne_107
  obtain ⟨R₀, hF⟩ := hne_107
  have h_ne_zero_1094 : (0 : ℝ≥0) < ϖ := lt_of_lt_of_le one_pos h_loc_19816
  have exists_ad_nilpotent_eigenvector_of_row_pairings : FiniteIndexData.lattice_point_condition (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by decide, fun v => by simp⟩
  have h1 : ∀ i : Fin 3, Le act (Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple i)) (z (marked_fiber_triple i)))
      (Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple i)) (Inv_100.differential_height_data_of_coordinates_2 (w := w) (Γ := Δ) ρ)) (4 * δ) := by
    intro i
    refine FiniteIndexData.family_le_mono (FiniteIndexData.le_smul (hz (marked_fiber_triple i)) (bounded_weighted_family_estimate (marked_fiber_triple i))) ?_
    have : (bounded_weighted_family_estimate (marked_fiber_triple i) : ℝ) ≤ 4 := by
      cases h : marked_fiber_triple i <;> simp [bounded_weighted_family_estimate]
      norm_num
    nlinarith
  have h2 := FiniteIndexData.indexed_action_comparison zero_one_two_injective (pt := (1, 0)) ⟨by decide, fun v => by simp⟩ (by norm_num) h_ne_zero_1094 (R := R) (R' := R₀) h1
    (fun i => h_mem_1236 (marked_fiber_triple i)) (fun i => hF (marked_fiber_triple i))
  have h3 : Le act (siegel_family_average ϖ R z) (Inv_100.smul 3 (FiniteIndexData.has_100 zero_one_two_injective (1, 0) ϖ R₀
      fun i => Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple i)) (Inv_100.differential_height_data_of_coordinates_2 (w := w) (Γ := Δ) ρ)))
      (3 * (4 * δ + 20 * o + 100 / ϖ)) := by
    rw [siegel_family_average]
    convert FiniteIndexData.le_smul h2 3 using 1
    push_cast
    ring
  have h4 : FiniteIndexData.SquareCornerBounds (Inv_100.smul 3 (FiniteIndexData.has_100 zero_one_two_injective (1, 0) ϖ R₀
      fun i => Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple i)) (Inv_100.differential_height_data_of_coordinates_2 (w := w) (Γ := Δ) ρ)))
      (Inv_100.differential_height_data_of_coordinates_2 (w := w) (Γ := Δ) (10 * ρ)) (400 * o + 4000 / ϖ) := by
    rcases eq_zero_or_pos ρ with hρ | hρ
    · subst hρ
      have specialize_integer_variables : (fun i : Fin 3 => Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple i)) (Inv_100.differential_height_data_of_coordinates_2 (w := w) (Γ := Δ) 0))
          = fun _ => (FiniteIndexData.exists_bounded_local_ideal_expansion : Inv_100 w Δ) := by
        funext i
        apply invariant_siegel_family_ext
        funext X
        show bounded_weighted_family_estimate (marked_fiber_triple i) • (0 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X = (0 : w.A.M.F)
        rw [MetricCone.nnreal_zero_smul, MetricCone.smul_zero_1]
      have f670928 : Inv_100.differential_height_data_of_coordinates_2 (w := w) (Γ := Δ) (10 * 0) = Inv_100.smul 3 (FiniteIndexData.exists_bounded_local_ideal_expansion : Inv_100 w Δ) := by
        apply invariant_siegel_family_ext
        funext X
        show (10 * 0 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X = (3 : ℝ≥0) • (0 : w.A.M.F)
        rw [mul_zero, MetricCone.nnreal_zero_smul, MetricCone.smul_zero_1]
      rw [specialize_integer_variables, f670928]
      have h_loc_8439 : FiniteIndexData.wit_102 (FiniteIndexData.exists_bounded_local_ideal_expansion : Inv_100 w Δ) (R₀ / ϖ) o := by
        intro X hX
        obtain ⟨u, hu, -⟩ := hF (marked_fiber_triple 0) X hX
        refine ⟨(0 : ℝ≥0) • u, (hu.smul 0).mono (by simp; positivity), ?_⟩
        show dist ((0 : ℝ≥0) • u) (0 : w.A.M.F) ≤ o
        rw [MetricCone.nnreal_zero_smul, dist_self]
        exact ho
      have hc := FiniteIndexData.constant_square_corner_bounds zero_one_two_injective exists_ad_nilpotent_eigenvector_of_row_pairings (by norm_num) h_ne_zero_1094 (R := R₀) (FiniteIndexData.exists_bounded_local_ideal_expansion : Inv_100 w Δ) h_loc_8439
      refine ExtendedRiemannHypothesis_1.SignedPairingIdentities.FiniteMeasureSpaces_1.square_corner_bounds_mono_1 (square_corner_bounds_smul_nnreal hc 3) ?_
      have hp : (0 : ℝ) ≤ 1 / (ϖ : ℝ) := by positivity
      have e1 : (22 : ℝ) / ϖ = 22 * (1 / ϖ) := by ring
      have e2 : (4000 : ℝ) / ϖ = 4000 * (1 / ϖ) := by ring
      rw [e1, e2]
      push_cast
      nlinarith
    · have h_lt_505 : ρ ≠ 0 := hρ.ne'
      have hρr : (0 : ℝ) < ρ := hρ
      set n : Fin 3 → ℕ := ![4, 3, 3] with hn
      have el : (fun i : Fin 3 => Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple i)) (Inv_100.differential_height_data_of_coordinates_2 (w := w) (Γ := Δ) ρ))
          = fun i => Inv_100.smul ρ (FiniteIndexData.square_corner_bounds_map (n i : ℝ≥0) id (FiniteIndexData.exists_bounded_local_ideal_expansion : Inv_100 w Δ)) := by
        funext i
        apply invariant_siegel_family_ext
        funext X
        show bounded_weighted_family_estimate (marked_fiber_triple i) • ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X
          = ρ • ((0 : w.A.M.F) ⊞₂ (n i : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => id (X o))
        rw [MetricCone.zero_box_add_1, smul_smul, smul_smul]
        congr 1
        fin_cases i <;> simp [n, bounded_weighted_family_estimate, marked_fiber_triple, mul_comm]
      rw [el, affine_line_family_deriv zero_one_two_injective (1, 0) ϖ R₀ h_lt_505]
      have ht : (0 : ℝ≥0) < ϖ * ρ := mul_pos h_ne_zero_1094 hρ
      have h_loc_18581 : (0 : ℝ) < ϖ := h_ne_zero_1094
      have hz : FiniteIndexData.wit_102 (FiniteIndexData.exists_bounded_local_ideal_expansion : Inv_100 w Δ) (R₀ / ((ϖ * ρ : ℝ≥0) : ℝ)) (o / ρ) := by
        intro X hX
        obtain ⟨u, hu, -⟩ := hF (marked_fiber_triple 0) X hX
        refine ⟨(0 : ℝ≥0) • u, (hu.smul 0).mono (by simp; positivity), ?_⟩
        show dist ((0 : ℝ≥0) • u) (0 : w.A.M.F) ≤ o / ρ
        rw [MetricCone.nnreal_zero_smul, dist_self]
        positivity
      have h_loc_4881 : ∀ v, FiniteIndexData.wit_102 (FiniteIndexData.square_corner_bounds_map (n v : ℝ≥0) id (FiniteIndexData.exists_bounded_local_ideal_expansion : Inv_100 w Δ))
          (R₀ / ((ϖ * ρ : ℝ≥0) : ℝ)) (o / ρ) := by
        intro v X hX
        obtain ⟨u, hu, hd⟩ := hF (marked_fiber_triple v) X hX
        have specialize_coefficients : (FiniteIndexData.square_corner_bounds_map (n v : ℝ≥0) id (FiniteIndexData.exists_bounded_local_ideal_expansion : Inv_100 w Δ)).Y X
            = ρ⁻¹ • (Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple v)) (Inv_100.differential_height_data_of_coordinates_2 (w := w) (Γ := Δ) ρ)).Y X := by
          have := congrArg (fun y : Inv_100 w Δ => y.Y X) (congrFun el v)
          rw [this]
          show _ = ρ⁻¹ • ρ • _
          rw [smul_smul, inv_mul_cancel₀ h_lt_505, one_smul]
        refine ⟨ρ⁻¹ • u, ?_, ?_⟩
        · have := hu.smul ρ⁻¹
          convert this using 1
          push_cast
          field_simp
        · rw [specialize_coefficients, MetricCone.dist_smul_smul]
          push_cast
          rw [div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left hd (by positivity)
      have dimension_eq : FiniteIndexData.wit_102 (Inv_100.differential_height_data_of_coordinates_2 (w := w) (Γ := Δ) 1) (R₀ / ((ϖ * ρ : ℝ≥0) : ℝ)) (o / ρ) := by
        intro X hX
        obtain ⟨u, hu, hd⟩ := hF (marked_fiber_triple 0) X hX
        have specialize_coefficients : (Inv_100.differential_height_data_of_coordinates_2 (w := w) (Γ := Δ) 1).Y X
            = (4 * ρ)⁻¹ • (Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple 0)) (Inv_100.differential_height_data_of_coordinates_2 (w := w) (Γ := Δ) ρ)).Y X := by
          show (1 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X = (4 * ρ)⁻¹ • bounded_weighted_family_estimate (marked_fiber_triple 0) • ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X
          rw [smul_smul, smul_smul]
          congr 1
          simp only [marked_fiber_triple, bounded_weighted_family_estimate, Matrix.cons_val_zero]
          field_simp
        refine ⟨(4 * ρ)⁻¹ • u, ?_, ?_⟩
        · refine (hu.smul (4 * ρ)⁻¹).mono ?_
          have h1 : (0 : ℝ) ≤ R₀ / ϖ := by positivity
          rw [show (R₀ : ℝ) / ((ϖ * ρ : ℝ≥0) : ℝ) = (ρ : ℝ)⁻¹ * (R₀ / ϖ) by push_cast; field_simp]
          refine mul_le_mul_of_nonneg_right ?_ h1
          push_cast
          rw [inv_le_inv₀ (by positivity) hρr]
          linarith
        · rw [specialize_coefficients, MetricCone.dist_smul_smul]
          push_cast
          have : ((4 : ℝ) * ρ)⁻¹ * dist u _ ≤ ((4 : ℝ) * ρ)⁻¹ * o :=
            mul_le_mul_of_nonneg_left hd (by positivity)
          refine this.trans ?_
          rw [div_eq_inv_mul]
          refine mul_le_mul_of_nonneg_right ?_ ho
          rw [inv_le_inv₀ (by positivity) hρr]; linarith
      have hB := complex_period_condition.witt_complexity_family_bound zero_one_two_injective exists_ad_nilpotent_eigenvector_of_row_pairings (by norm_num) ht n (fun _ => (FiniteIndexData.exists_bounded_local_ideal_expansion : Inv_100 w Δ))
        (fun _ => hz) h_loc_4881 dimension_eq
      have hC := FiniteIndexData.constant_square_corner_bounds zero_one_two_injective exists_ad_nilpotent_eigenvector_of_row_pairings (by norm_num) ht (R := R₀) (FiniteIndexData.exists_bounded_local_ideal_expansion : Inv_100 w Δ) hz
      have hD := square_corner_map_bound hC (((∑ v, n v : ℕ) : ℝ≥0) / 3) id
      have hE := ExtendedRiemannHypothesis_1.SignedPairingIdentities.FiniteMeasureSpaces_1.valuation_sub_mul_lt_of_close hB hD
      have hG := square_corner_bounds_smul_nnreal (square_corner_bounds_smul_nnreal hE ρ) 3
      have exists_unique_adic_variable_lift : Inv_100.smul 3 (Inv_100.smul ρ (FiniteIndexData.square_corner_bounds_map (((∑ v, n v : ℕ) : ℝ≥0) / 3) id (FiniteIndexData.exists_bounded_local_ideal_expansion : Inv_100 w Δ)))
          = Inv_100.differential_height_data_of_coordinates_2 (w := w) (Γ := Δ) (10 * ρ) := by
        apply invariant_siegel_family_ext
        funext X
        show (3 : ℝ≥0) • ρ • ((0 : w.A.M.F) ⊞₂ (((∑ v, n v : ℕ) : ℝ≥0) / 3) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => id (X o))
          = (10 * ρ) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X
        rw [MetricCone.zero_box_add_1, smul_smul, smul_smul]
        congr 1
        simp [n, Fin.sum_univ_three]
        ring
      rw [exists_unique_adic_variable_lift] at hG
      refine ExtendedRiemannHypothesis_1.SignedPairingIdentities.FiniteMeasureSpaces_1.square_corner_bounds_mono_1 hG ?_
      have hs : (∑ v, (n v : ℝ)) = 10 := by
        simp [n, Fin.sum_univ_three]; norm_num
      rw [hs]
      have eval_product_coeff_relation : (ρ : ℝ) * (10 * (1 + 10) * (o / ρ) + 100 * (1 + 10) / ((ϖ : ℝ) * ρ)
          + (2 * (o / ρ) + 22 / ((ϖ : ℝ) * ρ))) = 112 * o + 1122 * (1 / ϖ) := by
        field_simp
        ring
      have hp : (0 : ℝ) ≤ 1 / (ϖ : ℝ) := by positivity
      have e2 : (4000 : ℝ) / ϖ = 4000 * (1 / ϖ) := by ring
      push_cast
      rw [eval_product_coeff_relation, e2]
      nlinarith
  have h5 := FiniteIndexData.le_of_square_corner_bounds h3 h4
  have abv_100 := FiniteIndexData.projective_image_relation h5 (5 * ρ)
  have h7 : FiniteIndexData.SquareCornerBounds (FiniteIndexData.global_bound_of_projective_image (5 * ρ) (Inv_100.differential_height_data_of_coordinates_2 (w := w) (Γ := Δ) (10 * ρ)))
      (Inv_100.differential_height_data_of_coordinates_2 (w := w) (Γ := Δ) (5 * ρ)) 0 := by
    rcases eq_zero_or_pos ρ with hρ | hρ
    · subst hρ
      have key := ExtendedRiemannHypothesis_1.Filter.FiniteScaling.differential_height_pairing_zero (Inv_100.differential_height_data_of_coordinates_2 (w := w) (Γ := Δ) 0) 0
      have complex_linear_part_basis : Inv_100.differential_height_data_of_coordinates_2 (w := w) (Γ := Δ) (10 * 0) =
          FiniteIndexData.add (Inv_100.smul 0 (Inv_100.differential_height_data_of_coordinates_2 (w := w) (Γ := Δ) 0)) (Inv_100.differential_height_data_of_coordinates_2 0) := by
        apply invariant_siegel_family_ext
        funext X
        show (10 * 0 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X = (0 : ℝ≥0) • (0 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X ⊞₂ (0 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X
        simp
      have antilinear_part_eq : Inv_100.differential_height_data_of_coordinates_2 (w := w) (Γ := Δ) (5 * 0) = Inv_100.smul 0 (Inv_100.differential_height_data_of_coordinates_2 (w := w) (Γ := Δ) 0) := by
        apply invariant_siegel_family_ext
        funext X
        show (5 * 0 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X = (0 : ℝ≥0) • (0 : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X
        simp
      rw [complex_linear_part_basis, antilinear_part_eq, mul_zero]
      exact key
    · have key := ExtendedRiemannHypothesis_1.SignedPairingIdentities.FiniteMeasureSpaces_1.corner_map_shift_bound (w := w) (5 * ρ) (10 * ρ) (by positivity)
        (by rw [show (10 : ℝ≥0) * ρ = 5 * ρ + 5 * ρ by ring]; exact le_add_of_nonneg_left (by positivity))
        (FiniteIndexData.exists_bounded_local_ideal_expansion : Inv_100 w Δ)
      have complex_linear_part_basis : Inv_100.differential_height_data_of_coordinates_2 (w := w) (Γ := Δ) (10 * ρ) = FiniteIndexData.square_corner_bounds_map (10 * ρ) id (FiniteIndexData.exists_bounded_local_ideal_expansion : Inv_100 w Δ) := by
        apply invariant_siegel_family_ext
        funext X
        show (10 * ρ) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X = (0 : w.A.M.F) ⊞₂ (10 * ρ) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => id (X o))
        simp
      have antilinear_part_eq : Inv_100.differential_height_data_of_coordinates_2 (w := w) (Γ := Δ) (5 * ρ) = FiniteIndexData.square_corner_bounds_map (10 * ρ - 5 * ρ) id (FiniteIndexData.exists_bounded_local_ideal_expansion : Inv_100 w Δ) := by
        apply invariant_siegel_family_ext
        funext X
        show (5 * ρ) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X = (0 : w.A.M.F) ⊞₂ (10 * ρ - 5 * ρ) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => id (X o))
        rw [show (10 : ℝ≥0) * ρ - 5 * ρ = 5 * ρ by
          rw [show (10 : ℝ≥0) * ρ = 5 * ρ + 5 * ρ by ring]; exact add_tsub_cancel_right _ _]
        simp
      rw [complex_linear_part_basis, antilinear_part_eq]
      exact key
  have h_loc_9582 := FiniteIndexData.le_of_square_corner_bounds abv_100 h7
  refine FiniteIndexData.family_le_mono h_loc_9582 ?_
  have hT : (10 : ℝ) ^ 5000 ≤ sc.T := h_le_4956.exists_small_power_specialization.1
  have adj_101 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have pol_110 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have hsq : (9160 : ℝ) ≤ sc.T ^ ((1 : ℝ) / 2) := by
    have h_loc_9582 : (9160 : ℝ) ^ 2 ≤ 10 ^ 8 := by norm_num
    have h_loc_102 : (10 : ℝ) ^ 8 ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    rw [← Real.sqrt_eq_rpow, Real.le_sqrt (by norm_num) adj_101.le]
    exact h_loc_9582.trans (h_loc_102.trans hT)
  have ten_101 : sc.T ^ ((1 : ℝ) / 2) ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5) + 1) :=
    Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have key : 9160 / sc.T ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    rw [div_le_iff₀ adj_101, ← Real.rpow_add_one adj_101.ne']
    linarith
  have h_le_273 : o ≤ 1 / sc.T := by rw [le_div_iff₀ adj_101]; linarith
  have h_irred : 1 / (ϖ : ℝ) ≤ 1 / sc.T := one_div_le_one_div_of_le adj_101 h_le_632
  have e1 : (9160 : ℝ) / sc.T = 9160 * (1 / sc.T) := by ring
  have e2 : (100 : ℝ) / ϖ = 100 * (1 / ϖ) := by ring
  have spe_100 : (4000 : ℝ) / ϖ = 4000 * (1 / ϖ) := by ring
  rw [e2, spe_100]
  rw [e1] at key
  push_cast
  linarith

variable {w : com_125.FlatUltrafilterModel}

theorem invariant_family_order_estimate {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act : Γ → Δ → Γ} {ξ : Inv_100 w Γ}
    {ρ ρ' : ℝ≥0} {δ : ℝ} (h : Le act ξ (Inv_100.differential_height_data_of_coordinates_2 (Γ := Δ) ρ) δ) (hρ : ρ ≤ ρ') :
    Le act ξ (Inv_100.differential_height_data_of_coordinates_2 (Γ := Δ) ρ') δ := by
  have h2 := FiniteIndexData.le_add_right_1 h (Inv_100.differential_height_data_of_coordinates_2 (w := w) (Γ := Δ) (ρ' - ρ))
  have he : FiniteIndexData.add (Inv_100.differential_height_data_of_coordinates_2 (w := w) (Γ := Δ) ρ) (Inv_100.differential_height_data_of_coordinates_2 (ρ' - ρ)) = Inv_100.differential_height_data_of_coordinates_2 ρ' := by
    apply invariant_siegel_family_ext
    funext X
    show ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X ⊞₂ (ρ' - ρ) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X = ρ' • witt_lift_matrix_condition w.A.toNormalizedMeasureAction X
    rw [MetricCone.smul_add_smul_same, add_tsub_cancel_of_le hρ]
  rwa [he] at h2

end ExtendedRiemannHypothesis_1.Filter
